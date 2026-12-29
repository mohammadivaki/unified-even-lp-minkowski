module

public import RadiiFlow.EntropyEta
public import ChristoffelMinkowski.Moment

@[expose] public section
noncomputable section

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow
open RadiiFlow.Entropy

namespace UnifiedFlow

variable {n : ℕ} {p : ℝ} {φ f : Profile n}

/-- The moment condition of Theorems 2 and 3, tested against constant vectors. -/
def Centered (p : ℝ) (φ h : Profile n) : Prop :=
  ∀ v : Ambient n, (∫ u : Sphere n, ⟪u.val,v⟫ * (h u ^ (p-1) / φ u) ∂dω n) = 0

theorem centered_iff (hφ : Continuous φ) (hφ₀ : ∀ x, 0 < φ x)
    (hf : Continuous f) (hf₀ : ∀ u, 0 < f u) :
    Centered p φ f ↔ (∫ u : Sphere n, (1 / (φ u * f u ^ (1-p))) • u.val ∂dω n) = 0 := by
  have he (u : Sphere n) : 1 / (φ u * f u ^ (1-p)) = f u ^ (p-1) / φ u := by
    rw [show 1-p = -(p-1) by ring, Real.rpow_neg (hf₀ u).le]
    simp [div_eq_mul_inv]
  simp_rw [he]
  have hi : Integrable (fun u : Sphere n => (f u ^ (p-1) / φ u) • u.val) (dω n) :=
    ((weight_cont hφ hφ₀ hf hf₀ (p-1)).smul continuous_subtypeVal).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have heq (v : Ambient n) :
      ⟪v, (∫ u : Sphere n, (f u ^ (p-1) / φ u) • u.val ∂dω n)⟫ =
        ∫ u : Sphere n, ⟪u.val,v⟫ * (f u ^ (p-1) / φ u) ∂dω n := by
    rw [← integral_inner (𝕜 := ℝ) hi v]
    simp only [real_inner_smul_right, real_inner_comm v, mul_comm]
  constructor
  · intro hm
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [heq,hm]
  · intro h v
    rw [← heq,h,inner_zero_right]

theorem centered_of_even (hp : ℝ) (heφ : ∀ u, φ (-u) = φ u) (hef : ∀ u, f (-u) = f u) :
    Centered hp φ f := by
  intro v
  let R : Ambient n ≃ₗᵢ[ℝ] Ambient n := LinearIsometryEquiv.neg ℝ
  have he := (Newton.sphereIso_preserving R).integral_comp
    (Newton.sphereIso R).measurableEmbedding (fun u => ⟪u.val,v⟫ * (f u ^ (hp-1) / φ u))
  change (∫ u : Sphere n, ⟪-u.val,v⟫ * (f (-u) ^ (hp-1) / φ (-u)) ∂dω n) = _ at he
  simp_rw [heφ,hef,inner_neg_left,neg_mul] at he
  rw [integral_neg] at he
  linarith

theorem density_moment (hn : 0 < n) {s : Profile n}
    (hy : ∃ y : Spherical.Space n, ⇑(Spherical.Space.S n y) = f)
    (hf : ∀ u, 0 < f u) (hs : HasDensity n f s) (v : Ambient n) :
    (∫ u : Sphere n, ⟪u.val,v⟫ * s u ∂dω n) = 0 := by
  classical
  obtain ⟨B,hB,rfl,rfl⟩ := support_of_profile hy hf hs
  let ψ := fun x : Ambient n => if h : x ∈ Metric.sphere (0 : Ambient n) 1 then
    pk n (B.radii ⟨x,h⟩) else 0
  have he : B.Solves n ψ := fun u => by simp [ψ]
  have h := first_moment hn hB he
  have hc : Continuous (fun u : Directions n => pk n (B.radii u) • u.val) :=
    ((continuous_pk n).comp B.continuous_radii).smul continuous_subtypeVal
  have hi := hc.integrable_of_hasCompactSupport (μ := area n) (HasCompactSupport.of_compactSpace _)
  have hz : (∫ u : Directions n, pk n (B.radii u) • u.val ∂area n) = 0 := by
    simpa [ψ] using h
  have hh := integral_inner (𝕜 := ℝ) hi v
  rw [hz,inner_zero_right] at hh
  simpa [bodyS,sigma,real_inner_smul_right,real_inner_comm v,mul_comm] using hh


variable {D : Set ℝ} {h σ : ℝ → Profile n} {c : ℝ → ℝ} {t : ℝ}

theorem centered_preserved (hn : 0 < n) (hD : Convex ℝ D) (h₀ : 0 ∈ D)
    (hy : SmoothPath D h) (hd : ∀ s ∈ D, HasDensity n (h s) (σ s))
    (H : FlowOn D φ p h σ c) (hinit : Centered p φ (h 0)) (ht : t ∈ D) (ht₀ : 0 ≤ t) :
    Centered p φ (h t) := by
  intro v
  let L : Profile n := fun u => ⟪u.val,v⟫
  let A : ℝ → Profile n := fun s u => L u * (h s u ^ (p-1) / φ u)
  let G : ℝ → Profile n := fun s u => (p-1) * (L u * σ s u - c s * A s u)
  have hl : Continuous L := continuous_subtypeVal.inner continuous_const
  have ha : ContinuousOn (Function.uncurry A) (D ×ˢ univ) :=
    (hl.comp continuous_snd).continuousOn.fun_mul
      ((H.conth.rpow_const (fun _ hz => Or.inl (H.posh _ hz.1 _).ne')).div
        (H.contφ.comp continuous_snd).continuousOn (fun _ _ => (H.posφ _).ne'))
  have hg : ContinuousOn (Function.uncurry G) (D ×ˢ univ) := by
    have hc : ContinuousOn (fun z : ℝ × Sphere n => c z.1) (D ×ˢ univ) :=
      H.contc.comp continuous_fst.continuousOn (fun _ hz => hz.1)
    exact continuousOn_const.fun_mul (((hl.comp continuous_snd).continuousOn.fun_mul H.contσ).sub
      (hc.fun_mul ha))
  have sub := hD.ordConnected.out h₀ ht
  refine conservation (f := fun s => ∫ u, A s u ∂dω n) (q := fun s => (p-1) * c s)
    ht₀ ((cont_int (F := A) ha).mono sub) (continuousOn_const.fun_mul (H.contc.mono sub))
    ?_ (hinit v)
  intro r hr
  have hrd : r ∈ interior D :=
    mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (Icc_mem_nhds hr.1 hr.2) sub)
  have hdif : HasDerivAt (fun s => ∫ u, A s u ∂dω n) (∫ u, G r u ∂dω n) r := by
    refine diff_int (F := A) (G := G) ha (hg.mono (fun _ hz => ⟨interior_subset hz.1,hz.2⟩)) ?_ hrd
    intro s hs u
    have hp := H.posh s (interior_subset hs) u
    apply ((((H.equation s hs u).rpow_const (p := p-1) (Or.inl hp.ne')).div_const
      (φ u)).const_mul (L u)).congr_deriv
    have he : h s u ^ (2 - p) * h s u ^ (p - 1 - 1) = 1 := by
      rw [← Real.rpow_add hp, show 2 - p + (p - 1 - 1) = 0 by ring, Real.rpow_zero]
    have he' : h s u * h s u ^ (p - 1 - 1) = h s u ^ (p-1) := by
      rw [Real.rpow_sub_one hp.ne', mul_div_cancel₀ _ hp.ne']
    unfold G A Entropy.speed
    field_simp [(H.posφ u).ne']
    linear_combination L u * (p-1) * φ u * σ s u * he - L u * (p-1) * c s * he'
  have hu := interior_subset hrd
  obtain ⟨y,_,_,he⟩ := hy
  have hm : (∫ u, L u * σ r u ∂dω n) = 0 :=
    density_moment hn ⟨y r,he r hu⟩ (H.posh r hu) (hd r hu) v
  apply hdif.congr_deriv
  unfold G
  have i₁ : Integrable (fun u => L u * σ r u) (dω n) :=
    int_of_cont (hl.mul (slice_cont H.contσ hu))
  have i₂ : Integrable _ (dω n) :=
    (int_of_cont (slice_cont ha hu)).const_mul (c r)
  rw [integral_const_mul, integral_sub i₁ i₂, hm, integral_const_mul]
  ring

end UnifiedFlow

module

public import UnifiedFlow.Section4
public import UnifiedFlow.Restart
public import UnifiedFlow.Curvature
public import UnifiedFlow.IvakiGauss
public import RadiiFlow.EstimatesStandaloneFlow

@[expose] public section
noncomputable section
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

open RadiiFlow
namespace UnifiedFlow
open Parabolic
variable {n : ℕ} {p a b : ℝ} {D : Set ℝ} {φ : Ambient n → ℝ} {z : ℝ → Spherical.Space n}
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 180000

/-- Lemma 8 in the auxiliary normalization. -/
theorem radii_bounds (hn : 0 < n) (hs : Newton.Smooth φ) (hp : ∀ u : Sphere n, 0 < φ u.val)
    (hc : Convex ℝ D) (h₀ : 0 ∈ D) (hi : ∀ t ∈ D, 0 < t → t ∈ interior D)
    (F : Trajectory n p φ D z)
    (ha : 0 < a) (hh : ∀ t ∈ D, ∀ u, supp z t u ∈ Icc a b)
    {A d : ℝ} (hA : 0 < A) (hσ : ∀ t ∈ D, ∀ u, dens n z t u ∈ Icc A d) :
    UniformBounds D z := by
  obtain ⟨f,hf⟩ := datum_lift hs
  have hm : NormalizedOn n p (Spherical.Space.S n f) D (supp z) (dens n z) := by
    rw [hf]
    exact F.eqn
  obtain ⟨m,M,h₁,h₂,h'⟩ := classical_uniform_curvatures (d:=d) hn f
    (by rw [hf]; exact hp) hc h₀ hi F.cont (F.diff hs) hm ha hA
    (fun s hst _ u => ⟨hh s hst u,hσ s hst u⟩)
  exact bounds_of_inverse ha h₁ h₂ hh (fun t ht => h' t ht (F.times ht))

section VolumeCurvature
variable {hn : 0 < n} {A d : ℝ} {β : ℝ ≃o ℝ}
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 200000

namespace Started
variable (F : Started hn p φ z)
include F

/-- The factor taking the body at fixed moment to the body of volume V(B). -/
theorem dilation_bounds (ha : 0 < a) (hh : ∀ t, 0 ≤ t → ∀ u, supp z t u ∈ Icc a b) :
    ∃ l R, 0 < l ∧ ∀ t, 0 ≤ t → dilation (supp z t) ∈ Icc l R := by
  obtain ⟨u⟩ := directions_nonempty n
  have hb := ha.trans_le ((hh 0 le_rfl u).1.trans (hh 0 le_rfl u).2)
  refine ⟨a/b/b,b/a/a,by positivity,fun t ht => ?_⟩
  have hc := normalized_bounds (h:=Spherical.Space.S n (z t)) ha (hh t ht) u
  have hd := dilation_pos (F.volume_positive ht)
  exact ⟨(div_le_iff₀ hb).mpr (hc.1.trans
    (mul_le_mul_of_nonneg_left (hh t ht u).2 hd.le)),
    (le_div_iff₀ ha).mpr ((mul_le_mul_of_nonneg_left (hh t ht u).1 hd.le).trans hc.2)⟩

private theorem factor_cont :
    ContinuousOn (fun t => dilation (supp z t)) (Ici 0) :=
  (continuousOn_const.div F.volume_cont (fun _ ht => (F.volume_positive ht).ne')).rpow_const
    (fun _ ht => Or.inl (div_pos (ball_pos _) (F.volume_positive ht)).ne')

/-- The time change on p. 272 in the variable of the flow at fixed moment.
Its derivative has a positive lower bound by (4-1). -/
theorem volume_clock {l R : ℝ} (hl : 0 < l)
    (hb : ∀ t, 0 ≤ t → dilation (supp z t) ∈ Icc l R) :
    ∃ β : ℝ ≃o ℝ, β 0 = 0 ∧ ∀ t, 0 ≤ t →
      HasDerivAt β (Entropy.timeRate n p (dilation (supp z t))) t := by
  have hc : ContinuousOn (Entropy.timeRate n p) (Icc l R) :=
    continuousOn_id.rpow_const (fun _ hx => Or.inl (hl.trans_le hx.1).ne')
  obtain ⟨x,hx,hmin⟩ := isCompact_Icc.exists_isMinOn ⟨_,hb 0 le_rfl⟩ hc
  have hp : 0 < Entropy.timeRate n p x := Real.rpow_pos_of_pos (hl.trans_le hx.1) _
  exact make_clock (hc.comp F.factor_cont hb) hp (fun t ht => hmin (hb t ht))

end Started

/-- The volume-normalized trajectory in the variable τ. -/
def volumeOrbit (z : ℝ → Spherical.Space n) (β : ℝ ≃o ℝ) (τ : ℝ) :=
  dilation (supp z (β.symm τ)) • z (β.symm τ)

theorem volume_support (z : ℝ → Spherical.Space n) (β : ℝ ≃o ℝ) (τ : ℝ) :
    supp (volumeOrbit z β) τ = tilted z (β.symm τ) := by
  funext u
  rw [supp,volumeOrbit,map_smul]
  rfl

theorem volume_density (z : ℝ → Spherical.Space n) (β : ℝ ≃o ℝ) (τ : ℝ) :
    dens n (volumeOrbit z β) τ = scaledDensity z (β.symm τ) := by
  funext u
  simp only [volumeOrbit,dens,Spherical.Space.homogeneous,smul_apply,
    smul_eq_mul,scaledDensity,mul_div_assoc]

private theorem inverse_nonneg (hβ : β 0 = 0) {τ : ℝ} (hτ : 0 ≤ τ) : 0 ≤ β.symm τ := by
  have h₀ : β.symm 0 = 0 := by simpa only [hβ] using β.symm_apply_apply 0
  exact h₀ ▸ β.symm.monotone hτ

private theorem orbit_smul_diff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℝ → ℝ} {y : ℝ → E} {t : ℝ} (hu : DifferentiableAt ℝ u t)
    (hy : DifferentiableAt ℝ y t) : DifferentiableAt ℝ (fun s => u s • y s) t := hu.smul hy

/-- The equation on p. 272 holds before the principal curvature estimate. -/
theorem Started.volume_motion (F : Started hn p φ z)
    (hβ : β 0 = 0) (hd : ∀ t, 0 ≤ t →
      HasDerivAt β (Entropy.timeRate n p (dilation (supp z t))) t)
    {f : Spherical.Space n} (hf : ⇑(Spherical.Space.S n f) = restrictSphere φ) :
    ContinuousOn (volumeOrbit z β) (Ici 0) ∧
    DifferentiableOn ℝ (volumeOrbit z β) (interior (Ici 0)) ∧
    GRW.Motion (volumeOrbit z β) p f (fun τ => multiplier p (restrictSphere φ)
      (tilted z (β.symm τ)) (scaledDensity z (β.symm τ))) (Ici 0) := by
  have hmap : MapsTo β.symm (Ici 0) (Ici 0) := fun _ hτ => inverse_nonneg hβ hτ
  have h₀ : β.symm 0 = 0 := by simpa only [hβ] using β.symm_apply_apply 0
  have hpos (τ : ℝ) (hτ : τ ∈ interior (Ici (0:ℝ))) : 0 < β.symm τ := by
    rw [interior_Ici,mem_Ioi] at hτ
    exact h₀ ▸ β.symm.strictMono hτ
  have hinv (τ : ℝ) (hτ : 0 < β.symm τ) :
      HasDerivAt β.symm (Entropy.timeRate n p (dilation (supp z (β.symm τ))))⁻¹ τ := by
    have ht : 0 < Entropy.timeRate n p (dilation (supp z (β.symm τ))) :=
      Real.rpow_pos_of_pos (dilation_pos (F.volume_positive hτ.le)) _
    exact HasDerivAt.of_local_left_inverse (β.symm.continuous.continuousAt (x := τ))
      (hd _ hτ.le) ht.ne' (Eventually.of_forall β.apply_symm_apply)
  refine ⟨(F.factor_cont.comp β.symm.continuous.continuousOn hmap).smul
    (F.evolution.cont.comp β.symm.continuous.continuousOn hmap),?_,?_⟩
  · intro τ hτ
    have ht := hpos τ hτ
    have hi := (hinv τ ht).differentiableAt
    have hm : β.symm τ ∈ interior (Ici (0:ℝ)) := by rwa [interior_Ici,mem_Ioi]
    have hc := (dilation_derivative_of_pos F.evolution (F.volume_positive ht.le) ht).differentiableAt
    have hz := F.evolution.diff.differentiableAt (isOpen_interior.mem_nhds hm)
    exact (orbit_smul_diff (E:=Spherical.Space n)
      (u:=(fun t => dilation (supp z t)) ∘ β.symm) (y:=z ∘ β.symm)
      (hc.comp τ hi) (hz.comp τ hi)).differentiableWithinAt
  · intro τ hτ u
    have ht := hpos τ hτ
    have hr : 0 < Entropy.timeRate n p (dilation (supp z (β.symm τ))) :=
      Real.rpow_pos_of_pos (dilation_pos (F.volume_positive ht.le)) _
    simp only [volume_support,hf]
    rw [congrFun (volume_density z β τ) u]
    apply ((tilted_derivative_of_pos F.evolution (F.volume_positive ht.le) ht u).comp τ
      (hinv τ ht)).congr_deriv
    rw [mul_comm _ _⁻¹, inv_mul_cancel_left₀ hr.ne']

/-- The nonlocal term is bounded by the support and density bounds.
The test function is the one in Lemma 8, now applied in volume time. -/
theorem GRW.volume (hn : 0 < n) {f : Spherical.Space n}
    (hφ : ∀ v, 0 < Spherical.Space.S n f v)
    (hc : ContinuousOn z (Ici 0)) (hd : DifferentiableOn ℝ z (interior (Ici 0)))
    (hf : GRW.Motion z p f (fun τ => multiplier p (Spherical.Space.S n f)
      (supp z τ) (dens n z τ)) (Ici 0))
    (hs : ∀ t, 0 ≤ t → HasDensity n (supp z t) (dens n z t))
    (ha : 0 < a) (hA : 0 < A) (hh : ∀ t, 0 ≤ t → ∀ u,
      supp z t u ∈ Icc a b ∧ dens n z t u ∈ Icc A d) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ t, 0 ≤ t → ∀ u r,
      PrincipalRadii (supp z t) u r → ∀ i, (r i)⁻¹ ∈ Icc C₁ C₂ := by
  have h₀ : (0:ℝ) ∈ Ici 0 := le_rfl
  obtain ⟨X,hx⟩ := GRW.slices_of_density (z:=z) h₀ hs
    (fun t ht u => ha.trans_le (hh t ht u).1.1)
  obtain ⟨N,hN,hη⟩ := uniform_multiplier_bound (Spherical.Space.S n f).continuous p ha b d
  have hi : ∀ t ∈ Ici (0:ℝ), 0 < t → t ∈ interior (Ici (0:ℝ)) :=
    fun t _ ht => by rwa [interior_Ici]
  have hw := GRW.uniform hn hx hf hφ (convex_Ici _) h₀ hi hc hd ha hA hN.le
    (fun t ht _ => hη _ _ (fun u => (hh t ht u).1)
      (fun u => ⟨hA.le.trans (hh t ht u).2.1,(hh t ht u).2.2⟩))
    (fun t ht _ => hh t ht)
  obtain ⟨m,M,hm,hM,h⟩ := GRW.principal_bounds hn hx h₀ hA (fun t ht _ u => (hh t ht u).2) hw
  exact ⟨m,M,hm,hM,fun t ht => h t ht ht⟩

/-- Apply the uniform principal curvature estimate to the bodies of
volume V(B), then undo the bounded dilation for parabolic regularity. -/
theorem Started.volume_curvatures (F : Started hn p φ z)
    (hφ : Newton.Smooth φ) (ha : 0 < a)
    (hh : ∀ t, 0 ≤ t → ∀ u, supp z t u ∈ Icc a b)
    (hA : 0 < A) (hlo : ∀ t, 0 ≤ t → ∀ u, A ≤ dens n z t u)
    (hhi : ∀ t, 0 ≤ t → ∀ u, scaledDensity z t u ≤ d) :
    UniformBounds (Ici 0) z := by
  obtain ⟨l,R,hl,hb⟩ := F.dilation_bounds ha hh
  obtain ⟨β,hβ,hd⟩ := F.volume_clock hl hb
  obtain ⟨f,hf⟩ := datum_lift hφ
  obtain ⟨hc,hdiff,hv⟩ := F.volume_motion hβ hd (f:=f) hf
  let y := volumeOrbit z β
  have hmotion : GRW.Motion y p f (fun τ => multiplier p (Spherical.Space.S n f)
      (supp y τ) (dens n y τ)) (Ici 0) := by
    simp only [y,volume_support,volume_density,hf]
    exact hv
  have hσ (τ) (hτ : 0 ≤ τ) : HasDensity n (supp y τ) (dens n y τ) := by
    have ht := inverse_nonneg hβ hτ
    unfold y
    rw [volume_support,volume_density]
    exact (F.evolution.motion _ ht).1.scale (dilation_pos (F.volume_positive ht))
  obtain ⟨u⟩ := directions_nonempty n
  have hB := ha.trans_le ((hh 0 le_rfl u).1.trans (hh 0 le_rfl u).2)
  have hy (τ) (hτ : 0 ≤ τ) (v) : supp y τ v ∈ Icc (a/b) (b/a) ∧
      dens n y τ v ∈ Icc (l^n*A) d := by
    have ht := inverse_nonneg hβ hτ
    unfold y
    rw [volume_support,volume_density]
    exact ⟨normalized_bounds (h:=Spherical.Space.S n (z (β.symm τ))) ha (hh _ ht) v,
      mul_le_mul (pow_le_pow_left₀ hl.le (hb _ ht).1 n) (hlo _ ht v) hA.le
        (pow_nonneg (hl.le.trans (hb _ ht).1) n),hhi _ ht v⟩
  have hpos : ∀ v, 0 < Spherical.Space.S n f v := by rw [hf]; exact F.evolution.posφ
  obtain ⟨m,M,hm,hM,h⟩ := GRW.volume hn hpos hc hdiff hmotion hσ
    (div_pos ha hB) (mul_pos (pow_pos hl _) hA) hy
  have hR := hl.trans_le ((hb 0 le_rfl).1.trans (hb 0 le_rfl).2)
  refine bounds_of_inverse ha (mul_pos hl hm) (mul_pos hR hM) hh ?_
  intro t ht v r hr i
  have hc' := dilation_pos (F.volume_positive ht)
  have hβt : 0 ≤ β t := hβ ▸ β.monotone (show 0 ≤ t from ht)
  have hr' : PrincipalRadii (supp y (β t)) v (fun j => dilation (supp z t) * r j) := by
    unfold y
    rw [volume_support,β.symm_apply_apply]
    exact hr.scale hc'
  have hk := h (β t) hβt v _ hr' i
  have he : dilation (supp z t) * (dilation (supp z t) * r i)⁻¹ = (r i)⁻¹ := by
    rw [mul_inv,mul_inv_cancel_left₀ hc'.ne']
  rw [← he]
  exact ⟨mul_le_mul (hb _ ht).1 hk.1 hm.le hc'.le,
    mul_le_mul (hb _ ht).2 hk.2 (hm.le.trans hk.1) hR.le⟩

end VolumeCurvature

/-- The two Gauss curvature estimates on pp. 271–272. We apply
Lemma 9.2 of Ivaki (2016) for the upper bound. The lower bound
follows from Lemma 7 on the rescaled time intervals. -/
theorem global_bounds_of_le (hn : 0 < n) (hp : p ≤ (n:ℝ)+1)
    (hφ : Newton.Smooth φ) (hφ₀ : ∀ u : Sphere n, 0 < φ u.val)
    {s : Ambient n → ℝ} (hs : Newton.Smooth s) (hpos : ∀ u : Sphere n, 0 < s u.val)
    (F : Started hn p φ z) (ha : 0 < a) (hh : ∀ t, 0 ≤ t → ∀ u, supp z t u ∈ Icc a b) :
    UniformBounds (Ici 0) z := by
  obtain ⟨d,_,hhi⟩ := F.normalized_density hφ hs hpos ha hh
  have G := Trajectory.global F.flow
  obtain ⟨A,hA,hlo⟩ := Ivaki.lemma_9_2 hn hp hφ hφ₀ (convex_Ici _) le_rfl
    (fun t _ ht => by rwa [interior_Ici]) G.cont (G.diff hφ) G.eqn ha (fun t ht _ => hh t ht)
  exact F.volume_curvatures hφ ha hh hA (fun t ht => hlo t ht ht) hhi

/-- For the additional smooth convergence when p > n+1 we use
the speed estimate of the principal-radii flow for the upper bound. -/
theorem global_bounds (hn : 0 < n) (hφ : Newton.Smooth φ) (hφ₀ : ∀ u : Sphere n, 0 < φ u.val)
    {s : Ambient n → ℝ} (hs : Newton.Smooth s) (hpos : ∀ u : Sphere n, 0 < s u.val)
    (F : Started hn p φ z) (ha : 0 < a) (hh : ∀ t, 0 ≤ t → ∀ u, supp z t u ∈ Icc a b) :
    UniformBounds (Ici 0) z := by
  rcases le_or_gt p ((n:ℝ)+1) with hp | _
  · exact global_bounds_of_le hn hp hφ hφ₀ hs hpos F ha hh
  obtain ⟨d,_,hhi⟩ := F.normalized_density hφ hs hpos ha hh
  have G := Trajectory.global F.flow
  obtain ⟨A,hA,hlo⟩ := Estimates.lemma_2_9_full hn le_rfl hφ hφ₀ (convex_Ici _) le_rfl
    (fun t _ ht => by rwa [interior_Ici]) G.cont (G.diff hφ) G.eqn ha (fun t ht _ => hh t ht)
  exact F.volume_curvatures hφ ha hh hA (fun t ht => hlo t ht ht) hhi

end UnifiedFlow

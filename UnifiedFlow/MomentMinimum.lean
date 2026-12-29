module
public import UnifiedFlow.BoundsReflection

@[expose] public section
noncomputable section

open Set Filter Topology MeasureTheory Metric
open scoped RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow
open RadiiFlow.Entropy

namespace UnifiedFlow
namespace Center
open Bounds
set_option maxHeartbeats 600000

variable {n : ℕ} {p a b : ℝ} {K : ConvexBody (Ambient n)} {s φ : Profile n}

variable {δ r R : ℝ} {y z : Ambient n}

/-- The support function after translation by −y. -/
def gap (K : ConvexBody (Ambient n)) (y : Ambient n) : Profile n :=
  fun u => profile K u - ⟪y,u.val⟫

theorem profile_support (K : ConvexBody (Ambient n)) : Support.IsSupport K (profile K) :=
  fun u => ⟨K.exists_mem_inner_eq_innerSupportFun u.val,by
    rintro _ ⟨x,hx,rfl⟩
    exact ConvexBody.inner_le_innerSupportFun u.val hx⟩

theorem gap_eq (K : ConvexBody (Ambient n)) (y : Ambient n) :
    gap K y = profile ((-y) +ᵥ K) := by
  ext u
  rw [gap,profile,profile,ConvexBody.innerSupportFun_vadd,inner_neg_left]
  ring

theorem gap_cont (K : ConvexBody (Ambient n)) (y : Ambient n) : Continuous (gap K y) :=
  (profile_cont K).sub (continuous_const.inner continuous_subtypeVal)

def core (K : ConvexBody (Ambient n)) (δ : ℝ) :=
  {y : Ambient n | ∀ u, δ ≤ gap K y u}

theorem core_subset (hδ : 0 ≤ δ) : core K δ ⊆ (K : Set (Ambient n)) := by
  intro y hy
  refine mem_of_support_le K.isCompact K.convex K.nonempty (profile_support K) ?_
  exact fun u => sub_nonneg.mp (hδ.trans (hy u))

theorem core_compact (K : ConvexBody (Ambient n)) (hδ : 0 ≤ δ) :
    IsCompact (core K δ) := by
  apply K.isCompact.of_isClosed_subset _ (core_subset hδ)
  simp only [core,gap,ofPred_forall]
  exact isClosed_iInter fun _ =>
    isClosed_le continuous_const (continuous_const.sub (continuous_id.inner continuous_const))

theorem core_nhds (hr : δ < r) (hy : y ∈ core K r) : core K δ ∈ 𝓝 y := by
  refine Metric.mem_nhds_iff.mpr ⟨r-δ,sub_pos.mpr hr,?_⟩
  intro x hx u
  have he := real_inner_le_norm (x-y) u.val
  rw [inner_sub_left,norm_eq_of_mem_sphere,mul_one] at he
  rw [mem_ball,dist_eq_norm] at hx
  have hh : r ≤ gap K y u := hy u
  unfold gap at *
  linarith

theorem exists_core (hi : (interior (K : Set (Ambient n))).Nonempty) :
    ∃ (z : Ambient n) (r : ℝ), 0 < r ∧ z ∈ core K r := by
  obtain ⟨z,hz⟩ := hi
  obtain ⟨r,hr,hB⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (mem_interior_iff_mem_nhds.mp hz)
  refine ⟨z,r,hr,fun u => ?_⟩
  have hx : z + r • u.val ∈ K := hB (by
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,norm_eq_of_mem_sphere,
      Real.norm_eq_abs,abs_of_pos hr,mul_one])
  have h := (profile_support K).inner_le hx u
  rw [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere] at h
  change r ≤ gap K z u
  unfold gap
  linarith

def energy (K : ConvexBody (Ambient n)) (p : ℝ) (φ : Profile n) (y : Ambient n) :=
  moment (dω n) φ p (gap K y)

theorem energy_cont (K : ConvexBody (Ambient n)) (p : ℝ)
    (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u) (hδ : 0 < δ) :
    ContinuousOn (energy K p φ) (core K δ) := by
  refine continuousOn_integral_of_compact_support (f := fun y u => gap K y u ^ p / φ u)
    isCompact_univ ?_ (fun _ x _ hx => (hx (mem_univ x)).elim)
  have hc : Continuous (Function.uncurry (gap K)) :=
    ((profile_cont K).comp continuous_snd).sub
      (continuous_fst.inner (continuous_subtypeVal.comp continuous_snd))
  have hcon : ContinuousOn (Function.uncurry (gap K)) (core K δ ×ˢ univ) := hc.continuousOn
  exact (hcon.rpow_const (fun x hx => Or.inl (hδ.trans_le (hx.1 x.2)).ne')).div
    (hφ.comp continuous_snd).continuousOn (fun _ _ => (hφ₀ _).ne')

theorem energy_deriv (p : ℝ) (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u)
    (hδ : 0 < δ) (hy : y ∈ core K δ) (v : Ambient n) :
    HasDerivAt (fun t : ℝ => energy K p φ (y + t • v))
      (-p * ∫ u : Sphere n, ⟪u.val,v⟫ * (gap K y u ^ (p-1) / φ u) ∂dω n) 0 := by
  let D := {t : ℝ | y + t • v ∈ core K (δ/2)}
  have hd : (0:ℝ) ∈ interior D := by
    have hc : Continuous (fun t : ℝ => y + t • v) := by fun_prop
    apply mem_interior_iff_mem_nhds.mpr
    apply hc.continuousAt.preimage_mem_nhds
    rw [zero_smul,add_zero]
    exact core_nhds (half_lt_self hδ) hy
  let A := fun (t : ℝ) u => gap K (y + t • v) u
  let G := fun (t : ℝ) (u : Sphere n) => -p * (⟪u.val,v⟫ * (A t u ^ (p-1) / φ u))
  have hc : Continuous (Function.uncurry A) := by
    exact ((profile_cont K).comp continuous_snd).sub
      ((continuous_const.add (continuous_fst.smul continuous_const)).inner
        (continuous_subtypeVal.comp continuous_snd))
  have hcon : ContinuousOn (Function.uncurry A) (D ×ˢ univ) := hc.continuousOn
  have hp (t) (ht : t ∈ D) (u : Sphere n) : 0 < A t u := (half_pos hδ).trans_le (ht u)
  have hq (q : ℝ) :
      ContinuousOn (Function.uncurry fun t u => A t u ^ q / φ u) (D ×ˢ univ) :=
    (hcon.rpow_const (fun x hx => Or.inl (hp x.1 hx.1 x.2).ne')).div
      (hφ.comp continuous_snd).continuousOn (fun _ _ => (hφ₀ _).ne')
  have hg : ContinuousOn (Function.uncurry G) (D ×ˢ univ) :=
    continuousOn_const.fun_mul
      (((continuous_subtypeVal.comp continuous_snd).inner continuous_const).continuousOn.fun_mul
        (hq (p-1)))
  have he : HasDerivAt (fun t : ℝ => energy K p φ (y + t • v)) (∫ u, G 0 u ∂dω n) 0 := by
    refine diff_int (F := fun t u => A t u ^ p / φ u) (G := G) (hq p)
      (hg.mono (fun _ hx => ⟨interior_subset hx.1,hx.2⟩)) ?_ hd
    intro t ht u
    have ha : HasDerivAt (fun t : ℝ => A t u) (-⟪v,u.val⟫) t := by
      simp only [A,gap,inner_add_left,real_inner_smul_left]
      simpa using (((hasDerivAt_id' t).mul_const ⟪v,u.val⟫).const_add
        ⟪y,u.val⟫).const_sub (profile K u)
    apply ((ha.rpow_const (p := p) (Or.inl (hp t (interior_subset ht) u).ne')).div_const
      (φ u)).congr_deriv
    unfold G
    rw [real_inner_comm v]
    ring
  apply he.congr_deriv
  simp only [G,A,zero_smul,add_zero,integral_const_mul]


theorem inward_deriv_nonneg (hp : p < 0) (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u)
    (hδ : 0 < δ) (hy : y ∈ core K δ) (hz : z ∈ core K δ)
    (hm : IsMinOn (energy K p φ) (core K δ) y) :
    0 ≤ ∫ u : Sphere n, ⟪u.val,z-y⟫ * (gap K y u ^ (p-1) / φ u) ∂dω n := by
  apply nonneg_of_mul_nonneg_right _ (neg_pos.mpr hp)
  apply ge_of_tendsto (energy_deriv p hφ hφ₀ hδ hy (z-y)).tendsto_slope_zero_right
  filter_upwards [eventually_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with t ht ht'
  rw [zero_add,zero_smul,add_zero,smul_eq_mul]
  apply mul_nonneg (inv_nonneg.mpr (le_of_lt ht))
  apply sub_nonneg.mpr
  apply hm
  intro u
  have h₁ : δ ≤ gap K y u := hy u
  have h₂ : δ ≤ gap K z u := hz u
  unfold gap at *
  rw [inner_add_left,real_inner_smul_left,inner_sub_left]
  nlinarith [mul_nonneg (le_of_lt ht) (sub_nonneg.mpr h₂),
    mul_nonneg (sub_nonneg.mpr (le_of_lt ht')) (sub_nonneg.mpr h₁)]

theorem center_of_minimum (hp : p < 0) (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u)
    (hδ : 0 < δ) (hr : δ < r) (hy : y ∈ core K r)
    (hm : IsMinOn (energy K p φ) (core K δ) y) : Centered p φ (gap K y) := by
  intro v
  refine (mul_eq_zero.mp ?_).resolve_left (neg_ne_zero.mpr hp.ne)
  refine hm.hasLineDerivAt_eq_zero (energy_deriv p hφ hφ₀ (hδ.trans hr) hy v) ?_
  have hc : Continuous (fun t : ℝ => y + t • v) := by fun_prop
  apply hc.continuousAt.preimage_mem_nhds
  rw [zero_smul,add_zero]
  exact core_nhds hr hy

theorem derivative_bound (hp : p < 0) (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u)
    (hδ : 0 < δ) (hr : δ ≤ r) (hy : y ∈ core K δ) (hz : z ∈ core K r)
    (hm : IsMinOn (energy K p φ) (core K δ) y) :
    moment (dω n) φ (p-1) (gap K y) ≤ energy K p φ z / r := by
  have hz' : z ∈ core K δ := fun u => hr.trans (hz u)
  have he := inward_deriv_nonneg hp hφ hφ₀ hδ hy hz' hm
  have hh (u) : 0 < gap K y u := hδ.trans_le (hy u)
  have hw := weight_cont hφ hφ₀ (gap_cont K y) hh (p-1)
  have h₁ : Integrable _ (dω n) := int_of_cont (weight_cont hφ hφ₀ (gap_cont K y) hh p)
  have h₂ : Integrable (fun u : Sphere n => ⟪u.val,z-y⟫ * (gap K y u ^ (p-1) / φ u)) (dω n) :=
    int_of_cont ((continuous_subtypeVal.inner continuous_const).mul hw)
  rw [le_div_iff₀' (hδ.trans_le hr)]
  refine le_trans ?_ (le_trans (sub_le_self (energy K p φ y) he) (hm hz'))
  unfold energy moment
  rw [← integral_const_mul, ← integral_sub h₁ h₂]
  refine integral_mono ((int_of_cont hw).const_mul _) (h₁.sub h₂) fun u => ?_
  dsimp only
  have heq : gap K y u * (gap K y u ^ (p-1) / φ u) = gap K y u ^ p / φ u := by
    rw [← mul_div_assoc,Real.rpow_sub_one (hh u).ne',mul_div_cancel₀ _ (hh u).ne']
  rw [← heq,← sub_mul]
  apply mul_le_mul_of_nonneg_right _ (div_nonneg (Real.rpow_nonneg (hh u).le _) (hφ₀ u).le)
  have hzu : r ≤ gap K z u := hz u
  unfold gap at *
  rw [inner_sub_right,real_inner_comm z u.val,real_inner_comm y u.val]
  linarith

end Center
end UnifiedFlow

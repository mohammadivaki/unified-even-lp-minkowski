module

public import UnifiedFlow.HausdorffMetric

/-! # The purely geometric C¹ implication in Section 4.1

A supporting point of a nearby convex body gives a one-sided difference
quotient bound for its support function. Uniform differentiability of the
limiting support function on the sphere then controls all first derivatives. -/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory InnerProductSpace
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow RadiiFlow.Motion

namespace UnifiedFlow

variable {n : ℕ} {p c : ℝ} {D : Set ℝ} {g : Profile n}
    {Z L : Surface n} {X : ℝ → Surface n}
    {ν : ℝ → Sphere n → Sphere n} {K : ConvexBody (Ambient n)}

namespace Hausdorff
open ConvexBody

theorem support_diff (K J : ConvexBody (Ambient n)) (x : Ambient n) :
    K.innerSupportFun x - J.innerSupportFun x ≤ dist K J * ‖x‖ := by
  rw [sub_le_iff_le_add']
  refine innerSupportFun_le_iff.mpr fun y hy => ?_
  obtain ⟨z,hz,he⟩ := J.isCompact.exists_infDist_eq_dist J.nonempty y
  have hd : ‖y-z‖ ≤ dist K J := by
    rw [← dist_eq_norm,← he,← hausdorffDist_coe]
    exact Metric.infDist_le_hausdorffDist_of_mem hy hausdorffEDist_ne_top
  rw [show ⟪y,x⟫ = ⟪z,x⟫ + ⟪y-z,x⟫ by rw [inner_sub_left]; ring]
  exact add_le_add (inner_le_innerSupportFun x hz)
    ((real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hd (norm_nonneg _)))

theorem uniform_tangent (hK : K.IsSmoothStrictlyConvex) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ ∀ u v : Directions n,
      K.innerSupportFun (u.val + t • v.val) - K.innerSupportFun u.val -
        t * fderiv ℝ K.innerSupportFun u.val v.val ≤ ε * t := by
  let H := K.innerSupportFun
  have h : ∀ᶠ t in 𝓝 (0:ℝ), ∀ z ∈ (univ : Set (Directions n × Directions n)),
      H (z.1.val + t • z.2.val) - H z.1.val - t * fderiv ℝ H z.1.val z.2.val ≤ ε * ‖t‖ := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    rintro ⟨u,v⟩ _
    have hs : ContDiffAt ℝ ∞ H u.val := ((isSmoothStrictlyConvex_def _).mp hK).1.contDiffAt
      (isClosed_singleton.isOpen_compl.mem_nhds (norm_ne_zero_iff.mp (by simp)))
    let U := fun p : ℝ × (Directions n × Directions n) => p.2.1.val
    let V := fun p : ℝ × (Directions n × Directions n) => p.2.2.val
    let z := ((0:ℝ),u,v)
    have hu : Tendsto U (𝓝 z) (𝓝 u.val) := by
      exact (continuous_subtypeVal.comp (continuous_fst.comp continuous_snd)).continuousAt
    have hv : Tendsto V (𝓝 z) (𝓝 v.val) := by
      exact (continuous_subtypeVal.comp (continuous_snd.comp continuous_snd)).continuousAt
    have ht : Tendsto Prod.fst (𝓝 z) (𝓝 (0:ℝ)) := continuousAt_fst
    have hu' : Tendsto (fun p => U p + p.1 • V p) (𝓝 z) (𝓝 u.val) := by
      simpa only [zero_smul,add_zero] using hu.add (ht.smul hv)
    have hd := hs.hasStrictFDerivAt (hs.differentiableAt (by simp)).hasFDerivAt (by simp)
    have h₁ := (hu'.prodMk_nhds hu).eventually (hd.isLittleO.bound (half_pos hε))
    have h₂ := (hs.fderiv_right (m:=∞) (by simp)).continuousAt.tendsto.comp hu
    filter_upwards [h₁,Metric.tendsto_nhds.mp h₂ _ (half_pos hε)] with p hp hq
    change ‖H (U p + p.1 • V p) - H (U p) -
      fderiv ℝ H u.val (U p + p.1 • V p - U p)‖ ≤
      ε / 2 * ‖U p + p.1 • V p - U p‖ at hp
    have hv₀ : ‖V p‖ = 1 := norm_eq_of_mem_sphere p.2.2
    rw [add_sub_cancel_left,map_smul,smul_eq_mul,norm_smul,hv₀,mul_one] at hp
    have h₃ := (fderiv ℝ H (U p) - fderiv ℝ H u.val).le_opNorm (V p)
    rw [hv₀,mul_one,← dist_eq_norm] at h₃
    change ‖fderiv ℝ H (U p) (V p) - fderiv ℝ H u.val (V p)‖ ≤ _ at h₃
    have h₄ := mul_le_mul_of_nonneg_left (h₃.trans hq.le) (norm_nonneg p.1)
    rw [← norm_mul] at h₄
    change H (U p + p.1 • V p) - H (U p) - p.1 * fderiv ℝ H (U p) (V p) ≤ ε * ‖p.1‖
    have h₅ := (neg_le_abs _).trans h₄
    linarith only [(le_abs_self _).trans hp,h₅]
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t < 1 := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)]
      with t h₁ h₂ using ⟨h₁,h₂⟩
  obtain ⟨t,⟨ht,ht'⟩,ht''⟩ := (he.and (h.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨t,ht,le_of_lt ht',fun u v => ?_⟩
  simpa only [Real.norm_of_nonneg (show 0 ≤ t from le_of_lt ht)] using ht'' (u,v) (mem_univ _)

theorem one_sided {J : ConvexBody (Ambient n)} (hJ : J.IsSmoothStrictlyConvex)
    {t ε : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (u v : Directions n)
    (hw : K.innerSupportFun (u.val + t • v.val) - K.innerSupportFun u.val -
        t * fderiv ℝ K.innerSupportFun u.val v.val ≤ ε * t)
    (h : dist J K ≤ ε*t/3) :
    fderiv ℝ J.innerSupportFun u.val v.val - fderiv ℝ K.innerSupportFun u.val v.val ≤ 2*ε := by
  have hn : u.val ≠ 0 := norm_ne_zero_iff.mp (by simp)
  have hc := (isC2Plus_iff.mp hJ.isC2Plus).1
  have hh := inner_gradient_le_of_subadd hc
    (fun x _ hx => J.innerSupportFun_smul_of_nonneg x hx)
    J.innerSupportFun_add_le hn (u.val+t • v.val)
  rw [inner_add_right,real_inner_smul_right,inner_gradient_self_eq hc
    (fun x _ hx => J.innerSupportFun_smul_of_nonneg x hx) hn,inner_gradient_left] at hh
  have h₁ : ‖u.val + t • v.val‖ ≤ 2 := by
    apply (norm_add_le ..).trans
    rw [norm_smul,norm_eq_of_mem_sphere,norm_eq_of_mem_sphere,Real.norm_of_nonneg ht.le]
    linarith
  have h₂ := (support_diff J K _).trans (mul_le_mul_of_nonneg_left h₁ dist_nonneg)
  have h₃ := support_diff K J u.val
  rw [norm_eq_of_mem_sphere,dist_comm] at h₃
  apply le_of_mul_le_mul_left _ ht
  linarith only [h,hh,hw,h₂,h₃]

/-- Hausdorff convergence alone implies C¹ convergence of the support
functions here. There are no uniform second derivative bounds in the hypotheses. -/
theorem c1_of_hausdorff {ι : Type*} {l : Filter ι} {B : ι → ConvexBody (Ambient n)}
    (hB : ∀ i, (B i).IsSmoothStrictlyConvex) (hK : K.IsSmoothStrictlyConvex)
    (ht : Tendsto B l (𝓝 K)) :
    C1 l (fun i => (B i).innerSupportFun) K.innerSupportFun := by
  constructor
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp ht _ hε] with i hi x hx
    have he : ‖x‖ = 1 := norm_eq_of_mem_sphere (⟨x,hx⟩ : Directions n)
    have h₁ := support_diff K (B i) x
    have h₂ := support_diff (B i) K x
    rw [he,dist_comm] at h₁
    rw [he] at h₂
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨t,ht₀,ht',hw⟩ := uniform_tangent hK (show 0 < ε/4 by positivity)
    filter_upwards [Metric.tendsto_nhds.mp ht (ε/4*t/3) (by positivity)] with i hi x hx
    let u : Directions n := ⟨x,hx⟩
    rw [dist_comm,dist_eq_norm]
    apply lt_of_le_of_lt _ (show 2*(ε/4) < ε by linarith)
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
    intro y hy
    let v : Directions n := ⟨y,by simp [hy]⟩
    have h₁ := one_sided (hB i) ht₀ ht' u v (hw u v) hi.le
    have h₂ := one_sided (hB i) ht₀ ht' u (-v) (hw u (-v)) hi.le
    rw [show (-v).val = -v.val from rfl,map_neg,map_neg] at h₂
    change ‖fderiv ℝ (B i).innerSupportFun u.val v.val -
      fderiv ℝ K.innerSupportFun u.val v.val‖ ≤ _
    rw [Real.norm_eq_abs,abs_le]
    exact ⟨by linarith,h₁⟩

variable {ι : Type*} {l : Filter ι} {Y : ι → Surface n}
    {B : ι → ConvexBody (Ambient n)}

theorem geometric_limit (hY : ∀ i, Encloses (Y i) (B i)) (hL : Encloses L K)
    (hc : UnifiedFlow.SmoothLimit l (fun i => Embedding.support (Y i)) (Embedding.support L)) :
    GeometricLimit l Y B L K := by
  have he : (fun i => (B i).innerSupportFun) = fun i => extend (Embedding.support (Y i)) :=
    funext fun i => (hY i).support
  have h : TendstoUniformlyOn (fun i => (B i).innerSupportFun) K.innerSupportFun l
      (sphere 0 1) := by
    rw [he,hL.support]
    exact uniform_of_smooth hc.1
  have ht := tendsto_body h
  have h₁ := c1_of_hausdorff (fun i => (hY i).smooth) hL.smooth ht
  refine ⟨ht,?_,h₁,c1_of_smooth hc.2⟩
  simp only [ConvexBody.hausdorffDist_coe]
  exact tendsto_iff_dist_tendsto_zero.mp ht

end Hausdorff
end UnifiedFlow

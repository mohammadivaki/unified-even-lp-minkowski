module

public import UnifiedFlow.HausdorffBodies

/-! # Hausdorff and C¹ convergence in Section 4.1 -/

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
open RadiiFlow.Orbit
variable {ι : Type*} {l : Filter ι} {J : ConvexBody (Ambient n)}
    {Y : ι → Surface n} {B : ι → ConvexBody (Ambient n)}

/-- C¹ convergence on the sphere using smooth ambient extensions.
Restriction of the first derivative to tangent vectors gives the intrinsic differential. -/
def C1 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (l : Filter ι) (f : ι → Ambient n → E) (g : Ambient n → E) : Prop :=
  TendstoUniformlyOn f g l (sphere 0 1) ∧
  TendstoUniformlyOn (fun i => fderiv ℝ (f i)) (fderiv ℝ g) l (sphere 0 1)

theorem uniform_of_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ι → Ambient n → E} {h : Ambient n → E} (hc : UnifiedFlow.Convergence l f h) :
    TendstoUniformlyOn f h l (sphere 0 1) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hc 0) ε hε] with i hi x hx
  simpa only [iteratedFDeriv_zero_eq_comp,Function.comp_apply,dist_eq_norm,← map_sub,LinearIsometryEquiv.norm_map]
    using hi x hx

theorem c1_of_smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ι → Ambient n → E} {h : Ambient n → E} (hc : UnifiedFlow.Convergence l f h) :
    C1 l f h := by
  refine ⟨uniform_of_smooth hc,?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hc 1) ε hε] with i hi x hx
  have he := hi x hx
  rw [iteratedFDeriv_succ_eq_comp_right,iteratedFDeriv_succ_eq_comp_right,Function.comp_apply,
      Function.comp_apply,(continuousMultilinearCurryRightEquiv' ℝ 0 (Ambient n) E).symm.isometry.dist_eq]
      at he
  simpa only [iteratedFDeriv_zero_eq_comp,Function.comp_apply,dist_eq_norm,
      ← map_sub,LinearIsometryEquiv.norm_map] using he

theorem dist_le {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ x ∈ sphere (0 : Ambient n) 1, dist (K.innerSupportFun x) (J.innerSupportFun x) ≤ ε) :
    dist K J ≤ ε := by
  rw [ConvexBody.dist_eq_sSup_closedBall_abs_supportFun_sub]
  apply csSup_le ((Metric.nonempty_closedBall.mpr zero_le_one).image _)
  rintro _ ⟨f,hf,rfl⟩
  let x := (toDual ℝ (Ambient n)).symm f
  have he : toDual ℝ (Ambient n) x = f := LinearIsometryEquiv.apply_symm_apply _ _
  have hx : ‖x‖ ≤ 1 := by
    rw [Metric.mem_closedBall,dist_zero_right] at hf
    simpa [x] using hf
  change |K.supportFun f - J.supportFun f| ≤ ε
  rw [← he,← ConvexBody.innerSupportFun_eq_supportFun_toDual,
    ← ConvexBody.innerSupportFun_eq_supportFun_toDual,← Real.dist_eq]
  by_cases hn : x = 0
  · rwa [hn,ConvexBody.innerSupportFun_zero,ConvexBody.innerSupportFun_zero,dist_self]
  let u : Directions n := ⟨‖x‖⁻¹ • x,by simp [norm_smul,hn]⟩
  have hu : ‖x‖ • u.val = x := smul_inv_smul₀ (norm_ne_zero_iff.mpr hn) _
  have ha (L : ConvexBody (Ambient n)) : L.innerSupportFun x = ‖x‖ * L.innerSupportFun u.val :=
    (congrArg L.innerSupportFun hu.symm).trans
      (L.innerSupportFun_smul_of_nonneg u.val (norm_nonneg x))
  rw [ha K,ha J,Real.dist_eq,← mul_sub,abs_mul,abs_of_nonneg (norm_nonneg _),← Real.dist_eq]
  exact (mul_le_of_le_one_left dist_nonneg hx).trans (h _ u.prop)

theorem tendsto_body (hc : TendstoUniformlyOn (fun i => (B i).innerSupportFun)
    K.innerSupportFun l (sphere 0 1)) : Tendsto B l (𝓝 K) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hc _ (half_pos hε)] with i hi
  refine lt_of_le_of_lt (dist_le (half_pos hε).le ?_) (half_lt_self hε)
  exact fun x hx => (dist_comm _ _).le.trans (hi x hx).le

structure GeometricLimit (l : Filter ι) (Y : ι → Surface n) (B : ι → ConvexBody (Ambient n))
    (L : Surface n) (K : ConvexBody (Ambient n)) : Prop where
  bodies : Tendsto B l (𝓝 K)
  hausdorff : Tendsto (fun i => hausdorffDist (B i : Set (Ambient n)) (K : Set (Ambient n))) l (𝓝 0)
  support : C1 l (fun i => (B i).innerSupportFun) K.innerSupportFun
  gauss : C1 l (fun i => inverseGauss (Embedding.support (Y i))) (inverseGauss (Embedding.support L))

end Hausdorff
end UnifiedFlow

module

public import RadiiFlow.Basic
public import PaperLib.Geometry.Convex.DualCurvature.Basic
public import PaperLib.Geometry.Convex.MixedVolume.MinkowskiPolytope
public import PaperLib.Geometry.Convex.PolarSection
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-! # Section 4.1. Passage to the limit in the surface area measures

The limit is only a convex body containing the origin in its interior.
We use Hausdorff continuity of the integrals of continuous test functions
against area measures. No spatial derivative estimates enter the argument. -/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory ConvexBody
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow

namespace UnifiedFlow.WeakMeasure

variable {n : ℕ} {p c a b : ℝ} {φ : Profile n}
    {B : ℕ → ConvexBody (Ambient n)} {K : ConvexBody (Ambient n)}

/-- The support functions on the unit sphere differ by at most
the Hausdorff distance. -/
theorem support_bound (K J : ConvexBody (Ambient n)) (u : Sphere n) :
    K.innerSupportFun u.val - J.innerSupportFun u.val ≤ dist K J := by
  rw [sub_le_iff_le_add']
  refine innerSupportFun_le_iff.mpr fun y hy => ?_
  obtain ⟨z,hz,he⟩ := J.isCompact.exists_infDist_eq_dist J.nonempty y
  have hd : ‖y-z‖ ≤ dist K J := by
    rw [← dist_eq_norm,← he,← hausdorffDist_coe]
    exact Metric.infDist_le_hausdorffDist_of_mem hy hausdorffEDist_ne_top
  rw [show ⟪y,u.val⟫ = ⟪z,u.val⟫ + ⟪y-z,u.val⟫ by rw [inner_sub_left]; ring]
  exact add_le_add (inner_le_innerSupportFun u.val hz)
    ((real_inner_le_norm _ _).trans (by simpa using hd))

theorem support_continuous :
    Continuous (fun z : ConvexBody (Ambient n) × Sphere n => z.1.innerSupportFun z.2.val) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨K,u⟩
  rw [ContinuousAt,Metric.tendsto_nhds]
  intro ε hε
  have h₁ : Tendsto Prod.fst (𝓝 (K,u)) (𝓝 K) := continuousAt_fst
  have h₂ : Tendsto (fun z : ConvexBody (Ambient n) × Sphere n => K.innerSupportFun z.2.val)
      (𝓝 (K,u)) (𝓝 (K.innerSupportFun u.val)) :=
    ((Convex.continuous_innerSupportFun_sphere K).comp continuous_snd).continuousAt
  filter_upwards [Metric.tendsto_nhds.mp h₁ _ (half_pos hε),
    Metric.tendsto_nhds.mp h₂ _ (half_pos hε)] with z hz hz'
  have h₃ := support_bound z.1 K z.2
  have h₄ := support_bound K z.1 z.2
  rw [dist_comm] at h₄
  rw [Real.dist_eq,abs_lt] at hz' ⊢
  constructor <;> linarith

theorem limit_inside (hB : Tendsto B atTop (𝓝 K)) (ha : 0 < a)
    (hh : ∀ i, ∀ u : Sphere n, a ≤ (B i).innerSupportFun u.val) :
    (0 : Ambient n) ∈ interior (K : Set (Ambient n)) := by
  rw [← Convex.wulffShape_innerSupportFun_eq K]
  refine Convex.zero_mem_interior_wulffShape (Convex.continuous_innerSupportFun_sphere K) (fun u => ha.trans_le ?_)
  have ht : Tendsto (fun i => (B i).innerSupportFun u.val) atTop (𝓝 (K.innerSupportFun u.val)) :=
    support_continuous.continuousAt.tendsto.comp (hB.prodMk_nhds tendsto_const_nhds)
  exact ge_of_tendsto ht (Eventually.of_forall fun i => hh i u)

/-- The density in the weak limit equation. -/
def rhs (p c : ℝ) (φ : Profile n) (K : ConvexBody (Ambient n)) (u : Sphere n) :=
  c * K.innerSupportFun u.val ^ (p-1) / φ u

theorem rhs_pos (hK : (0 : Ambient n) ∈ interior (K : Set (Ambient n)))
    (hp : ∀ u, 0 < φ u) (hc : 0 < c) (u : Sphere n) : 0 < rhs p c φ K u :=
  div_pos (mul_pos hc (Real.rpow_pos_of_pos ((K.innerSupportFun_pos_iff hK).mpr
    (norm_ne_zero_iff.mp (by simp))) _)) (hp u)

theorem rhs_cont (hK : (0 : Ambient n) ∈ interior (K : Set (Ambient n)))
    (hφ : Continuous φ) (hp : ∀ u, 0 < φ u) : Continuous (rhs p c φ K) :=
  (continuous_const.mul ((Convex.continuous_innerSupportFun_sphere K).rpow_const (fun _ =>
    Or.inl ((K.innerSupportFun_pos_iff hK).mpr (norm_ne_zero_iff.mp (by simp))).ne'))).div
      hφ (fun u => (hp u).ne')

theorem rhs_equation (hK : (0 : Ambient n) ∈ interior (K : Set (Ambient n)))
    (hp : ∀ u, 0 < φ u) (u : Sphere n) :
    φ u * K.innerSupportFun u.val ^ (1-p) * rhs p c φ K u = c := by
  have hh : 0 < K.innerSupportFun u.val := (K.innerSupportFun_pos_iff hK).mpr
    (norm_ne_zero_iff.mp (by simp))
  rw [rhs,show p-1 = -(1-p) by ring,Real.rpow_neg hh.le]
  field_simp [hp u]
  exact mul_div_cancel_left₀ _ (hp u).ne'

theorem rhs_integral (hB : Tendsto B atTop (𝓝 K))
    (hK : (0 : Ambient n) ∈ interior (K : Set (Ambient n))) (hφ : Continuous φ)
    (hp : ∀ u, 0 < φ u) (f : C(Sphere n,ℝ)) :
    Tendsto (fun i => ∫ u, f u * rhs p c φ (B i) u ∂dω n) atTop
      (𝓝 (∫ u, f u * rhs p c φ K u ∂dω n)) := by
  let U := {J : ConvexBody (Ambient n) | ∀ u : Sphere n, 0 < J.innerSupportFun u.val}
  have hk : K ∈ U := fun _ => (K.innerSupportFun_pos_iff hK).mpr
    (norm_ne_zero_iff.mp (by simp))
  have hU : U ∈ 𝓝 K := by
    have H : ∀ᶠ J in 𝓝 K, ∀ u ∈ (univ : Set (Sphere n)), 0 < J.innerSupportFun u.val := by
      apply isCompact_univ.eventually_forall_of_forall_eventually
      intro u _
      exact continuousAt_const.eventually_lt support_continuous.continuousAt (hk u)
    exact H.mono fun _ h u => h u (mem_univ _)
  let F (J : ConvexBody (Ambient n)) (u : Sphere n) := f u * rhs p c φ J u
  have hc : ContinuousOn F.uncurry (U ×ˢ univ) :=
    (f.continuous.comp continuous_snd).continuousOn.mul
      ((continuousOn_const.mul (support_continuous.continuousOn.rpow_const
        fun z hz => Or.inl (hz.1 z.2).ne')).div
        (hφ.comp continuous_snd).continuousOn (fun z _ => (hp z.2).ne'))
  have hi : ContinuousOn (fun J => ∫ u, F J u ∂dω n) U :=
    continuousOn_integral_of_compact_support isCompact_univ hc
      (fun _ x _ hx => (hx (mem_univ x)).elim)
  exact (hi.continuousAt hU).tendsto.comp hB

theorem integral_limit (hB : Tendsto B atTop (𝓝 K))
    (hK : (0 : Ambient n) ∈ interior (K : Set (Ambient n))) (hφ : Continuous φ)
    (hp : ∀ u, 0 < φ u)
    (hres : ∀ f : C(Sphere n,ℝ), Tendsto (fun i =>
      (∫ u, f u ∂areaMeasure n (B i)) -
      ∫ u, f u * (c * (B i).innerSupportFun u.val ^ (p-1) / φ u) ∂dω n) atTop (𝓝 0)) :
    ∀ f : C(Sphere n,ℝ), (∫ u, f u ∂areaMeasure n K) =
      ∫ u, f u * (c * K.innerSupportFun u.val ^ (p-1) / φ u) ∂dω n := by
  intro f
  have ht := (continuous_integral_areaMeasure n f).continuousAt.tendsto.comp hB
  have hi := rhs_integral (p:=p) (c:=c) hB hK hφ hp f
  exact sub_eq_zero.mp (tendsto_nhds_unique (ht.sub hi) (hres f))

end UnifiedFlow.WeakMeasure

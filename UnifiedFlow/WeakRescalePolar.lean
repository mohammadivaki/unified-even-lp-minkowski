module

public import UnifiedFlow.WeakRescale
public import UnifiedFlow.PolarGeometry
public import PaperLib.Geometry.Convex.RadialArea

@[expose] public section
noncomputable section
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
open RadiiFlow RadiiFlow.Motion RadiiFlow.Parabolic

namespace UnifiedFlow.WeakRescale
open ConvexBody

variable {n : ℕ} {p c : ℝ} {D : Set ℝ} {φ s : Ambient n → ℝ} {Z L : Surface n}
    {X : ℝ → Surface n} {ν : ℝ → Sphere n → Sphere n} {z : ℝ → Spherical.Space n}
    {a r : ℝ → ℝ} {hn : 0 < n} {g : Profile n}
    {B : ℝ → ConvexBody (Ambient n)} {K J : ConvexBody (Ambient n)}

set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 180000

variable {m : ℝ} {Y W : Polar.Body n}

/-- An inball of radius m gives the reciprocal bound on the polar body. -/
theorem dual_norm (hm : 0 < m) (h : ∀ u, m ≤ Y.h u) {x : Ambient n}
    (hx : x ∈ Y.dual.K) : ‖x‖ ≤ m⁻¹ := by
  by_cases he : x = 0
  · rw [he,norm_zero]; exact (inv_pos.mpr hm).le
  let u : Sphere n := ⟨‖x‖⁻¹ • x,by simp [norm_smul,he]⟩
  have hu : ‖x‖ • u.val = x := smul_inv_smul₀ (norm_ne_zero_iff.mpr he) _
  have hb : Y.K.innerSupportFun x ≤ 1 := innerSupportFun_le_iff.mpr
    (mem_polarBody.mp (show x ∈ Y.K.polarBody Y.inside from hx))
  have hc := Y.K.innerSupportFun_smul_of_nonneg u.val (norm_nonneg x)
  rw [hu] at hc
  rw [inv_eq_one_div,le_div_iff₀ hm]
  exact (mul_le_mul_of_nonneg_left (h u) (norm_nonneg x)).trans (hc.ge.trans hb)

/-- The Hausdorff distance of the polars is bounded by the original
distance divided by the square of a common inradius. -/
theorem dual_bound (hm : 0 < m) (hy : ∀ u, m ≤ Y.h u) (hw : ∀ u, m ≤ W.h u)
    (u : Sphere n) : Y.dual.h u - W.dual.h u ≤ dist Y.K W.K * (m⁻¹)^2 := by
  let d := dist Y.K W.K
  let b := 1 + d * m⁻¹
  have hd : 0 ≤ d := dist_nonneg
  have hb : 0 < b := by unfold b; positivity
  have hw' : W.dual.h u ≤ m⁻¹ :=
    innerSupportFun_le_iff.mpr fun x hx => (real_inner_le_norm x u.val).trans (by
      simpa using dual_norm hm hw hx)
  have he : Y.dual.h u ≤ b * W.dual.h u := by
    refine innerSupportFun_le_iff.mpr (fun x hx => ?_)
    have hl := dual_norm hm hy hx
    have hc : Y.K.innerSupportFun x ≤ 1 := innerSupportFun_le_iff.mpr
      (mem_polarBody.mp (show x ∈ Y.K.polarBody Y.inside from hx))
    have hj : W.K.innerSupportFun x ≤ b := by
      have h := Hausdorff.support_diff W.K Y.K x
      rw [dist_comm] at h
      exact (sub_le_iff_le_add'.mp h).trans (add_le_add hc (mul_le_mul_of_nonneg_left hl hd))
    have hx' : b⁻¹ • x ∈ W.dual.K := by
      apply mem_polarBody.mpr
      intro y h
      rw [real_inner_smul_right,inv_mul_le_iff₀ hb,mul_one]
      exact (inner_le_innerSupportFun x h).trans hj
    have hi := inner_le_innerSupportFun u.val hx'
    rw [real_inner_smul_left,inv_mul_le_iff₀ hb] at hi
    exact hi
  change _ ≤ d * _
  unfold b at he
  linarith only [he,mul_le_mul_of_nonneg_left hw' (mul_nonneg hd (inv_pos.mpr hm).le)]

theorem dual_dist (hm : 0 < m) (hy : ∀ u, m ≤ Y.h u) (hw : ∀ u, m ≤ W.h u) :
    dist Y.dual.K W.dual.K ≤ dist Y.K W.K * (m⁻¹)^2 := by
  rw [← metric,ContinuousMap.dist_le (by positivity)]
  intro u
  change dist (Y.dual.h u) (W.dual.h u) ≤ _
  rw [Real.dist_eq,abs_le]
  have h := dual_bound hm hw hy u
  rw [dist_comm] at h
  exact ⟨by linarith,dual_bound hm hy hw u⟩

theorem dual_tendsto {ι : Type*} {l : Filter ι} {P : ι → Polar.Body n}
    (ht : Tendsto (fun i => (P i).K) l (𝓝 Y.K)) :
    Tendsto (fun i => (P i).dual.K) l (𝓝 Y.dual.K) := by
  have hc : Continuous Y.h := Convex.continuous_innerSupportFun_sphere _
  obtain ⟨m,hm,hl⟩ := isCompact_univ.exists_forall_le' hc.continuousOn (fun u _ => Y.h_pos u)
  have h := tendsto_iff_dist_tendsto_zero.mp ht
  rw [tendsto_iff_dist_tendsto_zero]
  have hg := h.mul_const ((m/2)⁻¹ ^ 2)
  rw [zero_mul] at hg
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hg
  filter_upwards [h.eventually (gt_mem_nhds (half_pos hm))] with i hi
  refine dual_dist (half_pos hm) (fun u => ?_)
    (fun u => (half_le_self hm.le).trans (hl u (mem_univ _)))
  have he := WeakMeasure.support_bound Y.K (P i).K u
  rw [dist_comm] at he
  change Y.h u - (P i).h u ≤ _ at he
  linarith [hl u (mem_univ _)]

theorem radial_eq (Y : Polar.Body n) (u : Sphere n) :
    Y.Y u.val = Convex.radialBoundaryMap (Y.K : Set (Ambient n)) u := by
  change (Y.dual.h u)⁻¹ • u.val = Y.r u • u.val
  rw [Y.r_eq]

theorem radial_range (Y : Polar.Body n) :
    range (fun u : Sphere n => Y.Y u.val) = frontier (Y.K : Set (Ambient n)) := by
  simp only [radial_eq]
  exact Convex.range_radialBoundaryMap Y.K.isCompact Y.K.convex Y.inside

end UnifiedFlow.WeakRescale

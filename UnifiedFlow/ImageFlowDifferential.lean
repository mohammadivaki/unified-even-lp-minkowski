module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.ContinuousMap.Compact

@[expose] public section
noncomputable section

open Set Filter Topology

namespace UnifiedFlow.Image

/-- Continuity of the time derivative in the uniform norm allows one
to differentiate the family of continuous functions in that norm. -/
theorem derivative_uniform {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {f v : ℝ → C(X,ℝ)} {t : ℝ} (ht : 0 < t) (hc : ContinuousOn v (Ici 0))
    (hd : ∀ s, 0 < s → ∀ u, HasDerivAt (fun r => f r u) (v s u) s) :
    HasDerivAt f (v t) t := by
  rw [hasDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  have hv := (hc.continuousAt (Ici_mem_nhds ht)).preimage_mem_nhds
    (Metric.ball_mem_nhds (v t) hε)
  obtain ⟨δ,hδ,hh⟩ := Metric.mem_nhds_iff.mp (inter_mem (Ioi_mem_nhds ht) hv)
  filter_upwards [Metric.ball_mem_nhds t hδ] with s hs
  apply (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg _))).mpr
  intro u
  let G := fun r => f r u - (r-t) * v t u
  have hG (r) (hr : r ∈ Metric.ball t δ) : HasDerivWithinAt G (v r u - v t u) (Metric.ball t δ) r := by
    have H := (hd r (hh hr).1 u).sub (((hasDerivAt_id' r).sub_const t).mul_const (v t u))
    simpa only [one_mul] using! H.hasDerivWithinAt (s:=Metric.ball t δ)
  have he (r) (hr : r ∈ Metric.ball t δ) : ‖v r u - v t u‖ ≤ ε := by
    have hi : dist (v r) (v t) < ε := (hh hr).2
    rw [dist_eq_norm] at hi
    exact ((v r - v t).norm_coe_le_norm u).trans hi.le
  have H := (convex_ball t δ).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f':=fun r => v r u - v t u) hG he (Metric.mem_ball_self hδ) hs
  simp only [G,sub_self,zero_mul,sub_zero] at H
  change ‖f s u - f t u - (s-t) * v t u‖ ≤ _
  rw [sub_right_comm]
  exact H

end UnifiedFlow.Image

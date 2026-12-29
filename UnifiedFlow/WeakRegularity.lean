module

public import UnifiedFlow.WeakRegularityDensity
public import UnifiedFlow.WeakRegularitySmooth

/-! # The regularity step of §4.1

The weak equation prescribes the Aleksandrov measure of the gnomonic
support function in every chart. The weight on each chart is smooth.
The resulting elliptic regularity argument works for every real p.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow

namespace UnifiedFlow.WeakRegularity

variable {n : ℕ} {p c : ℝ} {φ : Ambient n → ℝ} {L : ConvexBody (Ambient n)}

theorem regular (hn : 0 < n) (hL : (0 : Ambient n) ∈ interior (L : Set (Ambient n)))
    (hc : 0 < c) (hφ : Newton.Smooth φ) (hp : ∀ u : Sphere n, 0 < φ u.val)
    (harea : ConvexBody.areaMeasure n L = (dω n).withDensity
      (fun u => ENNReal.ofReal (c * L.innerSupportFun u.val ^ (p-1) / φ u.val))) :
    L.IsSmoothStrictlyConvex ∧
      ∀ u : Sphere n, L.gaussCurvature u =
        (c / φ u.val)⁻¹ * (L.innerSupportFun u.val) ^ (1-p) := by
  have hn₂ : 2 ≤ n+1 := by omega
  obtain ⟨hd,hs⟩ := curvature_data hn hL hc hφ hp harea
  exact weighted_regular hn₂ (L:=L) (p:=p) (w:=fun x => c / φ x)
    hL (fun u => div_pos hc (hp u)) (smooth_factor c hφ hp) hd hs

end UnifiedFlow.WeakRegularity

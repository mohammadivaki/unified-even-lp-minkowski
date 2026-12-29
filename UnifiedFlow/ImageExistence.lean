module

public import UnifiedFlow.ImageExistenceCenter
public import UnifiedFlow.ImageExistenceMinkowski

/-! # The prescribed surface area measure with a prescribed centroid -/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow

namespace UnifiedFlow.Image

variable {n : ℕ} {K L : ConvexBody (Ambient n)}

open CurvatureImageIterations (PosContSphere areaMeasure_eq_withDensity_of_hasCurvatureFn)

set_option maxHeartbeats 650000 in
theorem exists_body (hn : 0 < n) {f : Sphere n → ℝ} (hf : Continuous f)
    (hp : ∀ u, 0 < f u) (hm : ∫ u : Sphere n, f u • u.val ∂dω n = 0)
    (v : Ambient n) :
    ∃ L : ConvexBody (Ambient n), (interior (L : Set (Ambient n))).Nonempty ∧
      ConvexBody.areaMeasure n L = (dω n).withDensity (fun u => ENNReal.ofReal (f u)) ∧
      center L = v := by
  let g : PosContSphere (n+1) := ⟨f,hf,hp⟩
  have hn₂ : 2 ≤ n+1 := by omega
  obtain ⟨M,h₀,hg⟩ := minkowski_existence hn₂ g hm
  have hM : (interior (M : Set (Ambient n))).Nonempty := ⟨0,h₀⟩
  refine ⟨(v - center M) +ᵥ M, interior_translate hM _, ?_, ?_⟩
  · rw [ConvexBody.areaMeasure_vadd]
    simpa only [Nat.add_sub_cancel,CurvatureImageIterations.sphereMeasure, g,
      PosContSphere.coe_mk] using areaMeasure_eq_withDensity_of_hasCurvatureFn hn₂ hg
  · rw [center_translate hM]
    abel

end UnifiedFlow.Image

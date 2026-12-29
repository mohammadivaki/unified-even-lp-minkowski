module

public import UnifiedFlow.WeakMeasureLimit
public import CurvatureImageIterations.ConvexGeometry.MixedVolumeBridge
public import ChristoffelMinkowski.NewtonGeometry

/-! # The prescribed curvature function of the Aleksandrov limit -/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow

namespace UnifiedFlow.WeakRegularity
open CurvatureImageIterations (PosContSphere)

variable {n : ℕ} {p c : ℝ} {φ : Ambient n → ℝ} {L : ConvexBody (Ambient n)}

def prescribed (p : ℝ) (hL : (0 : Ambient n) ∈ interior (L : Set (Ambient n)))
    (hc : 0 < c) (hφ : Newton.Smooth φ) (hp : ∀ u : Sphere n, 0 < φ u.val) :
    PosContSphere (n+1) :=
  ⟨WeakMeasure.rhs p c (fun u => φ u.val) L,WeakMeasure.rhs_cont hL hφ.cont hp,
    WeakMeasure.rhs_pos hL hp hc⟩

theorem prescribed_eq (hL : (0 : Ambient n) ∈ interior (L : Set (Ambient n)))
    (hc : 0 < c) (hφ : Newton.Smooth φ) (hp : ∀ u : Sphere n, 0 < φ u.val) (v : Sphere n) :
    prescribed p hL hc hφ hp v = c / φ v.val * L.innerSupportFun v.val ^ (p-1) := by
  simp only [prescribed,PosContSphere.coe_mk,WeakMeasure.rhs]
  ring

theorem smooth_factor (c : ℝ) (hφ : Newton.Smooth φ)
    (hp : ∀ u : Sphere n, 0 < φ u.val) : Newton.Smooth (fun x => c / φ x) :=
  fun u => contDiffAt_const.div (hφ u) (hp u).ne'

theorem curvature_data (hn : 0 < n) (hL : (0 : Ambient n) ∈ interior (L : Set (Ambient n)))
    (hc : 0 < c) (hφ : Newton.Smooth φ) (hp : ∀ u : Sphere n, 0 < φ u.val)
    (harea : ConvexBody.areaMeasure n L = (dω n).withDensity
      (fun u => ENNReal.ofReal (c * L.innerSupportFun u.val ^ (p-1) / φ u.val))) :
    (CurvatureImageIterations.mixedVolumeContext (by omega : 2 ≤ n + 1)).HasCurvatureFn
      L (prescribed p hL hc hφ hp) ∧
      ∀ u : Sphere n, prescribed p hL hc hφ hp u = c / φ u.val *
        (CurvatureImageIterations.supportOnSphere L u) ^ (p-1) := by
  refine ⟨CurvatureImageIterations.hasCurvatureFn_of_areaMeasure_eq _ harea,fun u => ?_⟩
  rw [CurvatureImageIterations.supportOnSphere_eq_innerSupportFun]
  exact prescribed_eq hL hc hφ hp u

end UnifiedFlow.WeakRegularity

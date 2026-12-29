/-
Adapted from M. N. Ivaki's Lean formalization of Iterations of curvature images,
PDE/GnomonicMongeAmpere.
https://github.com/mohammadivaki/curvature-image-iterations/blob/227beb432bfb0c299e064e6afa2874f45d234097/CurvatureImageIterations/PDE/GnomonicMongeAmpere.lean
-/
module

public import CurvatureImageIterations.PDE.GnomonicMongeAmpere

/-! # The weighted Aleksandrov equation in the gnomonic chart -/

@[expose] public section
noncomputable section

open scoped RealInnerProductSpace Pointwise Topology ENNReal NNReal ContDiff Gradient Classical
open Set Metric Filter MeasureTheory InnerProductSpace CurvatureImageIterations

namespace UnifiedFlow.WeakRegularity

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000

variable {m : ℕ}

def factor (w : E (m + 1) → ℝ) (Q : E (m + 1) ≃ₗᵢ[ℝ] E (m + 1)) (y : E m) :=
  w (Q (gnomonicSphere y).1)

theorem factor_pos {w : E (m + 1) → ℝ} (hw : ∀ v : Sphere (m + 1), 0 < w v.1)
    (Q : E (m + 1) ≃ₗᵢ[ℝ] E (m + 1)) (y : E m) : 0 < factor w Q y :=
  hw (sphereHomeomorphOfLinearIsometryEquiv Q (gnomonicSphere y))

theorem factor_smooth {w : E (m + 1) → ℝ}
    (hw : ∀ v : Sphere (m + 1), ContDiffAt ℝ ∞ w v.1)
    (Q : E (m + 1) ≃ₗᵢ[ℝ] E (m + 1)) : ContDiff ℝ ∞ (factor w Q) := by
  have hg : ContDiff ℝ ∞ (fun y : E m => (gnomonicSphere y).1) := by
    have hl := contDiff_gnomonicLift m
    exact ((hl.norm ℝ (fun y => gnomonicLift_ne_zero y)).inv
      (fun y => (norm_gnomonicLift_pos y).ne')).smul hl
  refine contDiff_iff_contDiffAt.mpr fun y => ?_
  have h : ContDiffAt ℝ ∞ w (Q (gnomonicSphere y).1) :=
    hw (sphereHomeomorphOfLinearIsometryEquiv Q (gnomonicSphere y))
  exact h.comp (f:=fun z => Q (gnomonicSphere z).1) y (Q.contDiff.comp hg).contDiffAt

theorem factor_zero {w : E (m + 1) → ℝ}
    (Q : E (m + 1) ≃ₗᵢ[ℝ] E (m + 1)) :
    factor w Q 0 = w (Q (northPoleVec m)) := by
  simp [factor,gnomonicSphere,gnomonicLift,northPoleVec]

theorem mongeAmpere_weighted (hm : 1 ≤ m)
    {L : ConvexBody (E (m + 1))} (hL : HasOriginInInterior L)
    {f_L : PosContSphere (m + 1)} {p : ℝ} {w : E (m + 1) → ℝ}
    (hfL : (mixedVolumeContext (by omega : 2 ≤ m + 1)).HasCurvatureFn L f_L)
    (hsol : ∀ u : Sphere (m + 1), f_L u = w u.1 * (supportOnSphere L u) ^ (p - 1))
    (Q : E (m + 1) ≃ₗᵢ[ℝ] E (m + 1)) :
    TauCeti.mongeAmpereMeasure (volume : Measure (E m))
        (fun y : E m => (gnomonicSupportFn L Q y : EReal)) =
      (volume : Measure (E m)).withDensity (fun y =>
        ENNReal.ofReal (factor w Q y * (1 + ‖y‖ ^ 2) ^ (-((m + 1 + p : ℝ) / 2)) *
          (gnomonicSupportFn L Q y) ^ (p - 1))) := by
  rw [mongeAmpereMeasure_gnomonicSupportFn_eq hm hL hfL Q]
  refine withDensity_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  congr 1
  set v : Sphere (m + 1) := sphereHomeomorphOfLinearIsometryEquiv Q (gnomonicSphere y)
  have hv_pos : 0 < supportOnSphere L v := supportOnSphere_pos_of_hasOriginInInterior hL v
  rw [hsol v,gnomonicSupportFn_eq_mul_supportOnSphere L Q y,
    Real.mul_rpow (Real.sqrt_nonneg _) hv_pos.le,Real.sqrt_eq_rpow,
    ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 1 + ‖y‖ ^ 2)]
  have hexp : (1 + ‖y‖ ^ 2) ^ (-((m + 2 : ℝ) / 2)) =
      (1 + ‖y‖ ^ 2) ^ (-((m + 1 + p : ℝ) / 2)) * (1 + ‖y‖ ^ 2) ^ ((1 / 2 : ℝ) * (p - 1)) := by
    rw [← Real.rpow_add (by positivity : (0 : ℝ) < 1 + ‖y‖ ^ 2)]
    congr 1
    ring
  rw [hexp,show factor w Q y = w v.1 by rfl]
  ring

end UnifiedFlow.WeakRegularity

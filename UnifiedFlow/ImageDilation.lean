module

public import UnifiedFlow.ImageBody
public import UnifiedFlow.WeakCluster
public import UnifiedFlow.WeakRescaleBody
public import PaperLib.Geometry.Convex.MixedVolume.SmoothVolume

/-! # The constant in the equation of measures in §8.1 -/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow
open RadiiFlow.Parabolic

namespace UnifiedFlow.Image
open RadiiFlow.Entropy

variable {n : ℕ} {p a b c t : ℝ} {hn : 0 < n} {g : Profile n}
    {K J : ConvexBody (Ambient n)} {C L : ℝ → ConvexBody (Ambient n)}
    {z : ℝ → Spherical.Space n}
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 200000

/-- Dilation of a body to the volume of the unit ball. -/
def rescaled (K : ConvexBody (Ambient n)) : ConvexBody (Ambient n) :=
  dilation (supportFn K) • K

theorem shrink_volume (h : 0 < V (supportFn K)) :
    vol (rescaled K) = ball n := by
  let d := dilation (supportFn K)
  have hd : 0 < d := dilation_pos h
  change (volume (d • (K : Set (Ambient n)))).toReal = _
  have hf : Module.finrank ℝ (Ambient n) = n+1 := by simp [Ambient]
  rw [Measure.addHaar_smul, hf, abs_of_pos (pow_pos hd _), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_pos hd _).le]
  have hv : V (supportFn K) = vol K := WeakRescale.volume_eq K
  exact (congrArg (d ^ (n+1) * ·) hv.symm).trans (dilation_pow h)

/-- The coefficient of the area measure after dilation is the area
of the unit sphere divided by the limiting weighted moment in (8.2). -/
theorem rescaled_fixed (I : IsImage p g K K) (hg : Continuous g) (hg₀ : ∀ u, 0 < g u) :
    vol (rescaled K) = ball n ∧
    WeakCluster.Stationary p g
      (((n:ℝ)+1) * ball n / (dilation (supportFn K)^p * mass (dω n) g)) (rescaled K) := by
  let _ : Nonempty (Sphere n) := directions_nonempty n
  let d := dilation (supportFn K)
  have h : 0 < V (supportFn K) := WeakRescale.volume_pos I.inside
  have hd : 0 < d := dilation_pos h
  have hu (u : Sphere n) : 0 < K.innerSupportFun u.val :=
    (K.innerSupportFun_pos_iff I.inside).mpr (norm_ne_zero_iff.mp (by simp))
  refine ⟨shrink_volume h,?_,?_⟩
  · rw [← Convex.wulffShape_innerSupportFun_eq (rescaled K)]
    refine Convex.zero_mem_interior_wulffShape (Convex.continuous_innerSupportFun_sphere _) ?_
    intro u
    rw [rescaled, ConvexBody.innerSupportFun_smul hd.le]
    exact mul_pos hd (hu u)
  have hs : ConvexBody.areaMeasure n (rescaled K) =
      ENNReal.ofReal (d ^ n) • ConvexBody.areaMeasure n K :=
    areaMeasure_top_smul (n:=n+1) (by omega) hd.le K
  rw [hs, I.area, ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  funext u
  change ENNReal.ofReal (d^n) * ENNReal.ofReal
    (((n:ℝ)+1) * vol K / mass (dω n) g * K.innerSupportFun u.val ^ (p-1) / g u) =
    ENNReal.ofReal (((n:ℝ)+1) * ball n / (d ^ p * mass (dω n) g) *
      (d • K).innerSupportFun u.val ^ (p-1) / g u)
  have he : d^(n+1) * vol K = ball n := by
    have hv : V (supportFn K) = vol K := WeakRescale.volume_eq K
    rw [← hv]
    exact dilation_pow h
  rw [← ENNReal.ofReal_mul (pow_pos hd _).le, ConvexBody.innerSupportFun_smul hd.le,
    Real.mul_rpow hd.le (hu u).le, Real.rpow_sub hd, Real.rpow_one, ← he, pow_succ]
  congr 1
  have hm := mass_pos (dω n) hg hg₀
  have hf := hg₀ u
  have hp := Real.rpow_pos_of_pos hd p
  field_simp

end UnifiedFlow.Image

module

public import UnifiedFlow.WeakMeasureLimit
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-! # The surface area measure and the curvature function of the limit -/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory ConvexBody
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow

namespace UnifiedFlow.WeakMeasure

variable {n : ℕ} {p c a b : ℝ} {φ : Profile n}
    {B : ℕ → ConvexBody (Ambient n)} {K : ConvexBody (Ambient n)}

theorem measure_eq_of_tests {ρ : Profile n} (hρ : Continuous ρ) (hr : ∀ u, 0 < ρ u)
    (ht : ∀ f : C(Sphere n,ℝ), (∫ u, f u ∂areaMeasure n K) = ∫ u, f u * ρ u ∂dω n) :
    areaMeasure n K = (dω n).withDensity (fun u => ENNReal.ofReal (ρ u)) := by
  have hi : Integrable ρ (dω n) := hρ.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have : IsFiniteMeasure ((dω n).withDensity (fun u => ENNReal.ofReal (ρ u))) := by
    apply isFiniteMeasure_withDensity
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (fun u => (hr u).le))]
    exact ENNReal.ofReal_ne_top
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  have he := ht ⟨f,f.continuous⟩
  rw [integral_withDensity_eq_integral_toReal_smul hρ.measurable.ennreal_ofReal
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  refine he.trans (integral_congr_ae (ae_of_all _ fun u => ?_))
  change f u * ρ u = (ENNReal.ofReal (ρ u)).toReal • f u
  rw [ENNReal.toReal_ofReal (hr u).le,smul_eq_mul,mul_comm]

theorem identify (hB : Tendsto B atTop (𝓝 K))
    (hK : (0 : Ambient n) ∈ interior (K : Set (Ambient n))) (hφ : Continuous φ)
    (hp : ∀ u, 0 < φ u) (hc : 0 < c)
    (hres : ∀ f : C(Sphere n,ℝ), Tendsto (fun i =>
      (∫ u, f u ∂areaMeasure n (B i)) -
      ∫ u, f u * (c * (B i).innerSupportFun u.val ^ (p-1) / φ u) ∂dω n) atTop (𝓝 0)) :
    areaMeasure n K = (dω n).withDensity
      (fun u : Sphere n => ENNReal.ofReal (c * K.innerSupportFun u.val ^ (p-1) / φ u)) :=
  measure_eq_of_tests (rhs_cont (p:=p) hK hφ hp) (rhs_pos hK hp hc)
    (integral_limit hB hK hφ hp hres)

/-- The weak solution in Section 4.1, before any regularity theorem
is applied to the limit. -/
theorem weak_equation (hB : Tendsto B atTop (𝓝 K))
    (hK : (0 : Ambient n) ∈ interior (K : Set (Ambient n))) (hφ : Continuous φ)
    (hp : ∀ u, 0 < φ u) (hc : 0 < c)
    (hres : ∀ f : C(Sphere n,ℝ), Tendsto (fun i =>
      (∫ u, f u ∂areaMeasure n (B i)) -
      ∫ u, f u * (c * (B i).innerSupportFun u.val ^ (p-1) / φ u) ∂dω n) atTop (𝓝 0)) :
    ∃ ρ : C(Sphere n,ℝ), (∀ u, 0 < ρ u) ∧
      areaMeasure n K = (dω n).withDensity (fun u => ENNReal.ofReal (ρ u)) ∧
      ∀ u : Sphere n, φ u * K.innerSupportFun u.val ^ (1-p) * ρ u = c :=
  ⟨⟨rhs p c φ K,rhs_cont hK hφ hp⟩,rhs_pos hK hp hc,identify hB hK hφ hp hc hres,
    rhs_equation hK hp⟩

end UnifiedFlow.WeakMeasure

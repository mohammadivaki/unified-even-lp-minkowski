module

public import UnifiedFlow.PolarSecond

/-! # The determinant and time derivative formulas on p. 273 -/

@[expose] public section
noncomputable section

open Set Metric Real ConvexBody Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open RadiiFlow

namespace UnifiedFlow.Polar

variable {n : ℕ} {D : Set ℝ} {t p : ℝ} {φ : Profile n}

namespace Body

variable (A : Body n)
theorem length_sq (u : Directions n) :
    A.length u ^ 2 = (A.r u)^2 + ‖A.radialGrad u‖^2 :=
  Real.sq_sqrt (by positivity)

private theorem determinant_ratio {r l w : ℝ} (hn : 0 < n) (hr : 0 < r) (hl : 0 < l) :
    (r^2/l)^(n+2) * (r⁻¹)^(n+2) * ((l/r^3)^n * w) =
    w / (r^(2*n-2) * l^2) := by
  rw [← mul_pow,show r^2/l * r⁻¹ = r/l by field_simp,div_pow,div_pow,pow_add,pow_add,
    show (r^3)^n = r^(2*n-2) * r^2 * r^n by
      rw [← pow_mul,← pow_add,← pow_add]
      congr 1
      omega]
  field_simp

theorem curvature_ratio {u : Directions n} (e : OrthonormalBasis (Fin n) ℝ (Tangent u)) :
    A.K.gaussCurvature (A.dual.dir u) = (A.secondMatrix e).det / (A.metricMatrix e).det := by
  have hh : A.K.gaussCurvature (A.dual.dir u) =
      A.h (A.dual.dir u)^(n+2) * A.dual.h u^(n+2) * A.dual.S u := by

    have h : (A.S (A.dual.dir u))⁻¹ =
        A.h (A.dual.dir u)^(n+2) * A.dual.h u^(n+2) * A.dual.S u := by
      symm
      apply eq_inv_of_mul_eq_one_left
      linear_combination A.polar_curvature u
    rwa [S,inv_inv] at h
  rw [hh,A.radial_height,A.h_dual,A.second_det e,A.metric_det,← A.length_sq]
  exact determinant_ratio A.dim (A.r_pos u) (A.length_pos u)

end Body

theorem Family.radial_velocity (P : Family n D) (hf : ExpandsOn n p φ D P.h P.S)
    (ht : t ∈ D) (hu : UniqueDiffWithinAt ℝ D t) (u : Directions n) :
    HasDerivWithinAt (fun s => P.radius s u)
      (speed p (φ (P.normal t u)) (P.h t (P.normal t u)) (P.S t (P.normal t u)) *
        (P.B t).length u / P.radius t u) D t := by
  refine (P.radial_derivative ht hu u ((hf t ht).2 _).2).congr_deriv ?_
  have h : P.h t (P.normal t u) = P.radius t u ^ 2 / (P.B t).length u :=
    (P.B t).radial_height u
  have hp : 0 < P.radius t u := (P.B t).r_pos u
  rw [h]
  field_simp [(P.B t).length_pos u]

end UnifiedFlow.Polar

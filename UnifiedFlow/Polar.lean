module

public import UnifiedFlow.PolarVelocity

/-! # Appendix, Lemma 11. Evolution equation of the polar support

We use the radial evolution and the determinant identity for the polar body.
Here S is the reciprocal of the Gauss curvature. -/

@[expose] public section
noncomputable section

open Set Metric Real ConvexBody Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open RadiiFlow

namespace UnifiedFlow.Polar

variable {n : ℕ} {D : Set ℝ} {t p : ℝ} {φ : Profile n}

/-- The coefficient ψ* on p. 265 when evaluated on the polar body. -/
def Body.psi (A : Body n) (p : ℝ) (φ : Profile n) (u : Directions n) :=
  φ (A.dir u) * ((A.h u)^2 + ‖A.grad u‖^2)^(((n:ℝ)+1+p)/2) / ((A.h u)^(n+1))

theorem Body.dir_formula (A : Body n) (u : Directions n) :
    (A.dir u).val = (Real.sqrt ((A.h u)^2 + ‖A.grad u‖^2))⁻¹ • (A.h u • u.val + A.grad u) := by
  rw [A.dir_eq,← A.X_sq,← A.X_eq,Real.sqrt_sq (norm_nonneg _)]

theorem Body.psi_eq (A : Body n) (u : Directions n) :
    A.psi p φ u = φ (A.dir u) * ‖A.X u‖^((n:ℝ)+1+p) / ((A.h u)^(n+1)) := by
  rw [psi,← A.X_sq,← Real.rpow_natCast_mul (norm_nonneg _)]
  norm_num
  ring_nf

theorem scalar {h b s d l : ℝ} (f : ℝ) (hh : 0 < h) (hb : 0 < b) (hd : 0 < d)
    (hl : h = l⁻¹) (hcurv : h^(n+2) * b^(n+2) * (s*d) = 1) :
    -speed p f h s * b / h = -(f * l^((n:ℝ)+1+p) / b^(n+1)) / d := by
  have he : l = h⁻¹ := by rw [hl,inv_inv]
  have hs : s = (h^(n+2) * b^(n+2) * d)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    linear_combination hcurv
  rw [RadiiFlow.speed,he,hs,Real.inv_rpow hh.le,← Real.rpow_neg hh.le,
      show -((n:ℝ)+1+p) = (2-p) - ((n+2:ℕ):ℝ) - 1 by push_cast; ring,
      Real.rpow_sub hh _ (1:ℝ),Real.rpow_sub hh (2-p) _,Real.rpow_one,Real.rpow_natCast,
      show b^(n+2) = b^(n+1)*b from pow_succ _ _]
  field_simp

theorem Family.lemma_11 (P : Family n D) (hf : ExpandsOn n p φ D P.h P.S)
    (ht : t ∈ D) (hu : UniqueDiffWithinAt ℝ D t) (u : Directions n) :
    HasDerivWithinAt (fun s => P.star s u)
      (-((P.B t).dual.psi p φ u) / P.density t u) D t := by
  let A := P.B t
  refine (P.star_derivative ht hu u ((hf t ht).2 _).2).congr_deriv ?_
  rw [Body.psi_eq]
  exact scalar (φ (A.dual.dir u)) (A.h_pos _) (A.dual.h_pos _) (A.dual.S_pos _)
    (A.h_dir' u) (A.polar_curvature u)

variable {H S : ℝ → Profile n}

theorem of_expander (hn : 0 < n) (hD : Motion.Window D)
    (hf : ExpandsOn n p φ D H S) (hs : ∀ t ∈ D, 0 < t → Local.SmoothOn t H) :
    ∃ P : Family n D, (∀ t ∈ D, P.h t = H t ∧ P.S t = S t) ∧ ExpandsOn n p φ D P.h P.S := by
  obtain ⟨s,hg,h₁⟩ := Motion.of_expander hD hf hs
  obtain ⟨P,h₂⟩ := Family.of_geometry hn hD.start hg
  have he (t : ℝ) (ht : t ∈ D) : P.h t = H t := funext fun u =>
    (h₂ t ht u).trans (h₁ t ht u)
  have he' (t : ℝ) (ht : t ∈ D) : P.S t = S t :=
    (P.B t).density.unique (show HasDensity n (P.h t) (S t) from
      by rw [he _ ht]; exact (hf t ht).1)
  refine ⟨P,fun t ht => ⟨he _ ht,he' _ ht⟩,fun t ht => ⟨(P.B t).density,fun u =>
    ⟨(P.B t).h_pos u,?_⟩⟩⟩
  rw [he t ht,he' t ht]
  exact ((hf _ ht).2 u).2.congr_of_mem (fun s hs => congrFun (he s hs) u) ht

/-- Lemma 11 for the solution of (1-2) on its interval of existence.
The polar is taken with respect to the origin at each time. -/
theorem lemma_11 (hn : 0 < n) (hD : Motion.Window D)
    (hf : ExpandsOn n p φ D H S) (hs : ∀ t ∈ D, 0 < t → Local.SmoothOn t H) :
    ∃ P : Family n D, (∀ t ∈ D, P.h t = H t ∧ P.S t = S t) ∧
      ∀ t ∈ D, ∀ u : Directions n, HasDerivWithinAt (fun s => P.star s u)
        (-((P.B t).dual.psi p φ u) / P.density t u) D t := by
  obtain ⟨P,hP,hf'⟩ := of_expander hn hD hf hs
  exact ⟨P,hP,fun _ ht => P.lemma_11 hf' ht (hD.unique ht)⟩

end UnifiedFlow.Polar

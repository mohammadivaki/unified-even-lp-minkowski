module

public import UnifiedFlow.GRWDiagonal

/-! # The lower bound (A-3) for Aᵢ -/

@[expose] public section
noncomputable section

open Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open RadiiFlow RadiiFlow.Estimates RadiiFlow.Estimates.Least RadiiFlow.Gauss
open RadiiFlow.EvolutionTensor Spherical.Newton Homotopy Parabolic

namespace UnifiedFlow.GRW


open Pinching
open Finset hiding diag

variable {n : ℕ} (r v : Fin n → ℝ) (s : Finset (Fin n)) (k : ℕ)


def diagonalContribution (η : ℝ) :=
  (1+η) * (∑ a, (σ₁ r k a * v a)^2) +
  η * offDiag (fun a b => σ₁ r k a * σ₁ r k b * v a * v b) +
  offDiag (fun a b => (σ₁ r k a * σ₁ r k b - pk k r * σ₂ r k a b) * v a * v b)

theorem cross_difference :
    offDiag (fun a b => (σ₁ r k a * σ₁ r k b - pk k r * σ₂ r k a b) * v a * v b) =
      offDiag (fun a b => σ₁ r k a * σ₁ r k b * v a * v b) -
      pk k r * offDiag (fun a b => σ₂ r k a b * v a * v b) := by
  simp only [offDiag,sub_mul,Finset.sum_sub_distrib,Finset.mul_sum,mul_assoc]

theorem diagonal_eq (hk : k ≤ n) (hr : ∀ i, 0 < r i) (η : ℝ) :
    (1+η)*densityFirst k r (diag v)^2 - densitySecond k r (diag v) =
      diagonalContribution r v k η / (pk k r)^2 := by
  have hp := pk_pos hk hr
  rw [first_diagonal,second_offDiag r v k hk hr,diagonalContribution,
    cross_difference,div_pow,first_square]
  field_simp
  ring

/-- Equation (A-3) after removing the common factor σₙ / ‖W‖². -/
theorem A3 (i : Fin n) (hk₀ : 0 < k) (hk : k < n)
    (hr : ∀ i, 0 < r i) {ε : ℝ} (he : ε < 1) :
    r i * diagonalContribution r v k ((1-ε)/(((n:ℝ)-1)*(2-ε))) / pk k r ^ 2 ≤
      A r v i ε := by
  rw [A, mul_div_assoc,← diagonal_eq r v k hk.le hr]
  exact mul_le_mul_of_nonneg_left (A1_normalized v hk₀ hk hr he) (hr i).le

end UnifiedFlow.GRW

module

public import UnifiedFlow.GRWA1

/-! # The coefficients σₗᵃᵃ and σₗᵃᵃ,ᵇᵇ in (A-3) -/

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


variable (a b : Fin n)

def basisVector (a : Fin n) (b : Fin n) : ℝ := if b = a then 1 else 0
def σ₁ := d (matrixPk k) (diag r) (diag (basisVector a))
def σ₂ := dd (matrixPk k) (diag r) (diag (basisVector a)) (diag (basisVector b))

theorem diagonal_sum : diag v = ∑ a, v a • diag (basisVector a) := by
  ext i j
  by_cases h : i = j <;> simp [Finset.sum_apply,diag,basisVector,h]

theorem first_diagonal :
    densityFirst k r (diag v) = (∑ a, σ₁ r k a * v a) / pk k r := by
  rw [densityFirst,← density_differential,diagonal_sum v,map_sum]
  simp [σ₁,d,mul_comm]

theorem second_diagonal :
    densitySecond k r (diag v) =
      (∑ a, ∑ b, σ₂ r k a b * v a * v b) / pk k r := by
  rw [densitySecond,density_hessian,diagonal_sum v]
  simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,σ₂,dd,mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => ?_
  ring

theorem single_sq : X r (basisVector a) s ^ 2 = T r (basisVector a) s := by
  by_cases ha : a ∈ s <;> simp [X,T,basisVector,ite_div,ite_pow,ha]

theorem second_repeated (hk : k ≤ n) (hr : ∀ i, 0 < r i) :
    σ₂ r k a a = 0 := by
  have he := (density_moments r (basisVector a) k hk hr).2
  rw [densitySecond,mul_div_cancel₀ _ (pk_pos hk hr).ne',density_hessian] at he
  simp only [single_sq,sub_self,mul_zero,Finset.sum_const_zero] at he
  exact he

def offDiag (F : Fin n → Fin n → ℝ) := ∑ a, ∑ b ∈ univ.erase a, F a b

theorem split_sum (F : Fin n → Fin n → ℝ) :
    ∑ a, ∑ b, F a b = (∑ a, F a a) + offDiag F := by
  rw [offDiag,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun a _ => (add_sum_erase univ (F a) (mem_univ a)).symm)

theorem first_square :
    (∑ a, σ₁ r k a * v a)^2 =
      (∑ a, (σ₁ r k a * v a)^2) +
      offDiag (fun a b => σ₁ r k a * σ₁ r k b * v a * v b) := by
  have he (a) : (σ₁ r k a * v a) * (∑ b, σ₁ r k b * v b) =
      ∑ b, σ₁ r k a * σ₁ r k b * v a * v b := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [_root_.sq,Finset.sum_mul]
  simp only [he]
  rw [split_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem second_offDiag (hk : k ≤ n) (hr : ∀ i, 0 < r i) :
    densitySecond k r (diag v) =
      offDiag (fun a b => σ₂ r k a b * v a * v b) / pk k r := by
  rw [second_diagonal,split_sum]
  simp [second_repeated r k _ hk hr]

end UnifiedFlow.GRW

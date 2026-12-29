module

public import RadiiFlow.GaussWeight

/-! # The five curvature derivative terms in (3-15)

We divide each of the five terms by the common positive factor
K / ‖W‖². Here κ is the vector of principal curvatures, and for fixed i
the entry vⱼ stands for wⱼⱼ;ᵢ.
-/

@[expose] public section
noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open RadiiFlow RadiiFlow.Estimates RadiiFlow.Gauss

namespace UnifiedFlow.GRW

variable {n : ℕ} (κ v : Fin n → ℝ) (i : Fin n) (ε : ℝ)


def W := ∑ j, (κ j)^2

def K := ∏ j, κ j

def Q := ∑ j, (κ j * v j)

def V := ∑ j, v j ^ 2

def other (i : Fin n) := Finset.univ.erase i

def tail := ∑ j ∈ other i, v j ^ 2

def weighted := ∑ j ∈ other i, v j ^ 2 / κ j

def S := ∑ j, v j / κ j

def U := ∑ j, (v j / κ j)^2

def A := κ i * ((1-ε) * S κ v ^ 2 + U κ v)

def B := 2 * tail v i / κ i

def C := 2 * weighted κ v i

def D := V v / κ i

def E := 2 * Q κ v ^ 2 / (κ i * W κ)

def balance := A κ v i ε + B κ v i + C κ v i + D κ v i - E κ v i

theorem V_split : V v = v i^2 + tail v i :=
  (Finset.add_sum_erase _ (fun j => v j^2) (Finset.mem_univ i)).symm

theorem W_split : W κ = κ i^2 + tail κ i := V_split κ i

theorem Q_split : Q κ v = κ i*v i + ∑ j ∈ other i, κ j*v j :=
  (Finset.add_sum_erase _ (fun j => κ j*v j) (Finset.mem_univ i)).symm

theorem tail_nonneg : 0 ≤ tail v i := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem W_le : κ i^2 ≤ W κ := by
  rw [W_split κ i]
  exact le_add_of_nonneg_right (tail_nonneg _ _)

variable {κ ε}

theorem W_pos (h : ∀ j, 0 < κ j) (i : Fin n) : 0 < W κ :=
  (sq_pos_of_pos (h i)).trans_le (W_le κ i)

theorem weighted_nonneg (h : ∀ j, 0 < κ j) : 0 ≤ weighted κ v i :=
  Finset.sum_nonneg fun j _ => div_nonneg (sq_nonneg _) (h j).le

theorem A_nonneg (h : ∀ j, 0 < κ j) (he : ε ≤ 1) : 0 ≤ A κ v i ε :=
  mul_nonneg (h i).le (add_nonneg (mul_nonneg (sub_nonneg.mpr he) (sq_nonneg _))
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-- The diagonal Hessian of the determinant gives the expression for Aᵢ.
The first term carries the factor 2 − ε from (3-12). -/
theorem A_eq (h : ∀ j, 0 < κ j) (ε : ℝ) :
    A κ v i ε = κ i * ((2-ε) * densityFirst n κ (Newton.diag v)^2 -
      densitySecond n κ (Newton.diag v)) := by
  have hs (a b) : Newton.diag v a b = Newton.diag v b a := by
    by_cases hab : a = b <;> simp [Newton.diag,hab,Ne.symm]
  have hd : densityFirst n κ (Newton.diag v) = S κ v := by
    have hc : Newton.diagonal (Newton.diag v) = v := by ext a; simp [Newton.diagonal,Newton.diag]
    rw [densityFirst,hc]
    exact top_first h v
  have ht (a) : (∑ b, (Newton.diag v a b)^2 / κ b) / κ a = (v a / κ a)^2 := by
    simp [Newton.diag,ite_pow,ite_div]
    ring
  rw [top_second h hs,hd]
  simp only [A,U,ht]
  ring

/-- For κ positive, the sum on the right in (A-3) contains the whole
diagonal contribution. In the determinant case this also gives (A-4)
without a negative error term. -/
theorem A_diagonal (h : ∀ j, 0 < κ j) (he : ε ≤ 1) :
    v i ^ 2 / κ i ≤ A κ v i ε := by
  have hi := h i
  have hs : (v i / κ i)^2 ≤ U κ v :=
    Finset.single_le_sum (f:=fun a => (v a / κ a)^2)
      (fun a _ => sq_nonneg _) (Finset.mem_univ i)
  have heq : v i ^ 2 / κ i = κ i * (v i / κ i)^2 := by field_simp
  rw [heq]
  exact mul_le_mul_of_nonneg_left (hs.trans (le_add_of_nonneg_left
    (mul_nonneg (sub_nonneg.mpr he) (sq_nonneg _)))) hi.le

end UnifiedFlow.GRW

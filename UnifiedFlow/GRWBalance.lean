module

public import UnifiedFlow.GRWTerms

/-! # Lemma 12 and the cancellation in (A-2) -/

@[expose] public section
noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open RadiiFlow RadiiFlow.Estimates RadiiFlow.Gauss

namespace UnifiedFlow.GRW

variable {n : ℕ} (κ v : Fin n → ℝ) (i : Fin n) (ε : ℝ)


variable {κ ε}

private theorem off_diagonal (h : ∀ j, 0 < κ j) :
    (2 * κ i ^ 2 - W κ) * tail v i ≤ W κ * κ i * weighted κ v i := by
  unfold tail weighted
  rw [Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  have hi := h i
  have hw := W_pos h i
  have hh : 2 * κ i ^ 2 - W κ ≤ W κ * κ i / κ j := by
    rcases le_total (κ j) (κ i) with hji|hij
    · have h₁ := (le_div_iff₀ (h j)).mpr (mul_le_mul_of_nonneg_left hji hw.le)
      exact (show 2 * κ i ^ 2 - W κ ≤ W κ by linarith [W_le κ i]).trans h₁
    · have h₁ : (κ j)^2 ≤ tail κ i := Finset.single_le_sum (f:=fun a => κ a ^ 2)
        (fun a _ => sq_nonneg _) hj
      have h₂ : (κ i)^2 ≤ (κ j)^2 := pow_le_pow_left₀ hi.le hij _
      apply le_trans _ (div_nonneg (mul_nonneg hw.le hi.le) (h j).le)
      linarith [W_split κ i]
  exact (mul_le_mul_of_nonneg_right hh (sq_nonneg (v j))).trans_eq (by ring)

private theorem cauchy :
    2 * Q κ v ^ 2 ≤ (W κ + κ i ^ 2) * v i ^ 2 +
      (2 * W κ + 2 * κ i ^ 2) * tail v i := by
  let T := ∑ j ∈ other i, κ j * v j
  have ht : T ^ 2 ≤ tail κ i * tail v i := Finset.sum_mul_sq_le_sq_mul_sq _ κ v
  have hm : 4 * κ i * v i * T ≤ tail κ i * v i ^ 2 + 4 * κ i ^ 2 * tail v i := by
    unfold T tail
    rw [Finset.mul_sum,Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    linarith only [sq_nonneg (κ j * v i - 2*κ i*v j)]
  rw [Q_split κ v i,W_split κ i]
  unfold T at hm ht
  linarith only [ht,hm]

/-- Equation (A-2) specialized to the determinant. -/
theorem A2 (h : ∀ j, 0 < κ j) :
    weighted κ v i - κ i * v i ^ 2 / W κ ≤ B κ v i + C κ v i + D κ v i - E κ v i := by
  have hi := h i
  have hw := W_pos h i
  rw [B,C,D,E,V_split v i]
  field_simp
  linarith only [cauchy (κ:=κ) v i,off_diagonal v i h]

private theorem weighted_cauchy :
    2 * Q κ v ^ 2 ≤ 2 * (κ i ^ 2 + tail κ i / 3) * (v i ^ 2 + 3 * tail v i) := by
  let T := ∑ j ∈ other i, κ j*v j
  have ht : T ^ 2 ≤ tail κ i * tail v i := Finset.sum_mul_sq_le_sq_mul_sq _ κ v
  have hm : 6 * κ i * v i * T ≤ tail κ i * v i ^ 2 + 9 * κ i ^ 2 * tail v i := by
    unfold T tail
    rw [Finset.mul_sum,Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    linarith only [sq_nonneg (κ j * v i - 3*κ i*v j)]
  rw [Q_split κ v i]
  unfold T at ht hm
  linarith only [ht,hm]

theorem lemma_12 (h : ∀ j, 0 < κ j) (he : ε ≤ 1) (j : Fin n) (hne : j ≠ i)
    (hj : Real.sqrt 3 * κ i ≤ κ j) : 0 ≤ balance κ v i ε := by
  have ht : (κ j)^2 ≤ tail κ i := Finset.single_le_sum (f:=fun a => κ a ^ 2)
    (fun a _ => sq_nonneg _) (show j ∈ other i by simp [other,hne])
  have hi := h i
  have hw := W_pos h i
  have h₁ := pow_le_pow_left₀ (by positivity) hj 2
  rw [mul_pow,Real.sq_sqrt (by norm_num)] at h₁
  have h₂ : 2 * (κ i ^ 2 + tail κ i / 3) ≤ W κ := by
    linarith only [h₁,ht,W_split κ i]
  have h₃ := (weighted_cauchy (κ:=κ) v i).trans (mul_le_mul_of_nonneg_right h₂
    (add_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (tail_nonneg v i))))
  have h₄ : E κ v i ≤ B κ v i + D κ v i := by
    rw [E,B,D,V_split v i]
    field_simp
    linarith only [h₃]
  rw [balance,C]
  linarith only [h₄,weighted_nonneg v i h,A_nonneg v i h he]

/-- For the Gauss curvature, (A-2) combines directly with the diagonal
term in Aᵢ. This yields the estimate of Lemma 13 for any positive gap. -/
theorem balanced (h : ∀ j, 0 < κ j) (he : ε ≤ 1) :
    0 ≤ balance κ v i ε := by
  have hi := h i
  have hw := W_pos h i
  have hc : κ i * v i ^ 2 / W κ ≤ v i ^ 2 / κ i := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_right (W_le κ i) (sq_nonneg (v i))]
  rw [balance]
  linarith only [hc,A2 v i h,weighted_nonneg v i h,A_diagonal v i h he]

end UnifiedFlow.GRW

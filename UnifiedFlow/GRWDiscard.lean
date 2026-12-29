module

public import UnifiedFlow.GRW

/-! # The two off-diagonal sums in (3-15) -/

@[expose] public section
noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open RadiiFlow RadiiFlow.Estimates RadiiFlow.Gauss

namespace UnifiedFlow.GRW

variable {n : ℕ} (κ v : Fin n → ℝ) (i : Fin n) (ε : ℝ)


variable {κ ε}

abbrev Three (n : ℕ) := Fin n → Fin n → Fin n → ℝ

structure Codazzi (H : Three n) : Prop where
  swap : ∀ i j k, H i j k = H j i k
  symm : ∀ i j k, H i j k = H i k j

def row (H : Three n) (i a : Fin n) := H i a a

def cost (κ : Fin n → ℝ) (H : Three n) (i a b : Fin n) :=
  (κ i / (κ a * κ b) + 1 / κ i) * (H i a b)^2

variable {H : Three n} (h : ∀ j, 0 < κ j) (hs : Codazzi H)

include h hs in
private theorem discard_row :
    (∑ a, cost κ H i a a) + 2 * ∑ a ∈ other i, cost κ H i i a ≤
    ∑ a, ∑ b, cost κ H i a b := by
  let c := cost κ H i
  have hc : ∀ a b, 0 ≤ c a b := by
    intro a b
    have := h i
    have := h a
    have := h b
    unfold c cost
    positivity
  have ha (a) (ha : a ∈ other i) : c a a + c i a ≤ ∑ b, c a b := by
    have he : c i a = c a i := by
      unfold c cost
      rw [hs.symm i i a,mul_comm (κ i)]
    rw [he,← Finset.add_sum_erase _ (c a) (Finset.mem_univ a)]
    exact add_le_add le_rfl (Finset.single_le_sum (f:=c a) (fun b _ => hc a b)
      (by simp [Ne.symm (Finset.mem_erase.mp ha).1]))
  have hh := Finset.sum_le_sum ha
  rw [Finset.sum_add_distrib] at hh
  change (∑ a, c a a) + 2 * ∑ a ∈ other i, c i a ≤ ∑ a, ∑ b, c a b
  rw [← Finset.add_sum_erase _ (fun a => c a a) (Finset.mem_univ i),
    ← Finset.add_sum_erase _ (fun a => ∑ b, c a b) (Finset.mem_univ i),
    ← Finset.add_sum_erase _ (c i) (Finset.mem_univ i)]
  unfold other at hh ⊢
  linarith only [hh]

private theorem diagonal :
    (∑ a, cost κ H i a a) = κ i * U κ (row H i) + D κ (row H i) i := by
  rw [D,U,V,Finset.mul_sum,Finset.sum_div,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => by unfold cost row; ring

include h hs in
private theorem off (j : Fin n) :
    cost κ H j j i = (row H i j)^2 / κ i + (row H i j)^2 / κ j := by
  rw [cost,row,hs.symm j j i,hs.swap j i j]
  have hi := h i
  have hj := h j
  field_simp

private theorem transpose (z : Fin n → Fin n → ℝ) :
    (∑ i, ∑ a ∈ other i, z i a) = ∑ a, ∑ i ∈ other a, z i a := by
  have he (f : Fin n → Fin n → ℝ) :
      (∑ i, ∑ a ∈ other i, f i a) = ∑ i, ∑ a, if i = a then 0 else f i a := by
    exact Finset.sum_congr rfl fun i _ => by
      rw [← Finset.add_sum_erase _ (fun a => if i = a then 0 else f i a) (Finset.mem_univ i),
        ite_eq_left rfl,zero_add]
      exact Finset.sum_congr rfl fun a ha => (ite_eq_right (Ne.symm (Finset.mem_erase.mp ha).1)).symm
  rw [he z,he (fun a i => z i a),Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => by
    by_cases h : i = a <;> simp [h,Ne.symm]

include h hs in
theorem discard :
    (∑ i, (κ i * U κ (row H i) + B κ (row H i) i + C κ (row H i) i + D κ (row H i) i)) ≤
      ∑ i, ∑ a, ∑ b, cost κ H i a b := by
  have hh := Finset.sum_le_sum (s:=Finset.univ) fun i _ => discard_row i h hs
  rw [Finset.sum_add_distrib,← Finset.mul_sum,transpose (fun i a => cost κ H i i a),
    Finset.mul_sum,← Finset.sum_add_distrib] at hh
  refine le_trans (le_of_eq ?_) hh
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [diagonal i]
  simp only [off i h hs,B,C,tail,weighted,Finset.sum_add_distrib,← Finset.sum_div]
  ring

include h hs in
/-- After Codazzi the terms with unequal indices give Bᵢ and Cᵢ,
as explained below (3-15). -/
theorem absorption (ε : ℝ) (hh : ∀ i, 0 ≤ balance κ (row H i) i ε) :
    (∑ i, E κ (row H i) i) ≤ (∑ i, κ i * ((1-ε) * S κ (row H i) ^ 2)) +
      ∑ i, ∑ a, ∑ b, cost κ H i a b := by
  apply le_trans _ (add_le_add le_rfl (discard h hs))
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have hi := hh i
  rw [balance,A] at hi
  linarith only [hi]

end UnifiedFlow.GRW

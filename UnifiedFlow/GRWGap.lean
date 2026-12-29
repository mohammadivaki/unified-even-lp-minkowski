module

public import UnifiedFlow.GRWA3
public import UnifiedFlow.GRWBalance

/-! # The last estimates (A-5) and (A-6) of Lemma 13 -/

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

section
variable {n : ℕ} (κ v : Fin n → ℝ) (i : Fin n) (ε : ℝ)

/-- The diagonal estimate used in (A-4) and (A-6). In top degree one
can retain every index in the first block without a negative remainder. -/
theorem A4 (s : Finset (Fin n)) (h : ∀ j, 0 < κ j) (he : ε ≤ 1) :
    κ i * ∑ a ∈ s, v a ^ 2 ≤ W κ * A κ v i ε := by
  have hw := W_pos h i
  have hi := h i
  have hc : ∑ a ∈ s, v a ^ 2 ≤ W κ * U κ v := by
    unfold U
    rw [Finset.mul_sum]
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
      (fun a _ _ => mul_nonneg hw.le (sq_nonneg _)))
    apply Finset.sum_le_sum
    intro a _
    have ha := h a
    have hh := mul_le_mul_of_nonneg_right (W_le κ a) (sq_nonneg (v a))
    field_simp
    linarith only [hh]
  rw [A]
  have hu := mul_nonneg (sub_nonneg.mpr he) (sq_nonneg (S κ v))
  linarith only [mul_le_mul_of_nonneg_left hc hi.le,mul_nonneg (mul_pos hw hi).le hu]

end

variable {n : ℕ} (r v : Fin n → ℝ) (s : Finset (Fin n)) (k : ℕ)


variable (i j : Fin n) {ε δ : ℝ} {r}

theorem gap_start (hr : ∀ a, 0 < r a) (he : ε ≤ 1) (hi : i ∈ s) :
    weighted r v i ≤ balance r v i ε := by
  have hw := W_pos hr i
  have hs : v i ^ 2 ≤ ∑ a ∈ s, v a ^ 2 :=
    Finset.single_le_sum (f:=fun a => v a ^ 2) (fun a _ => sq_nonneg _) hi
  have hc : r i * v i ^ 2 / W r ≤ A r v i ε := by
    rw [div_le_iff₀ hw,mul_comm (A r v i ε)]
    exact (mul_le_mul_of_nonneg_left hs (hr i).le).trans (A4 r v i ε s hr he)
  rw [balance]
  linarith only [hc,A2 v i hr]

/-- The gap estimate on p. 276. The diagonal estimate (A-4)
for σₙ gives zero remainder in both (A-5) and (A-6). -/
theorem A6 (hr : ∀ a, 0 < r a) (he : ε ≤ 1) (hi : i ∈ s)
    (_hd : 0 < δ) (hg : ∀ a ∉ s, r a ≤ δ * r j) :
    (∑ a ∈ sᶜ, (v a)^2 / (δ * r j)) ≤ balance r v i ε := by
  refine le_trans ?_ (gap_start v s i hr he hi)
  have hlo : sᶜ ⊆ other i := by
    intro a ha
    exact mem_erase.mpr ⟨fun he => mem_compl.mp ha (he.symm ▸ hi),mem_univ _⟩
  apply le_trans (b:=∑ a ∈ sᶜ, (v a)^2 / r a)
  · exact sum_le_sum fun a ha =>
      div_le_div_of_nonneg_left (sq_nonneg _) (hr a) (hg a (mem_compl.mp ha))
  · exact sum_le_sum_of_subset_of_nonneg hlo fun a _ _ => div_nonneg (sq_nonneg _) (hr a).le

theorem A5 (hr : ∀ a, 0 < r a) (he : ε ≤ 1)
    (hd : 0 < δ) (hg : ∀ a ≠ i, r a ≤ δ * r i) :
    (∑ a ∈ other i, (v a)^2 / (δ * r i)) ≤ balance r v i ε := by
  have heq : other i = ({i} : Finset (Fin n))ᶜ := by ext; simp [other]
  rw [heq]
  exact A6 v {i} i i hr he (mem_singleton_self _) hd
    (fun a ha => hg a (by simpa using ha))

theorem lemma_13_gap (hr : ∀ a, 0 < r a) (he : ε ≤ 1) (hi : i ∈ s)
    (hd : 0 < δ) (hg : ∀ a ∉ s, r a ≤ δ * r j) :
    0 ≤ balance r v i ε :=
  (sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (mul_pos hd (hr j)).le).trans
    (A6 v s i j hr he hi hd hg)

end UnifiedFlow.GRW

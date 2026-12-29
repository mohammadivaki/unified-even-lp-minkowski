module

public import UnifiedFlow.GRWGap

/-! # Lemma 13 and the alternative of Corollary 14 -/

@[expose] public section
noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open RadiiFlow RadiiFlow.Estimates RadiiFlow.Gauss

namespace UnifiedFlow.GRW

variable {n : ℕ} (κ v : Fin n → ℝ) (i : Fin n) (ε : ℝ)


/-- Lemma 13, with indices numbered from zero. The first block ends at l.
For a singleton use (A-5). Otherwise, after (A-6), use the first
block bound κᵢ ≥ δ κ₁ to express the positive coefficient in terms of κᵢ. -/
theorem lemma_13 (j l m : Fin n) (δ δ' : ℝ) (he : ε ≤ 1)
    (h : ∀ a, 0 < κ a) (ho : Antitone κ) (hj : j.val = 0)
    (hlm : m.val = l.val + 1) (hd : 0 < δ) (hd' : 0 < δ')
    (hδ : δ * κ j ≤ κ l) (hm : κ m ≤ δ' * κ j) (hi : i ≤ l) :
    0 ≤ balance κ v i ε := by
  have hg (a : Fin n) (ha : l < a) : κ a ≤ δ' * κ j :=
    (ho (show m ≤ a by omega)).trans hm
  by_cases hl : l = j
  · have hij : i = j := by omega
    subst i
    exact (Finset.sum_nonneg fun _ _ =>
      div_nonneg (sq_nonneg _) (mul_pos hd' (h j)).le).trans
      (A5 v j h he hd' fun a ha => hg a (by omega))
  · have hp : δ * κ j ≤ κ i := hδ.trans (ho hi)
    have hgap := A6 v (Finset.Iic l) i j h he (Finset.mem_Iic.mpr hi) hd'
      (fun a ha => hg a (lt_of_not_ge (fun h => ha (Finset.mem_Iic.mpr h))))
    refine le_trans ?_ hgap
    refine le_trans (b:=∑ a ∈ (Finset.Iic l)ᶜ, (v a)^2 * δ / (δ' * κ i))
      (Finset.sum_nonneg fun _ _ => div_nonneg (mul_nonneg (sq_nonneg _) hd.le)
        (mul_pos hd' (h i)).le) ?_
    refine Finset.sum_le_sum fun a _ => ?_
    rw [div_le_div_iff₀ (mul_pos hd' (h i)) (mul_pos hd' (h j))]
    linear_combination (v a)^2 * δ' * hp

/-- Corollary 14. For the determinant, the estimates above permit the
same choice δⱼ = 1/2 throughout the induction. -/
theorem corollary_14 (κ : Fin n → ℝ) (v : Fin n → Fin n → ℝ)
    (h : ∀ i, 0 < κ i) (ho : Antitone κ) (he : ε ≤ 1) (j : Fin n) (hj : j.val = 0) :
    (∀ i, j < i → κ j / 2 < κ i) ∨ ∀ i, 0 ≤ balance κ (v i) i ε := by
  by_cases hall : ∀ i, j < i → κ j / 2 < κ i
  · exact Or.inl hall
  right
  push Not at hall
  let s := Finset.univ.filter fun i => j < i ∧ κ i ≤ κ j / 2
  obtain ⟨i,hi,hκ⟩ := hall
  have hs : s.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi,hκ⟩⟩
  let m := s.min' hs
  obtain ⟨_,hjm,hm⟩ := Finset.mem_filter.mp (s.min'_mem hs)
  change j < m at hjm
  change κ m ≤ κ j / 2 at hm
  let l : Fin n := ⟨m.val-1,by omega⟩
  have hl : (1/2:ℝ) * κ j ≤ κ l := by
    have hv : l.val = m.val - 1 := rfl
    by_cases hlj : l = j
    · rw [hlj]; linarith only [h j]
    have hn : l ∉ s := fun hh => (show l < m by omega).not_ge (s.min'_le l hh)
    have ht : j < l := by omega
    exact le_of_not_gt fun hu => hn
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht,by linarith only [hu]⟩)
  intro a
  rcases le_or_gt m a with hma|ham
  · have hh : κ a ≤ κ j / 2 := (ho hma).trans hm
    have h₃ : Real.sqrt 3 ≤ 2 := by
      exact (Real.sqrt_le_iff).mpr ⟨by norm_num,by norm_num⟩
    have hc : Real.sqrt 3 * κ a ≤ κ j := by
      linarith only [mul_le_mul_of_nonneg_right h₃ (h a).le,hh]
    exact lemma_12 (v a) a h he j (hjm.trans_le hma).ne hc
  · have hv : l.val = m.val-1 := rfl
    exact lemma_13 κ (v a) a ε j l m (1/2) (1/2) he h ho hj (by omega)
      (by norm_num) (by norm_num) hl (by linarith only [hm]) (by omega)

end UnifiedFlow.GRW

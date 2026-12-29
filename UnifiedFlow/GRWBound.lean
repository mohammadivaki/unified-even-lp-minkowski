module

public import UnifiedFlow.GRWEstimate

/-! # The two cases after (3-15) -/

@[expose] public section
noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open RadiiFlow RadiiFlow.Estimates RadiiFlow.Estimates.Least RadiiFlow.Gauss
open RadiiFlow.EvolutionTensor Spherical.Newton Homotopy Parabolic

namespace UnifiedFlow.GRW

variable {n : ℕ} (B : Body n) (u : Directions n) (i j a b : Fin n)


variable {p E C a q N A : ℝ} {f : Spherical.Space n}

private theorem from_time {h W V T : ℝ} (hh : 0 < h) (hw : 0 < W) (hv : 0 < V)
    (ht : 0 ≤ (V * (W * (T - (2-p)/h + T * (C-(C+2)) + N*(C+2)/h)) + E*W)/W
      - (C+2) * ((V - h*E)/h)) :
    T ≤ (N*(C+2) - (C+2) + (p-2))/h + (1+(C+2))* (E/V) := by
  field_simp at ht ⊢
  linarith only [ht]

def limit (n : ℕ) (p C a q E : ℝ) :=
  ((n:ℝ)*(C+2) + |p-2|)/a + (1+(C+2)) * (E/q)

include i in
theorem trace_bound (h : Hom B.s) (hs : B.Strict) (hφ : ∀ v, 0 < Spherical.Space.S n f v)
    (hw : WeightBound p f C) (hC : 0 < C) (ha : 0 < a) (hq : 0 < q)
    (hh : a ≤ B.s u.val) (hv : q ≤ speedAt B u p f) (hn : 0 ≤ N) (he : E ≤ N)
    (ht : 0 ≤ timeTerm B u p f E (C+2)) (hl : ∀ i, spatialResidual B u i (C+2) ≤ 0)
    (hj : ∀ i, 0 ≤ balance (κ B u) (row (H₁ B u) i) i (1/2)) :
    trace B u ≤ limit n p C a q N := by
  have hh₀ := B.positive u
  have hp := speed_pos B u p f h hs hφ
  have hw₀ := GRW.W_pos (fun j => k_pos B u j hs) i
  have h₁ := sum_bound B u h hs hw hC (by linarith : C ≤ C+2) hl hj
  have h₂ : (∑ i, κ B u i * changeOp B u p f E i i) =
      speedAt B u p f * (∑ i, κ B u i * (lapInv B u i + reactionTerm B u i p f)) +
      E * W (κ B u) := by
    rw [W,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [changeOp,inv_reaction B u j p f h hs hφ]
    ring
  rw [timeTerm,h₂] at ht
  have hu := from_time hh₀ hw₀ hp (ht.trans (sub_le_sub
    (div_le_div_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left h₁ hp.le) le_rfl) hw₀.le)
    le_rfl))
  apply hu.trans
  have h₃ : (n:ℝ)*(C+2) - (C+2) + (p-2) ≤ (n:ℝ)*(C+2) + |p-2| := by
    linarith only [hC,le_abs_self (p-2)]
  apply add_le_add
  · exact (div_le_div_of_nonneg_right h₃ hh₀.le).trans (div_le_div_of_nonneg_left
      (by positivity) ha hh)
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (div_le_div_of_nonneg_right he hp.le).trans (div_le_div_of_nonneg_left hn hq hv)

/-- If all curvatures are comparable to the largest one, the upper
bound for the determinant gives the required estimate. -/
theorem first_case (hs : B.Strict) (hA : 0 < A) (hd : A ≤ sigma n (B.radii u))
    (hm : ∀ j, κ B u i / 2 ≤ κ B u j) :
    κ B u i ≤ 2 * max 1 A⁻¹ := by
  have hi := k_pos B u i hs
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  have hk : (κ B u i / 2)^n ≤ A⁻¹ := by
    have hc : ∏ j, (κ B u i / 2) ≤ ∏ j, κ B u j :=
      Finset.prod_le_prod₀ (fun j _ => by positivity) (fun j _ => hm j)
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hc
    apply hc.trans
    have he : (∏ j, κ B u j) = (sigma n (B.radii u))⁻¹ := by
      simp [κ,sigma,pk_top]
    rw [he]
    simpa using one_div_le_one_div_of_le hA hd
  rcases le_total (κ B u i / 2) 1 with h|h
  · linarith only [h,le_max_left (1:ℝ) A⁻¹]
  have he := le_self_pow₀ h hn.ne'
  linarith only [he,hk,le_max_right (1:ℝ) A⁻¹]

end UnifiedFlow.GRW

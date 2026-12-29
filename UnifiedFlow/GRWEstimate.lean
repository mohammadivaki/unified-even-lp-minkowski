module

public import UnifiedFlow.GRWYoung

/-! # Summation of the maximum principle inequality -/

@[expose] public section
noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open RadiiFlow RadiiFlow.Estimates RadiiFlow.Estimates.Least RadiiFlow.Gauss
open RadiiFlow.EvolutionTensor Spherical.Newton Homotopy Parabolic

namespace UnifiedFlow.GRW

variable {n : ℕ} (B : Body n) (u : Directions n) (i j a b : Fin n)


private theorem single {x r h α C W D J G T Q L S F p n : ℝ}
    (hx : 0 < x) (hw : 0 < W) (hn : 0 ≤ n) (hC : 0 < C) (hα : C ≤ α)
    (hr : x*r = 1) (hk : x^2 ≤ W)
    (hc : 1/2 * G^2 + (2-p) * (r/h) - C - C * D^2 ≤ F)
    (hl : (L+S)/W - 2*Q^2/W^2 - α*(r/h - 1 - D^2) ≤ 0) :
    x * (L + (-(n+1) * x^2 + T*x - x^2 * (J+F))) +
      (x^3 * (J + 1/2 * G^2) + x*S - x * (2 * Q^2 / W)) ≤
    x^2 * (T - (2-p)/h) + W*x * (C-α) + W*α/h := by
  have he : L + S - 2*Q^2/W ≤ W*α*(r/h-1-D^2) := by
    have hu := mul_le_mul_of_nonneg_left hl hw.le
    rw [mul_zero] at hu
    field_simp at hu ⊢
    linarith only [hu]
  have h₁ := mul_le_mul_of_nonneg_left hc (pow_pos hx 3).le
  have h₂ := mul_le_mul_of_nonneg_left he hx.le
  have h₃ := mul_le_mul_of_nonneg_left hk (mul_pos hx hC).le
  have h₄ := mul_le_mul_of_nonneg_right
    (mul_le_mul hk hα hC.le hw.le) (mul_nonneg hx.le (sq_nonneg D))
  have h₅ : x*r/h = 1/h := by rw [hr]
  have h₆ := congrArg (fun t => (2-p)*x^2*t) h₅
  have h₇ := congrArg (fun t => W*α*t) h₅
  have h₈ := mul_nonneg (show 0 ≤ n+1 by linarith) (pow_pos hx 3).le
  simp only [div_eq_mul_inv] at h₁ h₂ h₆ h₇ ⊢
  linarith only [h₁,h₂,h₃,h₄,h₆,h₇,h₈]

variable {p α C : ℝ} {f : Spherical.Space n}

theorem pointwise (hs : B.Strict) (hw : WeightBound p f C) (hC : 0 < C) (hα : C ≤ α)
    (hl : spatialResidual B u i α ≤ 0) :
    κ B u i * (lapEntry B u i + reactionTerm B u i p f) + bad B u i ≤
      κ B u i ^ 2 * (trace B u - (2-p)/B.s u.val) +
        W (κ B u)*κ B u i * (C-α) + W (κ B u)*α/B.s u.val := by
  have he : κ B u i * B.radii u i = 1 := inv_mul_cancel₀ (hs u i).ne'
  unfold reactionTerm bad
  simpa only [mixed,add_assoc] using single (k_pos B u i hs)
    (GRW.W_pos (fun j => k_pos B u j hs) i) (Nat.cast_nonneg (α:=ℝ) n) hC hα he (W_le _ i)
      (hw B u i) (show (lapEntry B u i + squares B u i) / W (κ B u) -
        2 * traceGrad B u i ^ 2 / (W (κ B u))^2 -
        α * (B.radii u i / B.s u.val - 1 - slope B u i ^ 2) ≤ 0 from hl)
      (J:=sq B u i) (T:=trace B u)

theorem lap_interchange :
    (∑ i, κ B u i * lapInv B u i) = ∑ i, κ B u i * lapEntry B u i := by
  simp only [lapInv,lapEntry,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => by ring

/-- Summation of (3-15) in the second case of Corollary 14. -/
theorem sum_bound (h : Hom B.s) (hs : B.Strict)
    (hw : WeightBound p f C) (hC : 0 < C) (hα : C ≤ α)
    (hl : ∀ i, spatialResidual B u i α ≤ 0)
    (hh : ∀ i, 0 ≤ balance (κ B u) (row (H₁ B u) i) i (1/2)) :
    (∑ i, κ B u i * (lapInv B u i + reactionTerm B u i p f)) ≤
      W (κ B u) * (trace B u - (2-p)/B.s u.val +
        trace B u * (C-α) + (n:ℝ)*α/B.s u.val) := by
  have he := Finset.sum_le_sum (s:=Finset.univ) fun i _ => pointwise B u i hs hw hC hα (hl i)
  rw [Finset.sum_add_distrib] at he
  have hu := (le_add_of_nonneg_right (a:=∑ i, κ B u i *
    (lapEntry B u i + reactionTerm B u i p f)) (bad_nonneg B u h hs hh)).trans he
  have hd : (∑ i, κ B u i * (lapInv B u i + reactionTerm B u i p f)) =
      (∑ i, κ B u i * (lapEntry B u i + reactionTerm B u i p f)) := by
    simp only [mul_add,Finset.sum_add_distrib,lap_interchange]
  rw [hd]
  apply le_trans hu
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul,
    ← Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold W trace
  exact le_of_eq (by ring)

end UnifiedFlow.GRW

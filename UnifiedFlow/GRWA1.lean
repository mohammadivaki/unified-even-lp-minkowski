module

public import UnifiedFlow.GRWConcavity

/-! # The Cauchy--Schwarz estimate (A-1) -/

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


variable {r k} {ε δ : ℝ}

/-- The Cauchy--Schwarz step on p. 274, after division by σₙ.
Here both density derivatives use the diagonal variation diag v. -/
theorem grw_2_4 (hk : k < n) (hr : ∀ i, 0 < r i) (hd : 0 < δ) :
    let m := (n:ℝ)-k
    (1+(1-δ)/m)*densityFirst k r (diag v)^2 - densitySecond k r (diag v) ≤
      ((1/δ-1)/m)*S r v^2 + U r v := by
  let m := (n:ℝ)-k
  let z := densityFirst k r (diag v)
  have hm : 0 < m := sub_pos.mpr (by exact_mod_cast hk)
  have hq : (m+1)*z^2 - 2*S r v*z + S r v^2 - m*U r v ≤
      m*densitySecond k r (diag v) := quotient_concavity r v k hk hr
  change (1+(1-δ)/m)*z^2 - _ ≤ ((1/δ-1)/m)*_ + _
  field_simp
  linear_combination δ * hq + sq_nonneg (S r v - δ*z)

theorem A1_normalized (hk₀ : 0 < k) (hk : k < n)
    (hr : ∀ i, 0 < r i) (he : ε < 1) :
    (1 + (1-ε)/(((n:ℝ)-1)*(2-ε))) * densityFirst k r (diag v)^2 -
        densitySecond k r (diag v) ≤ (1-ε)*S r v^2 + U r v := by
  have ha : 0 < (n:ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (show 1 < n from lt_of_le_of_lt hk₀ hk))
  have hb : 1 ≤ (n:ℝ) - k := by
    have hg : (k:ℝ) + 1 ≤ (n:ℝ) := by exact_mod_cast hk
    linarith
  have hc : (n:ℝ) - k ≤ (n:ℝ) - 1 :=
    sub_le_sub_left (by exact_mod_cast hk₀ : (1:ℝ) ≤ k) _
  have hp : 0 < 2-ε := by linarith
  have hq := grw_2_4 v hk hr (one_div_pos.mpr hp)
  dsimp only at hq
  rw [one_div_one_div,show 2-ε-1 = 1-ε by ring] at hq
  have hz : (1-ε)/(((n:ℝ)-1)*(2-ε)) ≤ (1-1/(2-ε))/((n:ℝ)-k) := by
    rw [show 1-1/(2-ε) = (1-ε)/(2-ε) by field_simp; ring,div_div]
    exact div_le_div_of_nonneg_left (sub_nonneg.mpr he.le)
      (mul_pos hp (by linarith)) (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hc hp.le)
  refine le_trans ?_ (hq.trans ?_)
  · gcongr
  exact add_le_add_left (mul_le_mul_of_nonneg_right
    (div_le_self (sub_nonneg.mpr he.le) hb) (sq_nonneg _)) _

/-- Equation (A-1) divided by σₙ. -/
theorem A1 (hk₀ : 0 < k) (hk : k < n) (hr : ∀ i, 0 < r i) (he : ε < 1) :
    (1 + (1-ε)/(((n:ℝ)-1)*(2-ε))) * densityFirst k r (diag v)^2 -
      densitySecond k r (diag v) ≤
      (2-ε)*densityFirst n r (diag v)^2 - densitySecond n r (diag v) := by
  let i : Fin n := ⟨0,hk₀.trans hk⟩
  have hh := A_eq v i hr ε
  rw [A] at hh
  rw [← mul_left_cancel₀ (hr i).ne' hh]
  exact A1_normalized v hk₀ hk hr he

end UnifiedFlow.GRW

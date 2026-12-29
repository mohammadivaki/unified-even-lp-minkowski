module

public import UnifiedFlow.GRWTime

/-! # The mixed terms and the sign of the curvature derivative terms -/

@[expose] public section
noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open RadiiFlow RadiiFlow.Estimates RadiiFlow.Estimates.Least RadiiFlow.Gauss
open RadiiFlow.EvolutionTensor Spherical.Newton Homotopy Parabolic

namespace UnifiedFlow.GRW

variable {n : ℕ} (B : Body n) (u : Directions n) (i j a b : Fin n)


open GuanMa

variable (p : ℝ) (f : Spherical.Space n)

def mixed :=
  grad B u i ^ 2 + 2 * first B u i p f * grad B u i + second B u i p f

def WeightBound (C : ℝ) : Prop :=
  ∀ (B : Body n) (u : Directions n) (i : Fin n),
    (1 / 2 : ℝ) * grad B u i ^ 2 + (2-p) * (B.radii u i / B.s u.val)
      - C - C * slope B u i ^ 2 ≤ mixed B u i p f

/-- The Young inequality (3-12) is used with ε = 1/2. In Gauss map
coordinates, the terms with the derivative in the normal direction in
(3-14) have already cancelled. -/
theorem weight_bound (hφ : ∀ v, 0 < Spherical.Space.S n f v) :
    ∃ C : ℝ, 0 < C ∧ WeightBound p f C := by
  obtain ⟨β,hβ,hβ'⟩ := exponent f hφ
  have hu : Continuous (fun x : UnitTangent n => x.val.1) :=
    continuous_fst.comp continuous_subtypeVal
  have hv : Continuous (fun x : UnitTangent n => x.val.2.val) :=
    continuous_subtypeVal.comp (continuous_snd.comp continuous_subtypeVal)
  have hc : Continuous (relativeFirst f) :=
    (((Spherical.Space.first n f).continuous.comp hu).clm_apply hv).div
      ((Spherical.Space.S n f).continuous.comp hu) (fun x => (hφ _).ne')
  obtain ⟨b,hb⟩ := isCompact_univ.bddAbove_image (hc.pow 2).continuousOn
  let C := β + |2-p| + 2*|b| + 2*(2-p)^2
  have hp : 0 < β := zero_lt_one.trans_le hβ
  refine ⟨C,by unfold C; positivity,?_⟩
  intro B u i
  have hg : 0 < supportLine B u i 0 := by rw [support_zero]; exact B.positive u
  have ht := (restriction_jet f (principalAxis u B i) hφ).mul ((support_jet B u i).power hg (2-p))
  have ht₀ : 0 < thetaLine u B i p f 0 := mul_pos (hφ _) (Real.rpow_pos_of_pos hg _)
  have h₁ := ht.first.deriv
  have h₂ := ht.second.deriv
  change deriv (thetaLine u B i p f) 0 = thetaLine u B i p f 0 * _ at h₁
  change twice (thetaLine u B i p f) = thetaLine u B i p f 0 * _ at h₂
  rw [mixed,first,second,h₁,h₂,mul_div_cancel_left₀ _ ht₀.ne',mul_div_cancel_left₀ _ ht₀.ne']
  let a := relativeFirst f (principalAxis u B i)
  have ha : a^2 ≤ |b| := le_trans (hb ⟨_,mem_univ (principalAxis u B i),rfl⟩) (le_abs_self _)
  have h₃ : β + (2-p) + 2*a^2 ≤ C := by
    unfold C
    linarith only [ha,le_abs_self (2-p),sq_nonneg (2-p)]
  have h₄ : (2-p) + 2*(2-p)^2 ≤ C := by
    unfold C
    linarith only [hp,le_abs_self (2-p),abs_nonneg b]
  let d := slope B u i
  have hy := sq_nonneg (grad B u i + 2*(a+(2-p)*d))
  have hz := sq_nonneg (a-(2-p)*d)
  have he := mul_le_mul_of_nonneg_right h₄ (sq_nonneg d)
  simp only [d,a,slope] at hy hz he h₃ ⊢
  linarith only [hβ' (principalAxis u B i),h₃,hy,hz,he]

def bad :=
  κ B u i ^ 3 * (sq B u i + 1/2 * grad B u i ^ 2) +
    κ B u i * squares B u i - κ B u i * (2 * traceGrad B u i ^ 2 / W (κ B u))

theorem bad_nonneg (h : Hom B.s) (hs : B.Strict)
    (hh : ∀ i, 0 ≤ balance (κ B u) (row (H₁ B u) i) i (1/2)) :
    0 ≤ ∑ i, bad B u i := by
  have hk (j) := k_pos B u j hs
  have he := absorption hk (H_codazzi B u h hs) _ hh
  rw [← Finset.sum_add_distrib] at he
  have hc (j) : bad B u j =
      (κ B u j * ((1-1/2) * S (κ B u) (row (H₁ B u) j) ^ 2)
        + ∑ a, ∑ b, cost (κ B u) (H₁ B u) j a b) - E (κ B u) (row (H₁ B u) j) j := by
    rw [bad,cost_eq B u j h hs,E_eq B u j hs,S_eq B u j h hs,squares]
    ring
  simp_rw [hc]
  rw [Finset.sum_sub_distrib]
  exact sub_nonneg.mpr he

end UnifiedFlow.GRW

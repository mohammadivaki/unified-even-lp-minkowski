module

public import UnifiedFlow.Lemma7Continuity

/-! # Estimate (3-8) and the passage back to the original body -/

@[expose] public section
noncomputable section

open Set Metric Real ConvexBody Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open RadiiFlow

namespace UnifiedFlow.Polar

variable {n : ℕ} {D : Set ℝ} {t p : ℝ} {φ : Profile n}

variable {a b c L U B J M : ℝ} {f : Ambient n → ℝ}

theorem inverse_bounds (p : ℝ) (hs : Newton.Smooth f) (hp : ∀ u : Sphere n, 0 < f u.val)
    (hL : 0 < L) (hc : c < L) :
    ∃ J > 0, ∀ z ∈ band n L U, (coefficient p f c z)⁻¹ ≤ J := by
  let g := coefficient p f c
  have h (z) (hz : z ∈ band n L U) : 0 < g z ∧ ContDiffAt ℝ ∞ g z :=
    coeff_regular hs hp hL hc hz
  have h₁ : ContinuousOn (fun z => (g z)⁻¹) (band n L U) := fun z hz =>
    ((h z hz).2.continuousAt.inv₀ (h z hz).1.ne').continuousWithinAt
  obtain ⟨J,hJ⟩ := band_compact.exists_bound_of_continuousOn h₁
  exact ⟨max 1 J,one_pos.trans_le (le_max_left ..),fun z hz => (le_abs_self _).trans
    ((hJ z hz).trans (le_max_right ..))⟩

namespace Body
variable (A : Body n)

theorem inverse_density (u : Directions n) :
    (A.dual.S u)⁻¹ = A.h (A.dual.dir u)^(n+2) * A.dual.h u^(n+2) * A.S (A.dual.dir u) := by
  symm
  apply eq_inv_of_mul_eq_one_left
  linear_combination A.polar_curvature u

theorem transfer (ha : 0 < a) (hb : 0 < b) (hh : ∀ u, A.h u ∈ Icc a b)
    (u : Directions n) :
    A.S u ≤ (a^(n+2) * (b⁻¹)^(n+2))⁻¹ * (A.dual.S (A.dir u))⁻¹ := by
  have h : 0 < a^(n+2) * (b⁻¹)^(n+2) := by positivity
  rw [A.inverse_density,A.dir_dual]
  have h₁ := pow_le_pow_left₀ ha.le (hh u).1 (n+2)
  have h₂ := pow_le_pow_left₀ (inv_pos.mpr hb).le (A.polar_bounds ha hh (A.dir u)).1 (n+2)
  exact (le_inv_mul_iff₀ h).mpr (mul_le_mul_of_nonneg_right
    (mul_le_mul h₁ h₂ (by positivity) (pow_pos (A.h_pos u) _).le) (A.S_pos u).le)

theorem transfer_back (ha : 0 < a) (hh : ∀ u, A.h u ∈ Icc a b)
    (hM : ∀ u, A.S u ≤ M) (u : Directions n) :
    (A.dual.S u)⁻¹ ≤ b^(n+2) * (a⁻¹)^(n+2) * M := by
  rw [A.inverse_density]
  have h₁ := pow_le_pow_left₀ (A.h_pos _).le (hh (A.dual.dir u)).2 (n+2)
  have hu := (A.polar_bounds ha hh u).2
  have h₂ := pow_le_pow_left₀ (A.dual.h_pos u).le (hu.1.trans hu.2) (n+2)
  have hb : 0 < b := (A.h_pos u).trans_le (hh u).2
  exact mul_le_mul (mul_le_mul h₁ h₂ (pow_pos (A.dual.h_pos u) _).le (by positivity))
    (hM _) (A.S_pos _).le (by positivity)

end Body

namespace Family
variable (P : Family n D)

theorem initial_theta (ha : 0 < a) (hh : ∀ u, P.h 0 u ∈ Icc a b)
    (hM : ∀ u, P.S 0 u ≤ M) (hB : 0 < B)
    (hbound : ∀ z ∈ band n b⁻¹ a⁻¹, coefficient p f c z ≤ B) (u : Directions n) :
    P.Θ p (fun v => f v.val) c 0 u ≤ B * (b^(n+2) * (a⁻¹)^(n+2) * M) := by
  rw [P.theta_eq,div_eq_mul_inv]
  exact mul_le_mul (hbound _ (P.pair_mem ha hh u)) ((P.B 0).transfer_back ha hh hM u)
    (inv_pos.mpr ((P.B 0).dual.S_pos u)).le hB.le

/-- Equation (3-8) follows by multiplying (3-6) by a bounded
positive factor. -/
theorem inverse_bound (ha : 0 < a) (hh : ∀ u, P.h t u ∈ Icc a b)
    (hJ : ∀ z ∈ band n b⁻¹ a⁻¹, (coefficient p f c z)⁻¹ ≤ J)
    {u : Directions n} (hg : 0 < coefficient p f c (P.pair t u)) :
    (P.density t u)⁻¹ ≤ J * P.Θ p (fun v => f v.val) c t u := by
  rw [P.theta_eq,div_eq_mul_inv]
  have hx : 0 < (P.density t u)⁻¹ := inv_pos.mpr ((P.B t).dual.S_pos u)
  have h₁ := mul_le_mul_of_nonneg_right (hJ _ (P.pair_mem ha hh u)) (mul_pos hg hx).le
  rwa [inv_mul_cancel_left₀ hg.ne'] at h₁

end Family
end UnifiedFlow.Polar

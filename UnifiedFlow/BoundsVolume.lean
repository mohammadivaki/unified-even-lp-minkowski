module

public import UnifiedFlow.Path

/-! # The bound (4-1) after normalization by volume -/

@[expose] public section
noncomputable section

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow

namespace UnifiedFlow
open RadiiFlow.Motion RadiiFlow.Orbit Parabolic

variable {n : ℕ} {p : ℝ} {D : Set ℝ} {φ s : Ambient n → ℝ} {Z : Surface n}
    {X : ℝ → Surface n} {ν : ℝ → Sphere n → Sphere n} {z : ℝ → Spherical.Space n}
    {a r : ℝ → ℝ} {hn : 0 < n}
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 180000

/-- Two concentric balls give explicit bounds after dilation. -/
theorem normalized_bounds {l R : ℝ} {h : C(Sphere n, ℝ)}
    (hl : 0 < l) (hu : ∀ u, h u ∈ Icc l R) (u : Sphere n) :
    normalized h u ∈ Icc (l / R) (R / l) := by
  have hR : 0 < R := hl.trans_le ((hu u).1.trans (hu u).2)
  have hlo : Metric.closedBall (0 : Ambient n) l ⊆ Approximation.body h := by
    intro x hx v
    apply le_trans (real_inner_le_norm x v.val)
    rw [norm_eq_of_mem_sphere,mul_one]
    exact (mem_closedBall_zero_iff.mp hx).trans (hu v).1
  have hhi : Approximation.body h ⊆ Metric.closedBall (0 : Ambient n) R :=
    fun _ hx => mem_closedBall_zero_iff.mpr
      (Approximation.body_norm_bound hx hR.le (fun v => (hu v).2))
  have hlv : l^(n+1) * ball n ≤ V h := by
    have H := measureReal_mono (μ := volume) hlo
      (Approximation.compact_body h.continuous).measure_lt_top.ne
    rwa [Measure.addHaar_real_closedBall' _ _ hl.le,finrank_euclideanSpace_fin] at H
  have hhv : V h ≤ R^(n+1) * ball n := by
    have H := measureReal_mono (μ := volume) hhi (isCompact_closedBall _ _).measure_lt_top.ne
    rwa [Measure.addHaar_real_closedBall' _ _ hR.le,finrank_euclideanSpace_fin] at H
  have hb := ball_pos n
  have hv := (mul_pos (pow_pos hl (n+1)) hb).trans_le hlv
  have hd := dilation_pos hv
  have hd₁ : 1 ≤ dilation h * R := by
    apply le_of_pow_le_pow_left₀ (n := n+1) (by omega) (by positivity)
    rw [one_pow,mul_pow]
    apply le_of_mul_le_mul_right _ hb
    rw [one_mul,mul_assoc]
    exact (dilation_pow hv).symm.le.trans (mul_le_mul_of_nonneg_left hhv (pow_nonneg hd.le _))
  have hd₂ : dilation h * l ≤ 1 := by
    apply le_of_pow_le_pow_left₀ (n := n+1) (by omega) (by positivity)
    rw [one_pow,mul_pow]
    apply le_of_mul_le_mul_right _ hb
    rw [one_mul,mul_assoc]
    exact (mul_le_mul_of_nonneg_left hlv (pow_nonneg hd.le _)).trans (dilation_pow hv).le
  change dilation h * h u ∈ Icc (l/R) (R/l)
  rw [mem_Icc,div_le_iff₀ hR,le_div_iff₀ hl]
  constructor
  · rw [mul_right_comm]
    exact (hu u).1.trans (le_mul_of_one_le_left (hl.trans_le (hu u).1).le hd₁)
  · rw [mul_right_comm]
    exact (mul_le_of_le_one_left (hl.trans_le (hu u).1).le hd₂).trans (hu u).2

/-- Equation (4-1) in the paper's time and volume normalization. -/
theorem Path.estimate_4_1 (F : Path hn p φ s Z D X ν z a r) :
    ∃ c C : ℝ, 0 < c ∧ ∀ t ∈ D, ∀ u, Embedding.support (rescale (X t)) u ∈ Icc c C := by
  let H := F.solution.estimates.some
  let R := max 1 (H.M 0)
  have hr : 0 < R := lt_of_lt_of_le one_pos (le_max_left _ _)
  refine ⟨H.a/R,R/H.a,div_pos H.ha hr,?_⟩
  intro t ht u
  rw [F.rescaled t ht]
  apply normalized_bounds H.ha
  intro v
  have hx : z (r t) ∈ z '' Ici 0 := ⟨_,F.time.maps ht,rfl⟩
  refine ⟨H.lower _ hx v,?_⟩
  have hb := H.bound 0 _ hx v.val (H.contains v.prop)
  rw [norm_iteratedFDeriv_zero,extend_dir,Real.norm_eq_abs] at hb
  exact ((le_abs_self _).trans hb).trans (le_max_right _ _)

end UnifiedFlow

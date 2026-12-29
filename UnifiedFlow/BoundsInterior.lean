module
public import UnifiedFlow.BoundsEntropy

@[expose] public section
noncomputable section

open Set Filter Topology MeasureTheory Metric
open scoped RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow
open RadiiFlow.Entropy

namespace UnifiedFlow
namespace Bounds

variable {n : ℕ} {p a b : ℝ} {K : ConvexBody (Ambient n)} {s φ : Profile n}

private def kernel (r : ℝ) (v u : Sphere n) : ℝ :=
  ((r + dist u v) ^ (n+1))⁻¹

private theorem kernel_cont {r : ℝ} (hr : 0 < r) (v : Sphere n) :
    Continuous (kernel r v) := by
  have hc : Continuous (fun u : Sphere n => r + dist u v) :=
    continuous_const.add (continuous_id.dist continuous_const)
  exact (hc.pow (n+1)).inv₀ (fun u => pow_ne_zero _ (by positivity : r + dist u v ≠ 0))

private def step (n : ℕ) :=
  ((n:ℝ)+1) * (1/16 : ℝ)^(n+1) * volume.real (ball (0 : Ambient n) 1)

private theorem step_pos (n : ℕ) : 0 < step n := by
  have hp : 0 < volume.real (ball (0 : Ambient n) 1) :=
    ENNReal.toReal_pos (measure_ball_pos _ _ zero_lt_one).ne' measure_ball_lt_top.ne
  unfold step
  positivity

private theorem cap_estimate {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) (v : Sphere n) :
    step n ≤ (dω n).real (ball v (r/4)) * (r^(n+1))⁻¹ := by
  have hb := (volume : Measure (Ambient n)).toSphereBallBound_mul_measureReal_unitBall_le_toSphere_ball
    (by positivity : 0 < r/4) v
  have h : (Measure.toSphereBallBound (n+1) (r/4) : ℝ) =
      ((n:ℝ)+1) * (r/16)^(n+1) := by
    unfold Measure.toSphereBallBound
    rw [ite_eq_left ⟨by omega,by positivity⟩]
    push_cast
    rw [Real.coe_toNNReal _ (by positivity), min_eq_left (by linarith : r/4 ≤ 2)]
    ring_nf
  rw [finrank_euclideanSpace_fin,h] at hb
  apply le_trans _ (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ (r^(n+1))⁻¹))
  unfold step
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity),show r/16 = (1/16)*r by ring,mul_pow]
  exact le_of_eq (by ring)

private theorem kernel_step {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) (v : Sphere n) :
    step n + (∫ u, kernel r v u ∂dω n) ≤ ∫ u, kernel (r/4) v u ∂dω n := by
  let B := ball v (r/4)
  have hh : Integrable (B.indicator (fun _ => (r^(n+1))⁻¹)) (dω n) :=
    (integrable_const _).indicator measurableSet_ball
  apply le_trans (add_le_add_left (cap_estimate hr hr₁ v) _)
  rw [← smul_eq_mul,← setIntegral_const,← integral_indicator measurableSet_ball,
    ← integral_add hh (int_of_cont (kernel_cont hr v))]
  refine integral_mono (hh.add (int_of_cont (kernel_cont hr v)))
    (int_of_cont (kernel_cont (by positivity) v)) fun u => ?_
  dsimp only [kernel]
  by_cases hu : u ∈ B
  · rw [indicator_of_mem hu]
    have h₁ : ((r + dist u v) ^ (n+1))⁻¹ ≤ (r^(n+1))⁻¹ := by
      gcongr
      exact le_add_of_nonneg_right dist_nonneg
    have h₂ : (r/4 + dist u v) ^ (n+1) ≤ (r/2)^(n+1) := by
      gcongr
      linarith [mem_ball.mp hu]
    apply le_trans (add_le_add_right h₁ _)
    rw [← two_mul,← div_eq_mul_inv,← one_div ((r / 4 + dist u v) ^ (n+1)),
      div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    apply le_trans (mul_le_mul_of_nonneg_left h₂ zero_le_two)
    rw [div_pow,← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm]
    exact mul_le_mul_of_nonneg_left (le_self_pow₀ (by norm_num) (by omega)) (by positivity)
  · rw [indicator_of_notMem hu,zero_add]
    gcongr
    linarith

/-- At the borderline exponent the integral gains a positive constant on
each change of scale. This also handles p = −n in Theorem 2. -/
private theorem kernel_unbounded (n : ℕ) (C : ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∀ v : Sphere n, C < ∫ u, kernel r v u ∂dω n := by
  obtain ⟨m,hm⟩ := exists_nat_gt (C / step n)
  have h (k : ℕ) : ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧
      ∀ v : Sphere n, k * step n ≤ ∫ u, kernel r v u ∂dω n := by
    induction k with
    | zero =>
      refine ⟨1,one_pos,le_rfl,fun v => ?_⟩
      rw [Nat.cast_zero,zero_mul]
      exact integral_nonneg (fun _ => by unfold kernel; positivity)
    | succ k ih =>
      obtain ⟨r,hr,hr₁,hv⟩ := ih
      refine ⟨r/4,by positivity,by linarith,fun v => ?_⟩
      rw [Nat.cast_succ,add_mul,one_mul,add_comm]
      exact (add_le_add_right (hv v) _).trans (kernel_step hr hr₁ v)
  obtain ⟨r,hr,_,hv⟩ := h m
  exact ⟨r,hr,fun v => ((div_lt_iff₀ (step_pos n)).mp hm).trans_le (hv v)⟩


/-- A common Lipschitz bound and a bound on the integral of the negative
ambient-dimensional power give a common positive lower bound. -/
theorem inverse_lower (n : ℕ) {R : ℝ} (hR : 0 < R) (C : ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∀ s : Profile n, Continuous s → (∀ u, 0 < s u) →
      (∀ u v, s u - s v ≤ R * dist u v) →
      (∫ u, s u ^ (-((n:ℝ)+1)) ∂dω n) ≤ C → ∀ u, r ≤ s u := by
  obtain ⟨r,hr,h⟩ := kernel_unbounded n (R^(n+1) * C)
  refine ⟨R*r,mul_pos hR hr,?_⟩
  intro s hc hp hs hC v
  by_contra! hsmall
  have hi : Integrable (fun u => s u ^ (-((n:ℝ)+1))) (dω n) :=
    int_of_cont (hc.rpow_const (fun u => Or.inl (hp u).ne'))
  apply (h v).not_ge
  apply le_trans _ (mul_le_mul_of_nonneg_left hC (pow_nonneg hR.le (n+1)))
  rw [← integral_const_mul]
  refine integral_mono (int_of_cont (kernel_cont hr v)) (hi.const_mul _) (fun u => ?_)
  dsimp only [kernel]
  rw [Real.rpow_neg (hp u).le,← Nat.cast_succ (R := ℝ),Real.rpow_natCast,
    ← div_eq_mul_inv,← one_div,div_le_div_iff₀ (by positivity) (pow_pos (hp u) _),one_mul,
    ← mul_pow]
  exact pow_le_pow_left₀ (hp u).le (by linarith [hs u v]) _

theorem supp_lip {R : ℝ} (hR : 0 < R) (hs : Support.IsSupport K s) (h : ∀ u, s u ≤ R)
    (u v : Sphere n) : s u - s v ≤ R * dist u v := by
  obtain ⟨x,hx,hxu⟩ := (hs u).1
  have hb := mem_closedBall_zero_iff.mp (hs.subset_ball hR.le h hx)
  calc
    _ ≤ ⟪x,u.val⟫ - ⟪x,v.val⟫ := sub_le_sub hxu.ge (hs.inner_le hx v)
    _ = ⟪x,u.val - v.val⟫ := (inner_sub_right _ _ _).symm
    _ ≤ ‖x‖ * ‖u.val - v.val‖ := real_inner_le_norm _ _
    _ ≤ _ := by
      rw [Subtype.dist_eq, dist_eq_norm_sub]
      exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)

theorem width_lower {R : ℝ} (hR : 0 < R) (ha : 0 < a) (n : ℕ) :
    ∃ b : ℝ, 0 < b ∧ ∀ (K : ConvexBody (Ambient n)) (s : Profile n),
      (0 : Ambient n) ∈ interior (K : Set (Ambient n)) → a ≤ volume.real (K : Set (Ambient n)) →
      Support.IsSupport K s → (∀ u, 0 < s u) → (∀ u, s u ≤ R) →
      ∀ u, b ≤ Support.width s u := by
  obtain ⟨b,hb,h⟩ := inverse_lower n (by positivity : 0 < 2*R) (polarBound n a)
  refine ⟨b,hb,?_⟩
  intro K s hK hv hs hs₀ hr
  refine h _ (width_cont (hs.continuous K.isCompact)) (width_pos hs₀) ?_
    (width_polar_bound ha hv hK hs)
  intro u v
  have h₁ := supp_lip hR hs hr u v
  have h₂ := supp_lip hR hs hr (-u) (-v)
  rw [Subtype.dist_eq,coe_neg_sphere,coe_neg_sphere,dist_neg_neg,← Subtype.dist_eq] at h₂
  unfold Support.width
  linarith


/-- In the range of Theorem 2 the exponent p−1 in the moment condition
is at most −(n+1). The width estimate therefore prevents contact with the origin. -/
theorem weighted_center_lower {R : ℝ} (hR : 0 < R) (hb : 0 < b) (hp : p ≤ -(n:ℝ))
    (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u) :
    ∃ r : ℝ, 0 < r ∧ ∀ K s, Slice p a φ K s → (∀ u, s u ≤ R) →
      (∀ u, b ≤ Support.width s u) → ∀ u, r ≤ s u := by
  let : Nonempty (Sphere n) := directions_nonempty n
  obtain ⟨y,_,hy⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hφ.continuousOn
  let q := -((n:ℝ)+1) - (p-1)
  have hq : 0 ≤ q := by unfold q; linarith
  let C := (R^q * φ y) / b
  have hc : 0 < C := div_pos (mul_pos (Real.rpow_pos_of_pos hR _) (hφ₀ _)) hb
  obtain ⟨r,hr,h⟩ := inverse_lower n hR (C * (((n:ℝ)+2) * mass (dω n) φ))
  refine ⟨r,hr,?_⟩
  intro K s H hu hw
  refine h s H.cont H.pos (supp_lip hR H.supp hu) ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left (H.bound hφ hφ₀) hc.le)
  rw [← integral_const_mul]
  refine integral_mono (int_of_cont (H.cont.rpow_const (fun u => Or.inl (H.pos u).ne')))
    ((width_int hφ hφ₀ H.cont H.pos p).const_mul _) fun u => ?_
  have hu₀ := H.pos u
  have huφ := hφ₀ u
  have hy₀ := hφ₀ y
  have hw₀ := width_pos H.pos u
  dsimp only [C]
  rw [show -((n:ℝ)+1) = q + (p-1) by unfold q; ring,Real.rpow_add hu₀]
  calc
    _ ≤ R^q * s u ^ (p-1) := by gcongr; exact hu _
    _ = R^q * φ u / b * (b * (s u ^ (p-1) / φ u)) := by field_simp
    _ ≤ _ := by gcongr; exact hy (mem_univ _); exact hw _

end Bounds
end UnifiedFlow

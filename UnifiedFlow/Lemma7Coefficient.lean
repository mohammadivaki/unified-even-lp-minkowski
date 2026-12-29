module

public import UnifiedFlow.Lemma7Contact

/-! # Bounds for the coefficient in the equation of the polar support -/

@[expose] public section
noncomputable section

open Set Metric Real ConvexBody Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open RadiiFlow

namespace UnifiedFlow.Polar

variable {n : ℕ} {D : Set ℝ} {t p : ℝ} {φ : Profile n}

namespace Body

theorem h_le_X (A : Body n) (u : Directions n) : A.h u ≤ ‖A.X u‖ := by
  rw [← A.X_normal u]
  exact (real_inner_le_norm _ _).trans_eq (by simp)

theorem X_le_h (A : Body n) (u : Directions n) : ‖A.X u‖ ≤ A.h (A.dir u) := by
  have he : ⟪A.X u,(A.dir u).val⟫ = ‖A.X u‖ := by
    rw [A.dir_eq,real_inner_smul_right,real_inner_self_eq_norm_sq,sq,
      inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr (A.X_ne_zero u))]
  rw [← he]
  exact inner_gradient_le_of_subadd (isC2Plus_iff.mp A.smooth.isC2Plus).1
    (fun x _ hx => A.K.innerSupportFun_smul_of_nonneg x hx)
    A.K.innerSupportFun_add_le (norm_ne_zero_iff.mp (by simp)) _

theorem polar_bounds (A : Body n) {a b : ℝ} (ha : 0 < a) (hh : ∀ u, A.h u ∈ Icc a b)
    (u : Directions n) :
    b⁻¹ ≤ A.dual.h u ∧ A.dual.h u ≤ ‖A.dual.X u‖ ∧ ‖A.dual.X u‖ ≤ a⁻¹ := by
  refine ⟨?_,A.dual.h_le_X u,?_⟩
  · have hi := A.h_dir (A.dual.dir u)
    rw [A.dir_dual'] at hi
    rw [hi]
    exact inv_anti₀ (norm_pos_iff.mpr (A.X_ne_zero _)) ((A.X_le_h _).trans (hh _).2)
  · have hx := (hh (A.dual.dir u)).1
    rw [A.h_dir'] at hx
    simpa only [inv_inv] using (inv_anti₀ ha hx)

end Body

variable {a b c L U : ℝ} {f : Ambient n → ℝ}

/-- The factor ψ* divided by (h* − c) written as a function of (X*,h*). -/
def coefficient (p : ℝ) (f : Ambient n → ℝ) (c : ℝ) (z : Ambient n × ℝ) :=
  f (‖z.1‖⁻¹ • z.1) * ‖z.1‖^((n:ℝ)+1+p) / z.2^(n+1) / (z.2-c)

def band (n : ℕ) (L U : ℝ) :=
  (Metric.closedBall (0 : Ambient n) U ∩ {x | L ≤ ‖x‖}) ×ˢ Icc L U

theorem band_compact : IsCompact (band n L U) :=
  ((isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const continuous_id.norm)).prod isCompact_Icc

theorem coeff_regular (hs : Newton.Smooth f) (hp : ∀ u : Sphere n, 0 < f u.val)
    (hL : 0 < L) (hc : c < L) {z : Ambient n × ℝ} (hz : z ∈ band n L U) :
    0 < coefficient p f c z ∧ ContDiffAt ℝ ∞ (coefficient p f c) z := by
  have hx : 0 < ‖z.1‖ := hL.trans_le hz.1.2
  have hy : 0 < z.2 := hL.trans_le hz.2.1
  have hc' : 0 < z.2 - c := sub_pos.mpr (hc.trans_le hz.2.1)
  let v : Directions n := ⟨‖z.1‖⁻¹ • z.1,by simp [norm_smul,hx.ne']⟩
  refine ⟨div_pos (div_pos (mul_pos (hp v) (Real.rpow_pos_of_pos hx _)) (pow_pos hy _)) hc',?_⟩
  have hn : ContDiffAt ℝ ∞ (fun w : Ambient n × ℝ => ‖w.1‖) z :=
    contDiffAt_fst.norm ℝ (norm_pos_iff.mp hx)
  have he : ContDiffAt ℝ ∞ (fun w : Ambient n × ℝ => ‖w.1‖⁻¹ • w.1) z := by
    exact (hn.inv hx.ne').smul contDiffAt_fst
  have hf : ContDiffAt ℝ ∞ (fun w : Ambient n × ℝ => f (‖w.1‖⁻¹ • w.1)) z :=
    (hs v).comp (f := fun w => ‖w.1‖⁻¹ • w.1) z he
  exact ((hf.mul (hn.rpow_const_of_ne hx.ne')).div (contDiffAt_snd.pow _)
    (pow_ne_zero _ hy.ne')).div (contDiffAt_snd.sub contDiffAt_const) hc'.ne'

/-- The upper bounds are uniform over all bodies whose polar supports
are between L and U. -/
theorem coefficient_bounds (p : ℝ) (hs : Newton.Smooth f) (hp : ∀ u : Sphere n, 0 < f u.val)
    (hL : 0 < L) (hc : c < L) :
    ∃ B > 0, ∀ z ∈ band n L U, 0 < coefficient p f c z ∧ coefficient p f c z ≤ B ∧
      ‖fderiv ℝ (coefficient p f c) z‖ ≤ B * coefficient p f c z := by
  let g := coefficient p f c
  have h (z) (hz : z ∈ band n L U) : 0 < g z ∧ ContDiffAt ℝ ∞ g z :=
    coeff_regular hs hp hL hc hz
  have h₁ : ContinuousOn g (band n L U) := fun z hz => (h z hz).2.continuousAt.continuousWithinAt
  have h₂ : ContinuousOn (fun z => ‖fderiv ℝ g z‖ / g z) (band n L U) := fun z hz =>
    ((((h z hz).2.fderiv_right (m:=∞) (by simp)).continuousAt.norm).div
      (h z hz).2.continuousAt (h z hz).1.ne').continuousWithinAt
  obtain ⟨M,hM⟩ := band_compact.exists_bound_of_continuousOn h₁
  obtain ⟨N,hN⟩ := band_compact.exists_bound_of_continuousOn h₂
  refine ⟨max 1 (max M N), lt_of_lt_of_le one_pos (le_max_left ..),fun z hz =>
    ⟨(h z hz).1,?_,?_⟩⟩
  · exact (le_abs_self (g z)).trans <| (hM z hz).trans <|
      (le_max_left ..).trans (le_max_right ..)
  · apply (div_le_iff₀ (h z hz).1).mp
    exact (le_abs_self _).trans <| (hN z hz).trans <|
      (le_max_right ..).trans (le_max_right ..)

namespace Family
variable (P : Family n D)

def pair (s : ℝ) (u : Directions n) := ((P.B s).dual.X u,P.star s u)

theorem pair_mem (ha : 0 < a) (hh : ∀ u, P.h t u ∈ Icc a b) (u : Directions n) :
    P.pair t u ∈ band n b⁻¹ a⁻¹ := by
  obtain ⟨h₁,h₂,h₃⟩ := (P.B t).polar_bounds ha hh u
  exact ⟨⟨by rw [Metric.mem_closedBall,dist_zero_right]; exact h₃,h₁.trans h₂⟩,h₁,h₂.trans h₃⟩

theorem theta_eq (s : ℝ) (u : Directions n) :
    P.Θ p (fun v => f v.val) c s u = coefficient p f c (P.pair s u) / P.density s u := by
  rw [Θ,Body.psi_eq,Body.dir_eq]
  unfold coefficient pair star
  exact div_right_comm _ _ _

theorem pair_time (hf : ExpandsOn n p φ D P.h P.S) (ht : t ∈ interior D)
    (hc : ∀ v, c < P.star t v) {u : Directions n}
    (hm : ∀ v, P.Θ p φ c t v ≤ P.Θ p φ c t u) :
    HasDerivAt (fun s => P.pair s u)
      (-P.Θ p φ c t u • (P.pair t u - c • (u.val,1))) t := by
  have hX := P.X_time ht u
  have hb := Space.has_dt (g := P.b) ((P.smooth_b ht u).differentiableAt (by simp))
  change HasDerivAt (fun s => P.star s u) (P.w t u.val) t at hb
  rw [(P.contact hf ht hc hm).1] at hX
  rw [P.velocity hf ht u (hc u)] at hb
  refine (hX.prodMk hb).congr_deriv ?_
  exact Prod.ext rfl (by simp [pair])

end Family
end UnifiedFlow.Polar

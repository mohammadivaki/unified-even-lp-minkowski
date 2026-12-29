module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # The squeeze in the first variation of the image volume

Write v(s) for the volume, r(s) for V₁(J(s),J(t)) and l(s) for
V₁(J(t),J(s)). The two Minkowski inequalities give upper and lower
bounds for v(s)−v(t) with the same first variation. Factoring the
differences of powers avoids any differentiability assumption on v.
-/

@[expose] public section
noncomputable section

open Set Filter Topology

namespace UnifiedFlow.Image

variable {n : ℕ} {a t : ℝ} {v r l : ℝ → ℝ}

private def P (m : ℕ) (x y : ℝ) : ℝ :=
  ∑ i ∈ Finset.range m, x ^ i * y ^ (m-1-i)

private theorem P_mul (m : ℕ) (x y : ℝ) : P m x y * (x-y) = x ^ m - y ^ m :=
  geom_sum₂_mul x y m

private theorem P_tends (m : ℕ) {x y : ℝ → ℝ}
    (hx : Tendsto x (𝓝 t) (𝓝 a)) (hy : Tendsto y (𝓝 t) (𝓝 a)) :
    Tendsto (fun s => P m (x s) (y s)) (𝓝 t) (𝓝 ((m:ℝ) * a ^ (m-1))) := by
  rw [← geom_sum₂_self]
  exact tendsto_finsetSum _ (fun i _ => (hx.pow i).mul (hy.pow (m-1-i)))

private theorem sandwich (hL : Tendsto (fun s => l s / (s-t)) (𝓝[≠] t) (𝓝 a))
    (hR : Tendsto (fun s => r s / (s-t)) (𝓝[≠] t) (𝓝 a))
    (h : ∀ᶠ s in 𝓝 t, l s ≤ v s ∧ v s ≤ r s) :
    Tendsto (fun s => v s / (s-t)) (𝓝[≠] t) (𝓝 a) := by
  have hboth : ∀ᶠ s in 𝓝[≠] t,
      min (l s / (s-t)) (r s / (s-t)) ≤ v s / (s-t) ∧
        v s / (s-t) ≤ max (l s / (s-t)) (r s / (s-t)) := by
    filter_upwards [h.filter_mono nhdsWithin_le_nhds] with s hs
    simp only [div_eq_mul_inv]
    rcases le_total 0 (s-t)⁻¹ with h₀|h₀
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right hs.1 h₀),
        (mul_le_mul_of_nonneg_right hs.2 h₀).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right hs.2 h₀),
        (mul_le_mul_of_nonpos_right hs.1 h₀).trans (le_max_left _ _)⟩
  have hl := hL.min hR
  have hr := hL.max hR
  rw [min_self] at hl
  rw [max_self] at hr
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hr (hboth.mono fun _ hs => hs.1)
    (hboth.mono fun _ hs => hs.2)

private theorem quotient (hn : 0 < n) (hv : ContinuousAt v t) (h0 : 0 < v t)
    {x y z w : ℝ → ℝ} (hx : Tendsto x (𝓝 t) (𝓝 (v t))) (hy : Tendsto y (𝓝 t) (𝓝 (v t)))
    (hz : Tendsto z (𝓝 t) (𝓝 (v t)))
    (hd : Tendsto (fun s => w s / (s-t)) (𝓝[≠] t) (𝓝 (a/((n:ℝ)+1)))) :
    Tendsto (fun s => (P (n+1) (x s) (y s) * w s / (z s * P n (v s) (v t))) / (s-t))
      (𝓝[≠] t) (𝓝 (a/n)) := by
  have h₁ := P_tends (n+1) hx hy
  have h₂ := hz.mul (P_tends n hv tendsto_const_nhds)
  have he : v t * ((n:ℝ) * v t ^ (n-1)) = (n:ℝ) * v t ^ n := by
    rw [mul_left_comm,← pow_succ',Nat.sub_add_cancel hn]
  rw [he] at h₂
  rw [Nat.cast_succ,Nat.add_sub_cancel] at h₁
  have h := (h₁.mono_left nhdsWithin_le_nhds |>.mul hd).div
    (h₂.mono_left nhdsWithin_le_nhds) (by positivity)
  have he' : ((n:ℝ)+1) * v t ^ n * (a / ((n:ℝ)+1)) / ((n:ℝ) * v t ^ n) = a/n := by
    field_simp
  rw [he'] at h
  exact h.congr' (Eventually.of_forall fun s => by dsimp only [Pi.div_apply]; ring)

/-- Only the differences of mixed volumes with the same second body
need to have convergent difference quotients. -/
theorem squeeze_volume (hn : 0 < n) (hv : ContinuousAt v t) (h0 : 0 < v t)
    (hr : Tendsto r (𝓝 t) (𝓝 (v t))) (hl : Tendsto l (𝓝 t) (𝓝 (v t)))
    (hR : ∀ s, v s ^ n * v t ≤ r s ^ (n+1)) (hL : ∀ s, v t ^ n * v s ≤ l s ^ (n+1))
    (dR : Tendsto (fun s => (r s - v t) / (s-t)) (𝓝[≠] t) (𝓝 (a/((n:ℝ)+1))))
    (dL : Tendsto (fun s => (v s - l s) / (s-t)) (𝓝[≠] t) (𝓝 (a/((n:ℝ)+1)))) :
    HasDerivAt v (a / n) t := by
  have H := P_tends n hv tendsto_const_nhds
  have hp := H.eventually (lt_mem_nhds (show 0 < (n:ℝ) * v t ^ (n-1) by positivity))
  have hq := hv.eventually (lt_mem_nhds h0)
  rw [hasDerivAt_iff_tendsto_slope]
  rw [show slope v t = fun s => (v s - v t) / (s-t) from funext (slope_def_field v t)]
  apply sandwich (quotient hn hv h0 hv hl hv dL)
    (quotient hn hv h0 hr tendsto_const_nhds tendsto_const_nhds dR)
  filter_upwards [hp,hq] with s hs hvs
  constructor
  · rw [div_le_iff₀ (mul_pos hvs hs),mul_comm (v s - v t),mul_assoc,P_mul,P_mul]
    rw [pow_succ]
    linarith only [hL s]
  · rw [le_div_iff₀ (mul_pos h0 hs),mul_comm (v s - v t),mul_assoc,P_mul,P_mul]
    rw [pow_succ (v t)]
    linarith only [hR s]

end UnifiedFlow.Image

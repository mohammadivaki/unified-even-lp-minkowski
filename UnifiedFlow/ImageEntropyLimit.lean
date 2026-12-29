module

public import UnifiedFlow.ImageFunctional
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Algebra.Order.Field

/-! # The common limit of A and B in §8.1 -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace UnifiedFlow.Image
variable {n : ℕ} {p M V W : ℝ} {v w m q : ℝ → ℝ}
set_option maxHeartbeats 850000

/-- A monotone functional is determined at infinity by any converging
subsequence with times tending to infinity. -/
theorem cofinal {f : ℝ → ℝ} {b : ℝ} {s : ℕ → ℝ}
    (hm : MonotoneOn f (Ioi 0)) (hs : ∀ i, 0 < s i)
    (ht : Tendsto s atTop atTop) (hf : Tendsto (f ∘ s) atTop (𝓝 b)) :
    (∀ x, 0 < x → f x ≤ b) ∧ Tendsto f atTop (𝓝 b) := by
  have hb (x) (hx : 0 < x) : f x ≤ b :=
    ge_of_tendsto hf ((ht.eventually (eventually_ge_atTop x)).mono
      (fun i hi => hm hx (hs i) hi))
  refine ⟨hb,tendsto_order.2 ⟨fun a ha => ?_,fun c hc => ?_⟩⟩
  · obtain ⟨i,hi⟩ := (hf.eventually (lt_mem_nhds ha)).exists
    filter_upwards [eventually_ge_atTop (s i)] with t h
    exact hi.trans_le (hm (hs i) ((hs i).trans_le h) h)
  · filter_upwards [eventually_gt_atTop 0] with t h
    exact (hb t h).trans_lt hc

theorem limit_A {ι : Type*} {l : Filter ι} {f : ι → ℝ} (n : ℕ) (p M : ℝ)
    (hf : Tendsto f l (𝓝 V)) :
    Tendsto (fun i => A n p M (f i)) l (𝓝 (A n p M V)) :=
  hf.mul_const _

theorem limit_logB {ι : Type*} {l : Filter ι} {f g : ι → ℝ}
    (n : ℕ) (p : ℝ) (hm : 0 < M) (hv : 0 < V) (hw : 0 < W)
    (hf : Tendsto f l (𝓝 V)) (hg : Tendsto g l (𝓝 W)) :
    Tendsto (fun i => logB n p M (f i) (g i)) l (𝓝 (logB n p M V W)) :=
  (((limit_A n p M hf).mul ((hf.div hg hw.ne').pow n)).log
    (B_pos n p hm hv hw).ne').div_const _

/-- Equation (8.1). On a subsequence where the limiting body is its
curvature image the two entropies have the same limit. Their monotonicity
then determines the volume ratio on the whole trajectory. -/
theorem eq_8_1 (n : ℕ) (hp : p ≠ 1) (hm : 0 < M) (hV : 0 < V)
    (hv : ∀ t, 0 < t → 0 < v t) (hw : ∀ t, 0 < t → 0 < w t)
    (ha : MonotoneOn (fun t => A n p M (v t)) (Ioi 0))
    (hb : MonotoneOn (fun t => logB n p M (v t) (w t)) (Ioi 0))
    {s : ℕ → ℝ} (hs : ∀ i, 0 < s i) (ht : Tendsto s atTop atTop)
    (h₁ : Tendsto (v ∘ s) atTop (𝓝 V)) (h₂ : Tendsto (w ∘ s) atTop (𝓝 V)) :
    Tendsto (fun t => A n p M (v t)) atTop (𝓝 (A n p M V)) ∧
    Tendsto (fun t => B n p M (v t) (w t)) atTop (𝓝 (A n p M V)) ∧
    Tendsto (fun t => (w t / v t)^n) atTop (𝓝 1) := by
  have H := (cofinal ha hs ht (limit_A n p M h₁)).2
  have h := (cofinal hb hs ht (limit_logB n p hm hV hV h₁ h₂)).2
  have e : ∀ x y, 0 < x → 0 < y →
      Real.exp (logB n p M x y * (1-p)) = B n p M x y := by
    intro x y hx hy
    rw [logB,div_mul_cancel₀ _ (sub_ne_zero.mpr hp.symm),Real.exp_log (B_pos n p hm hx hy)]
  have he := (h.mul_const (1-p)).rexp
  rw [e V V hV hV,show B n p M V V = A n p M V by rw [B,div_self hV.ne',one_pow,mul_one]] at he
  have hB : Tendsto (fun t => B n p M (v t) (w t)) atTop (𝓝 (A n p M V)) :=
    he.congr' ((eventually_gt_atTop 0).mono fun t ht => e _ _ (hv t ht) (hw t ht))
  refine ⟨H,hB,?_⟩
  have hr := H.div hB (A_pos n p hm hV).ne'
  rw [div_self (A_pos n p hm hV).ne'] at hr
  exact hr.congr' ((eventually_gt_atTop 0).mono
    fun t ht => (ratio_eq n p hm (hv t ht) (hw t ht)).symm)

end UnifiedFlow.Image

module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.Calculus.Deriv.Inv

/-! # The two functionals of Ivaki (2016), Definitions 3.8 and 3.9

The ambient dimension is n+1. In the auxiliary time variable the weighted
moment M is fixed. At p = 0 the weighted logarithmic moment vanishes,
so the factor in A is one. V and W are the volumes of the body and its
curvature image. -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace UnifiedFlow.Image

variable {n : ℕ} {p M V W Z e e' : ℝ}
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 180000

def A (n : ℕ) (p M V : ℝ) : ℝ := V * M ^ (-((n:ℝ)+1) / p)

def B (n : ℕ) (p M V W : ℝ) : ℝ := A n p M V * (V / W) ^ n

def logB (n : ℕ) (p M V W : ℝ) : ℝ := Real.log (B n p M V W) / (1-p)

theorem A_pos (n : ℕ) (p : ℝ) (hm : 0 < M) (hv : 0 < V) :
    0 < A n p M V := mul_pos hv (Real.rpow_pos_of_pos hm _)

theorem B_pos (n : ℕ) (p : ℝ) (hm : 0 < M) (hv : 0 < V) (hw : 0 < W) :
    0 < B n p M V W := mul_pos (A_pos n p hm hv) (pow_pos (div_pos hv hw) _)

theorem ratio_eq (n : ℕ) (p : ℝ) (hm : 0 < M) (hv : 0 < V) (hw : 0 < W) :
    (W / V)^n = A n p M V / B n p M V W := by
  rw [B,show W/V = (V/W)⁻¹ from (inv_div _ _).symm,inv_pow]
  field_simp [(A_pos n p hm hv).ne']

theorem logB_eq (n : ℕ) (p : ℝ) (hm : 0 < M) (hv : 0 < V) (hw : 0 < W) :
    logB n p M V W = (((n:ℝ)+1) * Real.log V + Real.log (M ^ (-((n:ℝ)+1) / p)) -
      (n:ℝ) * Real.log W) / (1-p) := by
  rw [logB,B,Real.log_mul (A_pos n p hm hv).ne' (pow_pos (div_pos hv hw) _).ne',
    A,Real.log_mul hv.ne' (Real.rpow_pos_of_pos hm _).ne',Real.log_pow,Real.log_div hv.ne' hw.ne']
  ring

/-- Equation (5.1) in the time variable for the fixed moment.
The term involving the derivative of the multiplier cancels. -/
theorem eq_5_1 {v w : ℝ → ℝ} {t : ℝ}
    (hn : 0 < n) (hp : p ≠ 1) (hm : 0 < M) (he : 0 < e)
    (hv : 0 < v t) (hw : 0 < w t)
    (hdv : HasDerivAt v (e' / e * v t) t)
    (hdw : HasDerivAt w ((((n:ℝ)+1) / n) *
      (e' / e * w t + (p-1)*e*(Z - w t))) t) :
    HasDerivAt (fun s => logB n p M (v s) (w s))
      (((n:ℝ)+1) * e * (Z / w t - 1)) t := by
  have H := ((((hdv.log hv.ne').const_mul ((n:ℝ)+1)).add_const
    (Real.log (M ^ (-((n:ℝ)+1) / p)))).sub ((hdw.log hw.ne').const_mul (n:ℝ))).div_const (1-p)
  refine (H.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [hdv.continuousAt.eventually (lt_mem_nhds hv),
      hdw.continuousAt.eventually (lt_mem_nhds hw)] with s h₁ h₂
    exact logB_eq n p hm h₁ h₂
  · have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    have hp' : 1 - p ≠ 0 := sub_ne_zero.mpr hp.symm
    field_simp
    ring

/-- The lower bound (7.1) would force log B / (1-p) to be unbounded.
Here d is a positive lower bound for (n+1) times the multiplier.
This is the fixed-moment form of the divergence in Lemma 7.7. -/
theorem eq_7_1 {b r q : ℝ → ℝ} {d : ℝ}
    (hd : 0 < d) (hq : ∀ t, 0 < t → d ≤ q t)
    (h : ∀ t, 0 < t → HasDerivAt b (q t * (r t - 1)) t)
    {ε x : ℝ} (hε : 0 < ε) (hx : 0 < x)
    (hr : ∀ t, x ≤ t → 1 + ε ≤ r t) {s : ℝ} (hs : x < s) :
    d * ε * (s-x) ≤ b s - b x := by
  obtain ⟨t,ht,he⟩ := exists_deriv_eq_slope b hs
    (fun u hu => (h u (hx.trans_le hu.1)).continuousAt.continuousWithinAt)
    (fun u hu => (h u (hx.trans hu.1)).differentiableAt.differentiableWithinAt)
  rw [(h t (hx.trans ht.1)).deriv] at he
  refine (le_div_iff₀ (sub_pos.mpr hs)).mp (le_trans ?_ he.le)
  exact mul_le_mul (hq t (hx.trans ht.1)) (by linarith [hr t ht.1.le]) hε.le
    (hd.le.trans (hq t (hx.trans ht.1)))

/-- Lemma 7.8. The ratio is V₁(K,ΛK) / V(ΛK). -/
theorem lemma_7_8 {b r q : ℝ → ℝ} {d C : ℝ}
    (hd : 0 < d) (hq : ∀ t, 0 < t → d ≤ q t)
    (h : ∀ t, 0 < t → HasDerivAt b (q t * (r t - 1)) t)
    (hr : ∀ t, 0 < t → 1 ≤ r t) (hb : ∀ t, 0 < t → b t ≤ C) :
    ∃ t : ℕ → ℝ, (∀ i, 0 < t i) ∧ Tendsto t atTop atTop ∧
      Tendsto (r ∘ t) atTop (𝓝 1) := by
  have hex (i : ℕ) : ∃ t, (i:ℝ)+1 ≤ t ∧ r t < 1 + 1/((i:ℝ)+1) := by
    by_contra! hbad
    let x := (i:ℝ)+1
    have hx : 0 < x := by unfold x; positivity
    have he : 0 < d * (1/x) := by positivity
    let s := x + ((C - b x + 1) / (d * (1/x)))
    have hh := hb x hx
    have hs : x < s := lt_add_of_pos_right _ (div_pos (by linarith) he)
    have hbound := eq_7_1 hd hq h (one_div_pos.mpr hx) hx hbad hs
    rw [show s-x = (C - b x + 1)/(d * (1/x)) by unfold s; ring,
      mul_div_cancel₀ _ he.ne'] at hbound
    linarith [hb s (hx.trans hs)]
  choose t ht hl using hex
  have ht₀ (i : ℕ) : 0 < t i := lt_of_lt_of_le (by positivity) (ht i)
  refine ⟨t,ht₀,tendsto_atTop_mono (fun i => (le_add_of_nonneg_right one_pos.le).trans (ht i))
    tendsto_natCast_atTop_atTop,?_⟩
  have hu : Tendsto (fun i : ℕ => 1 + 1/((i:ℝ)+1)) atTop (𝓝 1) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_add 1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun i => hr _ (ht₀ i)) (fun i => (hl i).le)

end UnifiedFlow.Image

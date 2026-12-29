module

public import RadiiFlow.Entropy

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open RadiiFlow.Entropy

namespace UnifiedFlow.WeakEntropy
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [CompactSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {φ h σ : X → ℝ} {a p : ℝ}
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 180000

/-- Weighted Cauchy–Schwarz with a uniform bound for the test function.
Complete the square before integrating. -/
theorem weighted_cauchy {w f r : X → ℝ} {B : ℝ} (hw : Continuous w)
    (hp : ∀ x, 0 ≤ w x) (hi : 0 < ∫ x, w x ∂μ) (hf : Continuous f)
    (hr : Continuous r) (hB : 0 < B) (h : ∀ x, |f x| ≤ B) :
    (∫ x, w x * f x * r x ∂μ)^2 ≤
      B^2 * ((∫ x, w x ∂μ) * ∫ x, w x * r x ^ 2 ∂μ) := by
  let U := B^2 * ∫ x, w x ∂μ
  let L := ∫ x, w x * f x * r x ∂μ
  have hu : 0 < U := by unfold U; positivity
  have hc : ∀ x, 2 * U * L * (w x * f x * r x) ≤
      U^2 * (w x * r x^2) + L^2 * B^2 * w x := by
    intro x
    have hg : f x ^ 2 ≤ B^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (h x) 2
    have h₁ := mul_nonneg (hp x) (sq_nonneg (U * r x - L * f x))
    have h₂ := mul_nonneg (mul_nonneg (sq_nonneg L) (hp x)) (sub_nonneg.mpr hg)
    linarith only [h₁,h₂]
  have h₁ : Integrable (fun x => w x * f x * r x) μ := int_of_cont ((hw.mul hf).mul hr)
  have h₂ : Integrable (fun x => w x * r x ^ 2) μ := int_of_cont (hw.mul (hr.pow 2))
  have h₃ : Integrable w μ := int_of_cont hw
  have he := integral_mono (h₁.const_mul (2*U*L))
    ((h₂.const_mul (U^2)).add (h₃.const_mul (L^2 * B^2))) hc
  simp only [Pi.add_apply] at he
  rw [integral_add (h₂.const_mul _) (h₃.const_mul _),integral_const_mul,
    integral_const_mul,integral_const_mul] at he
  change 2*U*L * L ≤ _ at he
  rw [mul_assoc (L^2) (B^2)] at he
  change 2*U*L * L ≤ _ + L^2 * U at he
  rw [← mul_assoc]
  apply (mul_le_mul_iff_right₀ hu).mp
  change U * L^2 ≤ U * (U * _)
  linarith only [he]

/-- At each time, the square of the residual against any continuous test
function is bounded by the entropy gap and the error in the multiplier.
There is no bound on a derivative of the support function in this estimate. -/
theorem residual_sq (hφ : Continuous φ) (hφ₀ : ∀ x, 0 < φ x)
    (hh : Continuous h) (ha : 0 < a) (hh₀ : ∀ x, a ≤ h x) (hσ : Continuous σ)
    (hm : moment μ φ p h = mass μ φ) (hi : 0 < mass μ φ)
    (f : C(X,ℝ)) (c : ℝ) :
    ((∫ x, f x * σ x ∂μ) - ∫ x, f x * (c * h x ^ (p-1) / φ x) ∂μ)^2 ≤
      (1 + ‖f‖ / a)^2 * (gap μ φ p h σ + (mixed μ h σ - c * mass μ φ)^2) := by
  have hp (x) := ha.trans_le (hh₀ x)
  let w := fun x => h x ^ p / φ x
  let F := fun x => f x / h x
  let R := fun x => φ x * h x ^ (1-p) * σ x - c
  have wc : Continuous w := weight_cont hφ hφ₀ hh hp p
  have fc : Continuous F := f.continuous.div hh (fun x => (hp x).ne')
  have rc : Continuous R :=
    ((hφ.mul (hh.rpow_const (fun x => Or.inl (hp x).ne'))).mul hσ).sub continuous_const
  have hw (x) : 0 ≤ w x := div_nonneg (Real.rpow_nonneg (hp x).le _) (hφ₀ x).le
  have iw : 0 < ∫ x, w x ∂μ := hi.trans_eq hm.symm
  have hf (x) : |F x| ≤ 1 + ‖f‖ / a := by
    rw [show F x = f x / h x from rfl,abs_div,abs_of_pos (hp x)]
    exact (div_le_div₀ (norm_nonneg _) (by simpa using f.norm_coe_le_norm x) ha
      (hh₀ x)).trans (le_add_of_nonneg_left zero_le_one)
  have h₁ := weighted_cauchy wc hw iw fc rc (by positivity : 0 < 1 + ‖f‖ / a) hf
  have h₂ : (∫ x, w x * F x * R x ∂μ) =
      (∫ x, f x * σ x ∂μ) - ∫ x, f x * (c * h x ^ (p-1) / φ x) ∂μ := by
    have hc : Continuous (fun x => f x * (c * h x ^ (p-1) / φ x)) :=
      f.continuous.mul ((continuous_const.mul
        (hh.rpow_const (fun x => Or.inl (hp x).ne'))).div hφ (fun x => (hφ₀ x).ne'))
    rw [← integral_sub (int_of_cont (f.continuous.fun_mul hσ)) (int_of_cont hc)]
    apply integral_congr_ae
    filter_upwards with x
    unfold w F R
    rw [Real.rpow_sub (hp x) p,Real.rpow_sub (hp x) 1,Real.rpow_one]
    have hx := Real.rpow_pos_of_pos (hp x) p
    field_simp [(hp x).ne',(hφ₀ x).ne']
  have h₃ : (∫ x, w x ∂μ) * (∫ x, w x * R x ^ 2 ∂μ) =
      gap μ φ p h σ + (mixed μ h σ - c * mass μ φ)^2 := by
    change moment μ φ p h * _ = _
    rw [show (∫ x, w x * R x ^ 2 ∂μ) = _ from
      square_integral hφ hφ₀ hh hp hσ p c, gap,hm]
    ring
  rwa [h₂,h₃] at h₁

end UnifiedFlow.WeakEntropy

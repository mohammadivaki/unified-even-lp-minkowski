module

public import UnifiedFlow.Lemma7Coefficient
import Mathlib.Analysis.MeanInequalities

/-! # The differential inequality (3-5) in Lemma 7 -/

@[expose] public section
noncomputable section

open Set Metric Real ConvexBody Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open RadiiFlow

namespace UnifiedFlow.Polar

variable {n : ℕ} {D : Set ℝ} {t p : ℝ} {φ : Profile n}

variable {a b c U B A d θ : ℝ} {f : Ambient n → ℝ}

/-- The arithmetic-geometric mean inequality for the principal
curvatures of the polar body. -/
theorem mean_curvature (hn : 0 < n) {r : Fin n → ℝ} (hr : ∀ i, 0 < r i)
    (he : ∏ i, r i = d) (hd : 0 < d) (hB : 0 < B) (hA : A ≤ B)
    (hθ : θ = A / d) (hθ₀ : 0 < θ) :
    n * ((B : ℝ)^((n:ℝ)⁻¹))⁻¹ * θ^((n:ℝ)⁻¹) ≤ ∑ i, (r i)⁻¹ := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have h := Real.geom_mean_le_arith_mean Finset.univ (fun _ : Fin n => 1)
    (fun i => (r i)⁻¹) (fun _ _ => zero_le_one) (by simpa using hn')
    (fun i _ => (inv_pos.mpr (hr i)).le)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,
    Real.rpow_one,one_mul,Finset.prod_inv_distrib,he] at h
  have h₀ : θ / B ≤ d⁻¹ := by
    rw [hθ,div_le_iff₀ hB,div_eq_mul_inv,mul_comm _ B]
    exact mul_le_mul_of_nonneg_right hA (inv_pos.mpr hd).le
  have h₁ := (Real.rpow_le_rpow (div_pos hθ₀ hB).le h₀ (inv_pos.mpr hn').le).trans h
  rw [Real.div_rpow hθ₀.le hB.le,le_div_iff₀ hn'] at h₁
  exact le_trans (le_of_eq (by ring)) h₁

theorem trace_bound {r v : Fin n → ℝ} (hr : ∀ i, 0 < r i)
    (he : ∀ i, -θ * (r i - c) ≤ v i) :
    θ * (c * ∑ i, (r i)⁻¹ - n) ≤ ∑ i, (r i)⁻¹ * v i := by
  calc
    _ = ∑ i, θ * (c * (r i)⁻¹ - 1) := by
      rw [← Finset.mul_sum,Finset.sum_sub_distrib,← Finset.mul_sum]
      simp
    _ ≤ _ := Finset.sum_le_sum fun i _ =>
      calc
        _ = (r i)⁻¹ * (-θ * (r i - c)) := by field_simp [(hr i).ne']; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (he i) (inv_pos.mpr (hr i)).le

theorem scalar_differential {A' K H : ℝ} (hθ : θ = A / d) (hθ₀ : 0 < θ) (hd : 0 < d)
    (hc : 0 < c) (hK : θ * (c * H - n) ≤ K) (hA : A' ≤ B * A * (θ * (U+c)))
    (hH : n * (B^((n:ℝ)⁻¹))⁻¹ * θ^((n:ℝ)⁻¹) ≤ H) :
    (A' * d - A * (d*K)) / d^2 ≤
      θ^2 * (B * (U+c) + n - c * n * (B^((n:ℝ)⁻¹))⁻¹ * θ^((n:ℝ)⁻¹)) := by
  have hA' : A'/d ≤ θ^2 * (B * (U+c)) := by
    rw [div_le_iff₀ hd]
    have he := (eq_div_iff hd.ne').mp hθ
    rw [← he] at hA
    linarith
  calc
    _ = A' / d - θ * K := by rw [hθ]; field_simp
    _ ≤ θ^2 * (B * (U+c)) - θ * (θ * (c * H - n)) :=
      sub_le_sub hA' (mul_le_mul_of_nonneg_left hK hθ₀.le)
    _ = θ^2 * (B * (U+c) + n - c * H) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_sub_left
      (by rw [mul_assoc c _ _,mul_assoc c _ _]; exact mul_le_mul_of_nonneg_left hH hc.le) _)
        (sq_nonneg _)

namespace Family
open Body
variable (P : Family n D)

theorem theta_positive (hp : ∀ u, 0 < φ u) {u : Directions n} (hc : c < P.star t u) :
    0 < P.Θ p φ c t u := by
  let h := (P.B t).dual
  rw [Θ,Body.psi_eq]
  exact div_pos (div_pos (div_pos (mul_pos (hp _) (Real.rpow_pos_of_pos
    (norm_pos_iff.mpr (h.X_ne_zero u)) _)) (pow_pos (h.h_pos u) _)) (h.S_pos u)) (sub_pos.mpr hc)

theorem coefficient_variation (hf : ExpandsOn n p (fun v => f v.val) D P.h P.S)
    (ht : t ∈ interior D) (hc : 0 < c) (hc' : ∀ v, c < P.star t v) {u : Directions n}
    (hm : ∀ v, P.Θ p (fun v => f v.val) c t v ≤ P.Θ p (fun v => f v.val) c t u)
    (hθ : θ = P.Θ p (fun v => f v.val) c t u) (hθ₀ : 0 < θ)
    (hh : ‖(P.B t).dual.X u‖ ≤ U)
    (hs : ContDiffAt ℝ ∞ (coefficient p f c) (P.pair t u))
    (hB : ‖fderiv ℝ (coefficient p f c) (P.pair t u)‖ ≤ B * coefficient p f c (P.pair t u)) :
    ∃ V, HasDerivAt (fun s => coefficient p f c (P.pair s u)) V t ∧
      V ≤ B * coefficient p f c (P.pair t u) * (θ * (U+c)) := by
  let L := fderiv ℝ (coefficient p f c) (P.pair t u)
  let W := -θ • (P.pair t u - c • (u.val,(1:ℝ)))
  have hd := P.pair_time hf ht hc' hm
  rw [← hθ] at hd
  have hL : HasFDerivAt (coefficient p f c) L (P.pair t u) :=
    (hs.differentiableAt (by simp)).hasFDerivAt
  have he := hL.comp_hasDerivAt (f := fun s => P.pair s u) t hd
  refine ⟨L W, he,?_⟩
  have h₁ : ‖P.pair t u‖ ≤ U := by
    rw [Prod.norm_def,max_le_iff]
    refine ⟨hh,?_⟩
    change ‖(P.B t).dual.h u‖ ≤ U
    rw [Real.norm_of_nonneg ((P.B t).dual.h_pos u).le]
    exact ((P.B t).dual.h_le_X u).trans hh
  have h₂ : ‖c • (u.val,(1:ℝ))‖ = c := by simp [norm_smul,Prod.norm_def,abs_of_pos hc]
  have hw : ‖W‖ ≤ θ * (U+c) := by
    unfold W
    rw [norm_smul,norm_neg,Real.norm_of_nonneg hθ₀.le]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le ..).trans (add_le_add h₁ h₂.le)) hθ₀.le
  exact (le_abs_self _).trans ((L.le_opNorm W).trans
    (mul_le_mul hB hw (norm_nonneg _) ((norm_nonneg _).trans hB)))

set_option maxHeartbeats 600000 in
theorem differential (hn : 0 < n) (hs : Newton.Smooth f) (hp : ∀ u : Sphere n, 0 < f u.val)
    (hf : ExpandsOn n p (fun v => f v.val) D P.h P.S)
    (ht : t ∈ interior D) (ha : 0 < a) (hb : 0 < b) (hh : ∀ u, P.h t u ∈ Icc a b)
    (hc : 0 < c) (hc' : c < b⁻¹) (hB : 0 < B)
    (hbound : ∀ z ∈ band n b⁻¹ a⁻¹, 0 < coefficient p f c z ∧ coefficient p f c z ≤ B ∧
      ‖fderiv ℝ (coefficient p f c) z‖ ≤ B * coefficient p f c z)
    {u : Directions n}
    (hm : ∀ v, P.Θ p (fun v => f v.val) c t v ≤ P.Θ p (fun v => f v.val) c t u) :
    let G := P.Θ p (fun v => f v.val) c
    ∃ V, HasDerivAt (fun s => G s u) V t ∧
      V ≤ (G t u)^2 * (B * (a⁻¹+c) + n - c * n * (B^((n:ℝ)⁻¹))⁻¹ * (G t u)^((n:ℝ)⁻¹)) := by
  intro G
  have hz := P.pair_mem ha hh u
  have hbd := hbound _ hz
  have hlow (v) : c < P.star t v := hc'.trans_le ((P.B t).polar_bounds ha hh v).1
  have hG : 0 < G t u := P.theta_positive hp (hlow u)
  have he : G t u = coefficient p f c (P.pair t u) / P.density t u := P.theta_eq t u
  have hd : 0 < P.density t u := (P.B t).dual.S_pos u
  obtain ⟨V,hV,hv⟩ := P.coefficient_variation hf ht hc hlow hm rfl hG
    ((P.B t).polar_bounds ha hh u).2.2 (coeff_regular hs hp (inv_pos.mpr hb) hc' hz).2 hbd.2.2
  obtain ⟨e,r,hr,hr',he'⟩ := (P.B t).dual.principal u
  have hdet := P.density_time ht e hr hr'
  have hH := mean_curvature hn hr he' hd hB hbd.2.1 he hG
  have hK := trace_bound (c:=c) (θ:=G t u) (v:= fun i => entries e (P.w t) i i) hr (fun i => by
    have hi := (P.contact hf ht hlow hm).2 e i
    change entries e (P.b t) = _ at hr'
    rw [hr',Matrix.diagonal_apply_eq] at hi
    exact hi)
  exact ⟨_,(hV.div hdet hd.ne').congr_of_eventuallyEq
    (Eventually.of_forall fun s => P.theta_eq s u),scalar_differential he hG hd hc hK hv hH⟩

end Family
end UnifiedFlow.Polar

module

public import UnifiedFlow.Lemma7Differential
import TauCeti.Analysis.Calculus.DerivativeTest

/-! # The scalar comparison leading to (3-6)

Above the cutoff we integrate the differential inequality for the
negative power of Θ. A first-contact argument allows the point at
which the spatial maximum is attained to vary with time. -/

@[expose] public section
noncomputable section

open Set Metric Real ConvexBody Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open RadiiFlow

namespace UnifiedFlow.Polar

variable {n : ℕ} {D : Set ℝ} {t p : ℝ} {φ : Profile n}

namespace Comparison
variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {F : ℝ → X → ℝ} {K C r T y v : ℝ}

def cutoff (C K r : ℝ) := max 1 ((2*C/K)^(r⁻¹))
def weight (K r : ℝ) := (2*(r+1)⁻¹/K)^((r+1)⁻¹)

theorem cutoff_pos : 0 < cutoff C K r := lt_of_lt_of_le one_pos (le_max_left ..)

theorem weight_pos (hK : 0 < K) (hr : 0 < r) : 0 < weight K r := by
  unfold weight
  positivity

theorem decay (hC : 0 < C) (hK : 0 < K) (hr : 0 < r)
    (hy : cutoff C K r < y) (hv : 1 ≤ y → v ≤ y^2 * (C - K * y^r)) :
    v ≤ -(K/2) * y^r * y^2 := by
  have h₀ : 0 < y := cutoff_pos.trans hy
  have h := Real.rpow_lt_rpow (by positivity) ((le_max_right ..).trans_lt hy) hr
  rw [Real.rpow_inv_rpow (by positivity) hr.ne',div_lt_iff₀ hK] at h
  have h₁ : v ≤ y^2 * (C - K * y^r) := hv ((le_max_left ..).trans hy.le)
  linarith only [h₁,mul_lt_mul_of_pos_right h (pow_pos h₀ 2)]

def Differential (F : ℝ → X → ℝ) (C K r T : ℝ) : Prop :=
  ∀ s ∈ Ioc 0 T, ∀ u, (∀ v, F s v ≤ F s u) →
    ∃ V, HasDerivAt (fun t => F t u) V s ∧
      (1 ≤ F s u → V ≤ (F s u)^2 * (C - K * (F s u)^r))

theorem endpoint {g : ℝ → ℝ} (ht : t ∈ Ioc 0 T)
    (hm : ∀ s ∈ Icc 0 T, g s ≤ g t) (hd : HasDerivAt g v t) : 0 ≤ v := by
  have h : IsLocalMaxOn g (Iic t) t := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ht.1)]
      with s hs h₁
    exact hm s ⟨le_of_lt h₁,(show s ≤ t from hs).trans ht.2⟩
  exact h.hasDerivWithinAt_Iic_nonneg hd.hasDerivWithinAt

/-- Above the cutoff the derivative of the reciprocal power is at
least K(r+1)/2. -/
theorem inverse_deriv (hr : 0 < r) (hy : 0 < y)
    (hv : v ≤ -(K/2) * y^r * y^2) :
    K * (r+1) / 2 ≤ v * (-(r+1)) * y^(-(r+1)-1) := by
  have hn : v * (-(r+1)) ≥ (-(K/2) * y^r * y^2) * (-(r+1)) :=
    mul_le_mul_of_nonpos_right hv (by linarith)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hn (Real.rpow_nonneg hy.le _))
  rw [show -(r+1)-1 = -(r+2) by ring,Real.rpow_neg hy.le,
      Real.rpow_add hy,Real.rpow_two]
  have h := Real.rpow_pos_of_pos hy r
  field_simp
  exact le_of_eq (by ring)

/-- Integration up to the first contact with the cutoff, as on p. 266.
A line of slope just below K(r+1)/2 is a lower barrier as long as it
lies below the reciprocal power of the cutoff. -/
theorem integrated (hC : 0 < C) (hK : 0 < K) (hr : 0 < r)
    (hc : ContinuousOn F.uncurry (Icc 0 T ×ˢ univ)) (hp : ∀ t ∈ Icc 0 T, ∀ u, 0 < F t u)
    (hD : Differential F C K r T) (ht : 0 < T) (u : X) :
    min ((cutoff C K r)^(-(r+1))) (K*(r+1)/2*T) ≤ (F T u)^(-(r+1)) := by
  by_contra! h
  obtain ⟨b,hb,hb'⟩ := exists_between h
  have h₀ : 0 < b := (Real.rpow_pos_of_pos (hp T (right_mem_Icc.mpr ht.le) u) _).trans hb
  have hb₁ := hb'.trans_le (min_le_left ..)
  have hb₂ := (div_lt_iff₀ ht).mpr (hb'.trans_le (min_le_right ..))
  let G := fun z : ℝ × X => (b/T)*z.1 - (F z.1 z.2)^(-(r+1))
  have hG : ContinuousOn G (Icc 0 T ×ˢ univ) :=
    (continuousOn_const.mul continuous_fst.continuousOn).sub
      (hc.rpow_const (fun z hz => Or.inl (hp z.1 hz.1 z.2).ne'))
  obtain ⟨⟨s,w⟩,⟨hs,_⟩,hm⟩ := (isCompact_Icc.prod isCompact_univ).exists_isMaxOn
    ⟨(T,u),right_mem_Icc.mpr ht.le,mem_univ _⟩ hG
  have hg : 0 < G (s,w) := by
    refine lt_of_lt_of_le ?_ (hm (a:=(T,u)) ⟨right_mem_Icc.mpr ht.le,mem_univ _⟩)
    simpa [G,div_mul_cancel₀ _ ht.ne',sub_pos] using hb
  have hx : (F s w)^(-(r+1)) < (b/T)*s := sub_pos.mp hg
  have hs₀ : 0 < s := pos_of_mul_pos_right
    ((Real.rpow_pos_of_pos (hp _ hs w) _).trans hx) (div_pos h₀ ht).le
  have hn : -(r+1) < 0 := by linarith
  have hcut : cutoff C K r < F s w := by
    by_contra! h'
    have h₁ := mul_le_mul_of_nonneg_left hs.2 (div_pos h₀ ht).le
    rw [div_mul_cancel₀ _ ht.ne'] at h₁
    exact (not_lt.mpr (Real.rpow_le_rpow_of_nonpos (hp _ hs w) h' hn.le))
      ((hx.trans_le h₁).trans hb₁)
  obtain ⟨V,hV,hv⟩ := hD s ⟨hs₀,hs.2⟩ w (by
    intro x
    by_contra! h'
    have h₁ := Real.rpow_lt_rpow_of_neg (hp _ hs w) h' hn
    exact (not_lt.mpr (hm (a:=(s,x)) ⟨hs,mem_univ _⟩)) (sub_lt_sub_left h₁ _))
  have hd := ((hasDerivAt_id' s).const_mul (b/T)).sub
    (hV.rpow_const (p:=-(r+1)) (Or.inl (hp _ hs w).ne'))
  have hder := endpoint (g:=fun z => G (z,w)) (T:=T) ⟨hs₀,hs.2⟩
    (fun z hz => hm (a:=(z,w)) ⟨hz,mem_univ _⟩) hd
  have hlow := inverse_deriv hr (hp _ hs w) (decay hC hK hr hcut hv)
  linarith only [hder,hlow,hb₂]

theorem weight_eq (hK : 0 < K) (hr : 0 < r) (ht : 0 < T) :
    (weight K r * T^(-(r+1)⁻¹))^(-(r+1)) = K*(r+1)/2*T := by
  have h : 0 < r+1 := by positivity
  rw [Real.mul_rpow (weight_pos hK hr).le (Real.rpow_pos_of_pos ht _).le,
    weight,← Real.rpow_mul (by positivity),← Real.rpow_mul ht.le,
    neg_mul_neg, mul_neg, inv_mul_cancel₀ h.ne', Real.rpow_neg_one,Real.rpow_one]
  field_simp

theorem estimate (hC : 0 < C) (hK : 0 < K) (hr : 0 < r)
    (hc : ContinuousOn F.uncurry (Icc 0 T ×ˢ univ)) (hp : ∀ t ∈ Icc 0 T, ∀ u, 0 < F t u)
    (hD : Differential F C K r T) (ht : 0 < T) (u : X) :
    F T u ≤ cutoff C K r + weight K r * T^(-(r+1)⁻¹) := by
  have h := integrated hC hK hr hc hp hD ht u
  have hk : 0 < cutoff C K r := cutoff_pos
  have hw : 0 < weight K r * T^(-(r+1)⁻¹) :=
    mul_pos (weight_pos hK hr) (Real.rpow_pos_of_pos ht _)
  rw [← weight_eq hK hr ht] at h
  by_contra! hf
  have hn : -(r+1) < 0 := by linarith
  exact (not_lt.mpr h) (lt_min
    (Real.rpow_lt_rpow_of_neg hk ((lt_add_of_pos_right _ hw).trans hf) hn)
    (Real.rpow_lt_rpow_of_neg hw ((lt_add_of_pos_left _ hk).trans hf) hn))

theorem uniform (hC : 0 < C) (hK : 0 < K) (hr : 0 < r)
    (hc : ContinuousOn F.uncurry (Icc 0 T ×ˢ univ)) (hp : ∀ t ∈ Icc 0 T, ∀ u, 0 < F t u)
    (hD : Differential F C K r T) {M : ℝ} (hM : ∀ u, F 0 u ≤ M) (ht : 0 ≤ T) (u : X) :
    F T u ≤ max M (cutoff C K r) := by
  obtain ⟨⟨s,w⟩,⟨hs,_⟩,hm⟩ := (isCompact_Icc.prod isCompact_univ).exists_isMaxOn
    ⟨(T,u),right_mem_Icc.mpr ht,mem_univ _⟩ hc
  refine le_trans (show F T u ≤ F s w from hm (a:=(T,u)) ⟨right_mem_Icc.mpr ht,mem_univ _⟩) ?_
  rcases (show 0 ≤ s from hs.1).eq_or_lt with he|hs₀
  · rw [← he]
    exact (hM w).trans (le_max_left ..)
  apply le_trans _ (le_max_right ..)
  by_contra! h
  obtain ⟨V,hV,hv⟩ := hD s ⟨hs₀,hs.2⟩ w fun x => hm (a:=(s,x)) ⟨hs,mem_univ _⟩
  have hder := endpoint (g:=fun z => F z w) (T:=T) ⟨hs₀,hs.2⟩ (fun z hz => hm (a:=(z,w)) ⟨hz,mem_univ _⟩) hV
  have h₀ := hder.trans (decay hC hK hr h hv)
  have hy := hp s hs w
  rw [neg_mul,neg_mul] at h₀
  exact (not_lt.mpr h₀) (neg_neg_of_pos (by positivity))

end Comparison
end UnifiedFlow.Polar

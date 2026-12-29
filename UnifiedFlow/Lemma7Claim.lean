module

public import UnifiedFlow.Lemma7Comparison

/-! # The claim on p. 266, including the lower order terms in (3-7) -/

@[expose] public section
noncomputable section

open Set Metric Real ConvexBody Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open RadiiFlow

namespace UnifiedFlow.Polar

variable {n : ℕ} {D : Set ℝ} {t p : ℝ} {φ : Profile n}

namespace Comparison

/-- The constants in the scalar comparison are independent of the
initial value and of the length of the time interval. -/
theorem claim (c₀ c₁ c₂ : ℝ) {c₃ q : ℝ} (hc : 0 < c₃) (hq : 0 < q) :
    ∃ a > 0, ∃ b > 0, ∀ {T : ℝ} (f : ℝ → ℝ), ContinuousOn f (Icc 0 T) →
      (∀ s ∈ Icc 0 T, 0 < f s) →
      (∀ s ∈ Ioc 0 T, ∃ v, HasDerivAt f v s ∧ v ≤
        c₀ + c₁ * f s + c₂ * (f s)^2 - c₃ * (f s)^(2+q)) →
      ∀ t ∈ Ioc 0 T, f t ≤ a + b * t^(-(q+1)⁻¹) := by
  let C := 1 + |c₀| + |c₁| + |c₂|
  have hC : 0 < C := by unfold C; positivity
  refine ⟨cutoff C c₃ q,cutoff_pos,weight c₃ q,weight_pos hc hq,?_⟩
  intro T f hf hp hd t ht
  let F : ℝ → Unit → ℝ := fun s _ => f s
  have hc' : ContinuousOn F.uncurry (Icc 0 t ×ˢ univ) :=
    hf.comp continuous_fst.continuousOn (fun _ hz => ⟨hz.1.1,hz.1.2.trans ht.2⟩)
  have he : Differential F C c₃ q t := by
    intro s hs u _
    obtain ⟨v,hv,hv'⟩ := hd s ⟨hs.1,hs.2.trans ht.2⟩
    refine ⟨v,hv,fun h => ?_⟩
    change 1 ≤ f s at h
    change v ≤ (f s)^2 * (C - c₃ * (f s)^q)
    have h₀ : 0 < f s := one_pos.trans_le h
    have h₂ : f s ≤ (f s)^2 := by nlinarith
    have ha := (le_abs_self c₀).trans (le_mul_of_one_le_right (abs_nonneg _) (h.trans h₂))
    have hb := mul_le_mul (le_abs_self c₁) h₂ h₀.le (abs_nonneg _)
    have hc'' := mul_le_mul_of_nonneg_right (le_abs_self c₂) (sq_nonneg (f s))
    rw [Real.rpow_add h₀,Real.rpow_two] at hv'
    unfold C
    linarith only [hv',ha,hb,hc'',sq_nonneg (f s)]
  exact estimate hC hc hq hc' (fun s hs _ => hp s ⟨hs.1,hs.2.trans ht.2⟩) he ht.1 ()

end Comparison
end UnifiedFlow.Polar

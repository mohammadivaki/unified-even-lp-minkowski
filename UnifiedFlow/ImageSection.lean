module

public import UnifiedFlow.ImageFamily
public import UnifiedFlow.ImageDilation
public import UnifiedFlow.ImageEntropyLimit
public import UnifiedFlow.WeakCluster

/-! # The curvature image argument of Ivaki (2016), §8.1

The time variable is that of the flow with fixed weighted moment. We
first find one Hausdorff limit equal to its curvature image and then
use (8.1) to obtain the same conclusion for every Hausdorff limit.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow
open RadiiFlow.Parabolic

namespace UnifiedFlow.Image
open RadiiFlow.Entropy

variable {n : ℕ} {p a b c t : ℝ} {hn : 0 < n} {g : Profile n}
    {K J : ConvexBody (Ambient n)} {C L : ℝ → ConvexBody (Ambient n)}
    {z : ℝ → Spherical.Space n}
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 200000

namespace Family

variable (P : Family hn p g z C L) (ha : 0 < a)
    (hh : ∀ t, 0 ≤ t → ∀ u, supp z t u ∈ Icc a b)
include P ha hh

theorem select {w : ℕ → ℝ} (hw : ∀ i, 0 < w i) :
    ∃ (K J : ConvexBody (Ambient n)) (l : ℕ → ℕ), StrictMono l ∧
      Tendsto (C ∘ (w ∘ l)) atTop (𝓝 K) ∧ Tendsto (L ∘ (w ∘ l)) atTop (𝓝 J) ∧
      IsImage p g K J := by
  obtain ⟨K,l,ml,hK⟩ := WeakCluster.select ha hh P.support (t:=w) (fun i => (hw i).le)
  have hi := WeakMeasure.limit_inside hK ha
    (fun i u => (hh _ (hw (l i)).le u).1.trans_eq (P.support _ (hw (l i)).le u).symm)
  obtain ⟨J,I,hJ⟩ := limit_image hn P.flow.contφ P.flow.posφ hi
    (E:=L ∘ (w ∘ l)) (fun i => P.image _ (hw (l i)).le) hK
  exact ⟨K,J,l,ml,hK,hJ,I⟩

/-- Lemma 7.8. The volume factor in (7.1) is bounded below by
its initial value in this time variable. -/
theorem ratio_sequence (hp : p ≠ 1) :
    ∃ w : ℕ → ℝ, (∀ i, 0 < w i) ∧ Tendsto w atTop atTop ∧
      Tendsto ((fun s => mix (C s) (L s) / vol (L s)) ∘ w) atTop (𝓝 1) := by
  let _ : Nonempty (Sphere n) := directions_nonempty n
  let s (i : ℕ) := (i:ℝ)+1
  have hs (i) : 0 < s i := by unfold s; positivity
  have ht : Tendsto s atTop atTop := tendsto_atTop_mono
    (fun i => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  obtain ⟨K,J,l,ml,hK,hJ,I⟩ := P.select ha hh hs
  have hlog := limit_logB n p (mass_pos (dω n) P.flow.contφ P.flow.posφ)
    (vol_pos ⟨0,I.inside⟩) (vol_pos I.full)
    (continuous_vol.continuousAt.tendsto.comp hK)
    (continuous_vol.continuousAt.tendsto.comp hJ)
  have hb := (cofinal (P.lemma_5_3 hp).2 (s:=s ∘ l) (fun i => hs (l i))
    (ht.comp ml.tendsto_atTop) hlog).1
  exact lemma_7_8 (b:=fun t => logB n p (mass (dω n) g) (vol (C t)) (vol (L t)))
    (q:=fun t => ((n:ℝ)+1) * Image.eta n g z t)
    (mul_pos (show 0 < (n:ℝ)+1 by positivity) (eta_pos P.flow le_rfl))
    (fun t h => mul_le_mul_of_nonneg_left (eta_mono P.flow le_rfl h.le h.le) (by positivity))
    (fun _ h => P.derivative hp h) (fun _ h => P.ratio_ge h) hb

theorem first_fixed (hp : p ≠ 1) :
    ∃ (K : ConvexBody (Ambient n)) (s : ℕ → ℝ), (∀ i, 0 < s i) ∧ Tendsto s atTop atTop ∧
      Tendsto (C ∘ s) atTop (𝓝 K) ∧ Tendsto (L ∘ s) atTop (𝓝 K) ∧ IsImage p g K K := by
  obtain ⟨w,hw,ht,hr⟩ := P.ratio_sequence ha hh hp
  obtain ⟨K,J,l,ml,hK,hJ,I⟩ := P.select ha hh hw
  have he : mix K J / vol J = 1 := tendsto_nhds_unique
    ((continuous_mix.continuousAt.tendsto.comp (hK.prodMk_nhds hJ)).div
      (continuous_vol.continuousAt.tendsto.comp hJ) (vol_pos I.full).ne')
    (hr.comp ml.tendsto_atTop)
  have heq := I.fixed_of_mix hn P.flow.contφ P.flow.posφ
    ((div_eq_one_iff_eq (vol_pos I.full).ne').mp he)
  subst J
  exact ⟨K,w ∘ l,fun i => hw (l i),ht.comp ml.tendsto_atTop,hK,hJ,I⟩

/-- Equations (8.1) and (8.2). The weighted moment of the
volume-normalized bodies is determined by the limiting volume at
fixed moment. -/
theorem identities (hp : p ≠ 1) :
    ∃ v > (0:ℝ), Tendsto (fun s => vol (C s)) atTop (𝓝 v) ∧
      Tendsto (fun s => (vol (L s) / vol (C s)) ^ n) atTop (𝓝 1) ∧
      Tendsto (fun s => moment (dω n) g p (normalized (Spherical.Space.S n (z s))))
        atTop (𝓝 ((ball n / v)^(((n:ℝ)+1)⁻¹*p) * mass (dω n) g)) := by
  let _ : Nonempty (Sphere n) := directions_nonempty n
  obtain ⟨K,s,hs,ht,hK,hJ,I⟩ := P.first_fixed ha hh hp
  have hm := mass_pos (dω n) P.flow.contφ P.flow.posφ
  have hv := vol_pos I.full
  obtain ⟨h₁,_,h₃⟩ := eq_8_1 n hp hm hv (v:=fun t => vol (C t)) (w:=fun t => vol (L t))
    (fun t h => vol_pos ⟨0,(P.image t h.le).inside⟩) (fun t h => vol_pos (P.image t h.le).full)
    (P.lemma_5_3 hp).1 (P.lemma_5_3 hp).2 hs ht
    (continuous_vol.continuousAt.tendsto.comp hK) (continuous_vol.continuousAt.tendsto.comp hJ)
  have hV : Tendsto (fun t => vol (C t)) atTop (𝓝 (vol K)) := by
    have hu := Real.rpow_pos_of_pos hm (-((n:ℝ)+1)/p)
    simpa only [A, mul_div_cancel_right₀ _ hu.ne'] using
      h₁.div_const (mass (dω n) g ^ (-((n:ℝ)+1)/p))
  exact ⟨vol K,hv,hV,h₃,eq_8_2 P.flow P.support hV hv⟩

end Family

/-- Section 8.1. Every Hausdorff limit is its own curvature image.
The coefficient of the area measure is independent of the sequence. -/
theorem section_8_1 (F : RadiiFlow.Orbit.Evolution hn p g z)
    (hp : p ≠ 1) (he : Centered p g (supp z 0))
    (ha : 0 < a) (hh : ∀ t, 0 ≤ t → ∀ u, supp z t u ∈ Icc a b) :
    ∃ c > (0:ℝ), ∃ m > (0:ℝ),
      Tendsto (fun s => moment (dω n) g p (normalized (Spherical.Space.S n (z s)))) atTop (𝓝 m) ∧
      ∀ (w : ℕ → ℝ) (B : ℕ → ConvexBody (Ambient n))
      (K : ConvexBody (Ambient n)), (∀ i, 0 ≤ w i) → Tendsto w atTop atTop →
      (∀ i, ∀ u : Sphere n, (B i).innerSupportFun u.val = supp z (w i) u) →
      Tendsto B atTop (𝓝 K) → IsImage p g K K ∧ WeakCluster.Stationary p g c K ∧
      vol (rescaled K) = ball n ∧
      WeakCluster.Stationary p g (((n:ℝ)+1) * ball n / m) (rescaled K) := by
  let _ : Nonempty (Sphere n) := directions_nonempty n
  obtain ⟨C,L,P⟩ := family F he
  obtain ⟨v,hv,hV,hR,hM⟩ := P.identities ha hh hp
  refine ⟨((n:ℝ)+1) * v / mass (dω n) g,
    div_pos (mul_pos (by positivity) hv) (mass_pos (dω n) F.contφ F.posφ),
    _,mul_pos (Real.rpow_pos_of_pos (div_pos (ball_pos n) hv) _) (mass_pos (dω n) F.contφ F.posφ),
    hM,?_⟩
  intro w B K hw₀ hw hB hK
  have heq : B = C ∘ w := by
    funext i
    apply ConvexBody.eq_iff_forall_innerSupportFun_sphere_eq.mpr
    intro u
    exact (hB i u).trans (P.support _ (hw₀ i) u).symm
  subst B
  have hi := WeakMeasure.limit_inside hK ha
    (fun i u => (hh _ (hw₀ i) u).1.trans_eq (hB i u).symm)
  obtain ⟨J,I,hJ⟩ := limit_image hn F.contφ F.posφ hi
    (E:=L ∘ w) (fun i => P.image _ (hw₀ i)) hK
  have h₁ := continuous_vol.continuousAt.tendsto.comp hK
  have h₂ := continuous_vol.continuousAt.tendsto.comp hJ
  have hvol : vol K = v := tendsto_nhds_unique h₁ (hV.comp hw)
  have hk : 0 < vol K := hvol.symm ▸ hv
  have hr : (vol J / vol K)^n = 1 :=
    tendsto_nhds_unique ((h₂.div h₁ hk.ne').pow n) (hR.comp hw)
  have hq : vol J / vol K = 1 :=
    (pow_left_inj₀ (div_pos (vol_pos I.full) hk).le zero_le_one hn.ne').mp
      (hr.trans (one_pow n).symm)
  have hj := I.fixed_of_volume hn F.contφ F.posφ ((div_eq_one_iff_eq hk.ne').mp hq)
  subst J
  have hd : (ball n / v)^(((n:ℝ)+1)⁻¹*p) = dilation (supportFn K)^p := by
    have hu : V (supportFn K) = v := (WeakRescale.volume_eq K).trans hvol
    rw [dilation, hu, Real.rpow_mul (div_pos (ball_pos n) hv).le]
  rw [hd, ← hvol]
  exact ⟨I,⟨hi,I.area⟩,rescaled_fixed I F.contφ F.posφ⟩

/-- The equation at fixed moment, for use in the regularity argument. -/
theorem identify (F : RadiiFlow.Orbit.Evolution hn p g z)
    (hp : p ≠ 1) (he : Centered p g (supp z 0))
    (ha : 0 < a) (hh : ∀ t, 0 ≤ t → ∀ u, supp z t u ∈ Icc a b) :
    ∃ c > (0:ℝ), ∀ (w : ℕ → ℝ) (B : ℕ → ConvexBody (Ambient n))
      (K : ConvexBody (Ambient n)), (∀ i, 0 ≤ w i) → Tendsto w atTop atTop →
      (∀ i, ∀ u : Sphere n, (B i).innerSupportFun u.val = supp z (w i) u) →
      Tendsto B atTop (𝓝 K) → WeakCluster.Stationary p g c K := by
  obtain ⟨c,hc,_,_,_,h⟩ := section_8_1 F hp he ha hh
  exact ⟨c,hc,fun w B K hw₀ hw hB hK => (h w B K hw₀ hw hB hK).2.1⟩

end UnifiedFlow.Image

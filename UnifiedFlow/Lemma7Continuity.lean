module

public import UnifiedFlow.Lemma7Comparison

/-! # Continuity up to the initial time in Lemma 7 -/

@[expose] public section
noncomputable section

open Set Metric Real ConvexBody Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open RadiiFlow

namespace UnifiedFlow.Polar

variable {n : ℕ} {D : Set ℝ} {t p : ℝ} {φ : Profile n}

namespace Family
open Spherical.Space
variable (P : Family n D) {T c a b : ℝ}

theorem theta_continuous (hD : Motion.Window D) (hf : ExpandsOn n p φ D P.h P.S)
    (hT : T ∈ D) (hc : ∀ t ∈ Icc 0 T, ∀ u, c < P.star t u) :
    ContinuousOn (P.Θ p φ c).uncurry (Icc 0 T ×ˢ univ) := by
  rintro ⟨t,u⟩ ⟨ht,_⟩
  have htD := hD.slab hT ht
  obtain ⟨g,hg,hq⟩ := P.dual_extension htD u
  let ι := fun z : ℝ × Directions n => (z.1,z.2.val)
  have hi : Continuous ι := continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)
  let Y := fun z : ℝ × Directions n => -dt g z.1 z.2.val / (g z.1 z.2.val - c)
  have hw : g t u.val - c ≠ 0 := by
    rw [hq.self_of_nhds htD]
    exact (sub_pos.mpr (hc t ht u)).ne'
  have hy : ContinuousAt Y (t,u) :=
    (((smooth_dt hg).continuousAt.comp (f := ι) hi.continuousAt).neg.div
      ((hg.continuousAt.comp (f := ι) hi.continuousAt).sub continuousAt_const) hw)
  have he : (P.Θ p φ c).uncurry =ᶠ[𝓝[Icc 0 T ×ˢ univ] (t,u)] Y := by
    have hh : Tendsto ι (𝓝 (t,u)) (𝓝 (t,u.val)) := hi.continuousAt
    have he := hh.eventually (eventually_eventually_nhds.mpr hq)
    have h₁ := hh.eventually ((hg.of_le (show 1 ≤ (∞:ℕ∞ω) by simp)).eventually (by simp))
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds he,mem_nhdsWithin_of_mem_nhds h₁]
      with z hz hz' hd
    have hs := hD.slab hT hz.1
    have hu := hD.unique hs
    have ha := P.lemma_11 hf hs hu z.2
    have hdiff : HasDerivAt (fun s => g s z.2.val) (dt g z.1 z.2.val) z.1 :=
      has_dt (g := g) (hd.differentiableAt one_ne_zero)
    have ht' : Tendsto (fun s : ℝ => (s,z.2.val)) (𝓝 z.1) (𝓝 (ι z)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    have hv : (fun s => P.star s z.2) =ᶠ[𝓝[D] z.1] (fun s => g s z.2.val) := by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ht'.eventually hz')]
        with s hs' hs'' using (hs'' hs').symm
    have hv' := hdiff.hasDerivWithinAt.congr_of_eventuallyEq_of_mem hv hs
    have h := (hv'.derivWithin hu).symm.trans (ha.derivWithin hu)
    change P.Θ p φ c z.1 z.2 = -dt g z.1 z.2.val / (g z.1 z.2.val - c)
    simp only [Θ,h,← hv.eq_of_nhdsWithin hs,neg_div,neg_neg]
  exact hy.continuousWithinAt.congr_of_eventuallyEq he
    (he.eq_of_nhdsWithin ⟨ht,mem_univ _⟩)

theorem initial_bound {f : Ambient n → ℝ} (hD : Motion.Window D)
    (hs : Newton.Smooth f) (hp : ∀ u : Sphere n, 0 < f u.val)
    (hf : ExpandsOn n p (fun u => f u.val) D P.h P.S) :
    ∃ M > 0, ∀ u, P.S 0 u ≤ M := by
  have ht := hD.start
  have hu := hD.unique ht
  have hc : Continuous (P.S 0) := by
    have he : P.S 0 = fun u : Directions n =>
        dt P.F 0 u.val / (f u.val * P.F 0 u.val ^ (2-p)) := by
      funext u
      have hd := has_dt (g := P.F) ((P.smooth _ ht u).differentiableAt (by simp))
      have h := ((hf _ ht).2 u).2
      have h' : HasDerivWithinAt (fun s => P.h s u) (dt P.F 0 u.val) D 0 :=
        hd.hasDerivWithinAt.congr_of_mem (fun s hs => (congrFun (P.agrees _ hs) _).symm) ht
      rw [(h'.derivWithin hu).symm.trans (h.derivWithin hu),P.agrees _ ht]
      have h₀ := mul_pos (hp u) (Real.rpow_pos_of_pos ((P.B 0).h_pos u) (2-p))
      exact (eq_div_iff h₀.ne').mpr (mul_comm _ _)
    rw [he,continuous_iff_continuousAt]
    intro u
    let ι : Directions n → ℝ × Ambient n := fun u => (0,u.val)
    have hi : ContinuousAt ι u := continuousAt_const.prodMk continuous_subtypeVal.continuousAt
    have hs' := P.smooth _ ht u
    have hh : 0 < P.F 0 u.val := by rw [P.agrees _ ht]; exact (P.B 0).h_pos u
    exact ((smooth_dt hs').continuousAt.comp (f := ι) hi).div
      (((hs u).continuousAt.comp continuous_subtypeVal.continuousAt).mul
        ((hs'.continuousAt.comp (f := ι) hi).rpow_const (Or.inl hh.ne')))
      (mul_pos (hp u) (Real.rpow_pos_of_pos hh _)).ne'
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  exact ⟨max 1 M,one_pos.trans_le (le_max_left ..),fun u => (le_abs_self _).trans
    ((hM u (mem_univ _)).trans (le_max_right ..))⟩

end Family
end UnifiedFlow.Polar

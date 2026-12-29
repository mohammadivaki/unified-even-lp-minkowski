module

public import UnifiedFlow.ImageBody
public import UnifiedFlow.ImageContinuity

/-! # Theorem 7.6 along a sequence with fixed weighted moment -/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow

namespace UnifiedFlow.Image
open RadiiFlow.Entropy

variable {n : ℕ} {p a b c t : ℝ} {hn : 0 < n} {g : Profile n}
    {K J : ConvexBody (Ambient n)} {C L : ℝ → ConvexBody (Ambient n)}
    {z : ℝ → Spherical.Space n}
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 200000

variable {D E : ℕ → ConvexBody (Ambient n)}

theorem density_limit {ι : Type*} {l : Filter ι} {D : ι → ConvexBody (Ambient n)}
    (hg : Continuous g) (hg₀ : ∀ u, 0 < g u)
    (hi : (0 : Ambient n) ∈ interior (K : Set (Ambient n))) (hD : Tendsto D l (𝓝 K)) :
    TendstoUniformly (fun i => WeakMeasure.rhs p (coeff g (D i)) g (D i))
      (WeakMeasure.rhs p (coeff g K) g K) l := by
  rw [← tendstoLocallyUniformly_iff_tendstoUniformly_of_compactSpace,
    tendstoLocallyUniformly_iff_forall_tendsto]
  intro u
  let U := l ×ˢ 𝓝 u
  have hx : Tendsto (@Prod.snd ι (Sphere n)) U (𝓝 u) := tendsto_snd
  have hd : Tendsto (fun q : ι × Sphere n => D q.1) U (𝓝 K) := hD.comp tendsto_fst
  have ha : Tendsto (fun q : ι × Sphere n => (D q.1).innerSupportFun q.2.val)
      U (𝓝 (K.innerSupportFun u.val)) :=
    WeakMeasure.support_continuous.continuousAt.tendsto.comp (hd.prodMk_nhds hx)
  have hc : Continuous (coeff g) := (continuous_const.mul continuous_vol).div_const _
  have hp : 0 < K.innerSupportFun u.val := (K.innerSupportFun_pos_iff hi).mpr
    (norm_ne_zero_iff.mp (by simp : ‖u.val‖ ≠ 0))
  have hr := ((hc.continuousAt.tendsto.comp hd).mul (ha.rpow_const (p:=p-1)
    (Or.inl hp.ne'))).div (hg.continuousAt.tendsto.comp hx) (hg₀ u).ne'
  have hl := (WeakMeasure.rhs_cont (p:=p) (c:=coeff g K) hi hg hg₀).continuousAt.tendsto.comp hx
  exact (hl.prodMk_nhds hr).mono_right (nhds_le_uniformity _)

theorem theorem_7_6 (hn : 0 < n) (hg : Continuous g) (hg₀ : ∀ u, 0 < g u)
    (I : IsImage p g K J) (hI : ∀ i, IsImage p g (D i) (E i))
    (hD : Tendsto D atTop (𝓝 K)) :
    Tendsto E atTop (𝓝 J) := by
  apply Image.tendsto hn (WeakMeasure.rhs_cont I.inside hg hg₀)
    (WeakMeasure.rhs_pos I.inside hg₀ (coeff_pos hg hg₀ I.inside))
    (fun i => WeakMeasure.rhs_cont (hI i).inside hg hg₀)
    (fun i => WeakMeasure.rhs_pos (hI i).inside hg₀ (coeff_pos hg hg₀ (hI i).inside))
    (density_limit (p:=p) hg hg₀ I.inside hD) I.full (fun i => (hI i).full)
    I.area (fun i => (hI i).area)
  simp_rw [I.cent,fun i => (hI i).cent]
  exact center_tendsto ⟨0,I.inside⟩ hD

/-- The moment and the centering condition pass to the Hausdorff limit
before any regularity of its boundary has been established. -/
theorem limit_image (hn : 0 < n) (hg : Continuous g) (hg₀ : ∀ u, 0 < g u)
    (hi : (0 : Ambient n) ∈ interior (K : Set (Ambient n)))
    (hI : ∀ i, IsImage p g (D i) (E i)) (hD : Tendsto D atTop (𝓝 K)) :
    ∃ J, IsImage p g K J ∧ Tendsto E atTop (𝓝 J) := by
  have hm : moment (dω n) g p (supportFn K) = mass (dω n) g := by
    have H := WeakMeasure.rhs_integral (p:=p+1) (c:=1) hD hi hg hg₀ 1
    simp only [WeakMeasure.rhs,one_apply,one_mul,add_sub_cancel_right] at H
    exact tendsto_nhds_unique H
      (tendsto_const_nhds.congr' (Eventually.of_forall fun i => (hI i).unit.symm))
  have he : Centered p g (supportFn K) := by
    intro v
    let f : C(Sphere n,ℝ) := ⟨fun u => ⟪u.val,v⟫, continuous_subtypeVal.inner continuous_const⟩
    have H := WeakMeasure.rhs_integral (p:=p) (c:=1) hD hi hg hg₀ f
    simp only [WeakMeasure.rhs,one_mul] at H
    exact tendsto_nhds_unique H
      (tendsto_const_nhds.congr' (Eventually.of_forall fun i => ((hI i).balanced v).symm))
  obtain ⟨J,I⟩ := exists_image hn hg hg₀ hi hm he
  exact ⟨J,I,theorem_7_6 hn hg hg₀ I hI hD⟩

theorem continuous_at_image (hn : 0 < n) (hg : Continuous g) (hg₀ : ∀ u, 0 < g u)
    (hC : ContinuousAt C t) (hI : ∀ᶠ s in 𝓝 t, IsImage p g (C s) (L s)) :
    ContinuousAt L t := by
  have I := hI.self_of_nhds
  apply tendsto_of_eventually hn (WeakMeasure.rhs_cont I.inside hg hg₀)
    (WeakMeasure.rhs_pos I.inside hg₀ (coeff_pos hg hg₀ I.inside))
    (density_limit (p:=p) hg hg₀ I.inside hC.tendsto) I.full I.area
  · filter_upwards [hI] with s h
    exact ⟨WeakMeasure.rhs_cont h.inside hg hg₀,
      WeakMeasure.rhs_pos h.inside hg₀ (coeff_pos hg hg₀ h.inside),h.full,h.area⟩
  · rw [I.cent]
    exact (center_tendsto ⟨0,I.inside⟩ hC.tendsto).congr' (hI.mono fun _ h => h.cent.symm)

end UnifiedFlow.Image

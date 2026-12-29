module

public import UnifiedFlow.WeakRescalePolar

@[expose] public section
noncomputable section
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
open RadiiFlow RadiiFlow.Motion RadiiFlow.Parabolic

namespace UnifiedFlow.WeakRescale
open ConvexBody

variable {n : ℕ} {p c : ℝ} {D : Set ℝ} {φ s : Ambient n → ℝ} {Z L : Surface n}
    {X : ℝ → Surface n} {ν : ℝ → Sphere n → Sphere n} {z : ℝ → Spherical.Space n}
    {a r : ℝ → ℝ} {hn : 0 < n} {g : Profile n}
    {Q : D → ConvexBody (Ambient n)} {J : ConvexBody (Ambient n)}
    {ι : Type*} {l : Filter ι} {P : ι → Polar.Body n} {Y : Polar.Body n}

set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 180000

private abbrev Jet (n : ℕ) := Ambient n × ℝ × (Ambient n →L[ℝ] ℝ)

private def jet (Y : Polar.Body n) (x : Ambient n) : Jet n :=
  (x,Y.dual.K.innerSupportFun x,fderiv ℝ Y.dual.K.innerSupportFun x)

/-- A continuous function of the direction, the polar support and its
first derivative converges uniformly on the sphere. -/
private theorem jet_uniform (ht : Tendsto (fun i => (P i).K) l (𝓝 Y.K))
    {W : Type} [NormedAddCommGroup W]
    (g : Jet n → W) (hg : ∀ q, 0 < q.2.1 → ContinuousAt g q) :
    TendstoUniformlyOn (fun i x => g (jet (P i) x)) (fun x => g (jet Y x)) l
      (Metric.sphere (0:Ambient n) 1) := by
  let S := Metric.sphere (0:Ambient n) 1
  obtain ⟨h₁,h₂⟩ := Hausdorff.c1_of_hausdorff (fun i => (P i).dual.smooth)
    Y.dual.smooth (dual_tendsto ht)
  rw [← tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact (isCompact_sphere _ _),
    tendstoLocallyUniformlyOn_iff_forall_tendsto]
  intro x hx
  let U := l ×ˢ 𝓝[S] x
  have hd : ContDiffAt ℝ ∞ Y.dual.K.innerSupportFun x := Y.dual.support_smooth ⟨x,hx⟩
  have hcx : ContinuousWithinAt Y.dual.K.innerSupportFun S x := hd.continuousAt.continuousWithinAt
  have hcd : ContinuousWithinAt (fderiv ℝ Y.dual.K.innerSupportFun) S x :=
    (hd.fderiv_right (m:=∞) (by simp)).continuousAt.continuousWithinAt
  have hs : Tendsto (@Prod.snd ι (Ambient n)) U (𝓝[S] x) := tendsto_snd
  have hfst : Tendsto (@Prod.fst ι (Ambient n)) U l := tendsto_fst
  have ht₁ : TendstoUniformlyOn (fun p : ι × Ambient n => (P p.1).dual.K.innerSupportFun)
      Y.dual.K.innerSupportFun U S :=
    fun u hu => hfst.eventually (h₁ _ hu)
  have ht₂ : TendstoUniformlyOn (fun p : ι × Ambient n => fderiv ℝ (P p.1).dual.K.innerSupportFun)
      (fderiv ℝ Y.dual.K.innerSupportFun) U S :=
    fun u hu => hfst.eventually (h₂ _ hu)
  have h₃ : Tendsto (fun p : ι × Ambient n => jet (P p.1) p.2) U (𝓝 (jet Y x)) :=
    (hs.mono_right nhdsWithin_le_nhds).prodMk_nhds
      ((ht₁.tendsto_comp hcx hs).prodMk_nhds (ht₂.tendsto_comp hcd hs))
  have h₄ : Tendsto (fun p : ι × Ambient n => jet Y p.2) U (𝓝 (jet Y x)) :=
    (hs.mono_right nhdsWithin_le_nhds).prodMk_nhds
      ((hcx.tendsto.comp hs).prodMk_nhds (hcd.tendsto.comp hs))
  have hc := (hg (jet Y x) (Y.dual.h_pos ⟨x,hx⟩)).tendsto
  exact ((hc.comp h₄).prodMk_nhds (hc.comp h₃)).mono_right (nhds_le_uniformity _)

private def dR (q : Jet n) :=
  q.2.1⁻¹ • ContinuousLinearMap.id ℝ (Ambient n) +
    StrongDual.smulRightL ℝ (Ambient n) (Ambient n) ((-(q.2.1^2)⁻¹) • q.2.2) q.1

private theorem dRadial (Y : Polar.Body n) {x : Ambient n}
    (hx : x ∈ Metric.sphere (0:Ambient n) 1) : fderiv ℝ Y.Y x = dR (jet Y x) := by
  have hs : ContDiffAt ℝ ∞ Y.dual.K.innerSupportFun x := Y.dual.support_smooth ⟨x,hx⟩
  have hd := (hs.differentiableAt (by simp)).hasFDerivAt
  have hp : Y.dual.K.innerSupportFun x ≠ 0 := (Y.dual.h_pos ⟨x,hx⟩).ne'
  exact (((hasDerivAt_inv hp).comp_hasFDerivAt x hd).smul (hasFDerivAt_id (𝕜 := ℝ) x)).fderiv

/-- The polar support gives the reciprocal of the radial function. -/
theorem radial_C1 (ht : Tendsto (fun i => (P i).K) l (𝓝 Y.K)) :
    Hausdorff.C1 l (fun i => (P i).Y) Y.Y := by
  refine ⟨jet_uniform ht (fun q => q.2.1⁻¹ • q.1)
    (fun q hq => by fun_prop (disch := positivity)),?_⟩
  have hd := jet_uniform ht dR (fun q hq => by unfold dR; fun_prop (disch := positivity))
  apply TendstoUniformlyOn.congr (hd.congr_right (g:=fderiv ℝ Y.Y)
    (fun _ hx => (dRadial Y hx).symm))
  exact Eventually.of_forall fun i _ hx => (dRadial _ hx).symm


/-- A smooth radial parametrization of the hypersurface with image Z(Sⁿ).
The ambient extension has injective differential on each tangent space. -/
structure RadialSurface (Z : Surface n) (R : Ambient n → Ambient n) : Prop where
  image : range (fun u : Sphere n => R u.val) = range Z
  radial : ∀ u : Sphere n, ∃ d : ℝ, 0 < d ∧ R u.val = d • u.val
  smooth : ∀ u : Sphere n, ContDiffAt ℝ ∞ R u.val
  injective : Function.Injective (fun u : Sphere n => R u.val)
  immersion : ∀ (u : Sphere n) (v : Ambient n), ⟪u.val,v⟫ = 0 → fderiv ℝ R u.val v = 0 → v = 0

theorem radial_surface (Y : Polar.Body n) (h : Hausdorff.Encloses Z Y.K) :
    RadialSurface Z Y.Y := by
  refine ⟨(radial_range Y).trans h.frontier_eq.symm,
    fun u => ⟨Y.r u,Y.r_pos u,by rw [Polar.Body.Y,Y.R_eq]⟩,
    fun u => (Y.R_smooth u).smul contDiffAt_id,?_,?_⟩
  · simp only [radial_eq]
    exact Convex.injective_radialBoundaryMap Y.K.isCompact Y.inside
  · intro u v hv hd
    rw [Y.dY_apply (norm_ne_zero_iff.mp (by simp)),Y.R_eq] at hd
    have hh := congrArg (fun w : Ambient n => ⟪w,v⟫) hd
    simp only [inner_add_left,real_inner_smul_left,hv,mul_zero,add_zero,inner_zero_left,
      mul_eq_zero,(Y.r_pos u).ne',false_or] at hh
    exact inner_self_eq_zero.mp hh

/-- C¹ convergence of the normalized hypersurfaces in radial parametrizations. -/
def RadialLimit (D : Set ℝ) (X : ℝ → Surface n) (L : Surface n) : Prop :=
  ∃ (R : D → Ambient n → Ambient n) (Rlim : Ambient n → Ambient n),
    (∀ t : D, RadialSurface (rescale (X t.val)) (R t)) ∧
    RadialSurface L Rlim ∧ Hausdorff.C1 atTop R Rlim

theorem radial_convergence (hn : 0 < n)
    (hQ : ∀ t : D, Hausdorff.Rescaled (X t.val) (Q t))
    (hJ : Hausdorff.StationaryBody p g L J c)
    (ht : Tendsto Q atTop (𝓝 J)) : RadialLimit D X L := by
  let Y : Polar.Body n := ⟨J,hn,hJ.enclosed.inside,hJ.enclosed.smooth⟩
  let P : D → Polar.Body n := fun t =>
    ⟨Q t,hn,(hQ t).enclosed.inside,(hQ t).enclosed.smooth⟩
  exact ⟨fun t => (P t).Y,Y.Y,fun t => radial_surface (P t) (hQ t).enclosed,
    radial_surface Y hJ.enclosed,radial_C1 (P:=P) (Y:=Y) ht⟩

end UnifiedFlow.WeakRescale

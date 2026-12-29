module

public import UnifiedFlow.Volume
public import ChristoffelMinkowski.SmoothFlow
public import ChristoffelMinkowski.Gauss

@[expose] public section
noncomputable section
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

open RadiiFlow
namespace UnifiedFlow
open RadiiFlow.Orbit
open InnerProductSpace

/- The private calculus lemmas below are from ChristoffelMinkowski/Gauss.lean,
   revision e518bbe, via RadiiFlow/SmoothLimit.lean at 25ea6b2.
   We apply them to the volume normalization on the orbit closure. -/
section Regularity

variable {E : Type*} [TopologicalSpace E] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T : Set (E × V)}
    {A B C : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]

private structure Regular (T : Set (E × V)) (f : E → V → A) : Prop where
  smooth : ∀ p ∈ T, ContDiffAt ℝ ∞ (f p.1) p.2
  cont : ∀ m : ℕ, ContinuousOn (fun p => iteratedFDeriv ℝ m (f p.1) p.2) T

variable {f : E → V → A} {g : E → V → B}

private lemma Regular.der (hf : Regular T f) :
    Regular T (fun y => fderiv ℝ (f y)) := by
  refine ⟨fun p hp => (hf.smooth p hp).fderiv_right (by simp), fun m => ?_⟩
  have H := (continuousMultilinearCurryRightEquiv' ℝ m V A).continuous.comp_continuousOn
    (hf.cont (m+1))
  simpa only [iteratedFDeriv_succ_eq_comp_right, Function.comp_def,
    LinearIsometryEquiv.apply_symm_apply] using H

private lemma Regular.val (hf : Regular T f) : ContinuousOn (fun p => f p.1 p.2) T := by
  have H := (continuousMultilinearCurryFin0 ℝ V A).continuous.comp_continuousOn (hf.cont 0)
  simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_def, LinearIsometryEquiv.apply_symm_apply] using H

private lemma Regular.bilin (hf : Regular T f) (hg : Regular T g) (L : A →L[ℝ] B →L[ℝ] C) :
    Regular T (fun y u => L (f y u) (g y u)) := by
  refine ⟨fun p hp => (L.contDiff.contDiffAt.comp _ (hf.smooth p hp)).clm_apply
    (hg.smooth p hp), fun m => ?_⟩
  induction m generalizing A B C with
  | zero =>
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    exact (continuousMultilinearCurryFin0 ℝ V C).symm.continuous.comp_continuousOn
      ((L.continuous.comp_continuousOn hf.val).clm_apply hg.val)
  | succ m ih =>
    have H := (ih hf hg.der (L.precompR V)).add (ih hf.der hg (L.precompL V))
    apply ((continuousMultilinearCurryRightEquiv' ℝ m V C).symm.continuous.comp_continuousOn H).congr
    intro p hp
    dsimp only
    rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, Function.comp_apply]
    congr 1
    have Hf := hf.smooth p hp
    have Hg := hg.smooth p hp
    have he : fderiv ℝ (fun u => L (f p.1 u) (g p.1 u)) =ᶠ[𝓝 p.2]
        fun u => L.precompR V (f p.1 u) (fderiv ℝ (g p.1) u) +
          L.precompL V (fderiv ℝ (f p.1) u) (g p.1 u) := by
      filter_upwards [(Hf.of_le (show 1 ≤ (∞ : ℕ∞ω) by simp)).eventually (by simp),
        (Hg.of_le (show 1 ≤ (∞ : ℕ∞ω) by simp)).eventually (by simp)] with u h₁ h₂
      exact (L.hasFDerivAt_of_bilinear (h₁.differentiableAt (by simp)).hasFDerivAt
        (h₂.differentiableAt (by simp)).hasFDerivAt).fderiv
    rw [(he.iteratedFDeriv (𝕜 := ℝ) m).eq_of_nhds]
    exact fun_iteratedFDeriv_add_apply
      (((L.precompR V).contDiff.contDiffAt.comp _ (Hf.of_le (by simp))).clm_apply
        (Hg.fderiv_right (by simp)))
      (((L.precompL V).contDiff.contDiffAt.comp _ (Hf.fderiv_right (by simp))).clm_apply
        (Hg.of_le (by simp)))

private lemma Regular.add {h : E → V → A} (hf : Regular T f) (hh : Regular T h) :
    Regular T (fun y u => f y u + h y u) := by
  refine ⟨fun p hp => (hf.smooth p hp).add (hh.smooth p hp), fun m => ?_⟩
  apply ((hf.cont m).add (hh.cont m)).congr
  exact fun p hp => fun_iteratedFDeriv_add_apply ((hf.smooth p hp).of_le (by simp))
    ((hh.smooth p hp).of_le (by simp))

private lemma Regular.fixed {h : V → A} (hh : ContDiff ℝ ∞ h) : Regular T (fun _ => h) :=
  ⟨fun _ _ => hh.contDiffAt, fun _ =>
    ((hh.continuous_iteratedFDeriv (by simp)).comp continuous_snd).continuousOn⟩

end Regularity

variable {n k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : Profile n} {p : ℝ} {Y : Set E} {A : SupportSpace E n k} {y : E}

private theorem reg (H : A.Bounds Y) :
    Regular (closure Y ×ˢ Metric.sphere (0 : Ambient n) 1) (fun x => extend (A.S x)) := by
  obtain ⟨K,hK,hs,hu⟩ := exists_compact_between (isCompact_sphere _ _) H.openSet H.contains
  have hb := A.closure_bounds H.openSet hK hu H.smooth H.bound
  refine ⟨fun p hp => (hb p.1 hp.1).1.contDiffAt (isOpen_interior.mem_nhds (hs hp.2)), ?_⟩
  exact Compactness.continuous_derivatives (f := fun x => extend (A.S x))
    isOpen_interior hs (fun w _ => (A.extend_continuous w).continuousOn)
    (fun x hx => (hb x hx).1) (fun m x hx => (hb x hx).2 m)

def Convergence {ι : Type*} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (l : Filter ι) (f : ι → Ambient n → V) (g : Ambient n → V) : Prop :=
  ∀ m : ℕ, TendstoUniformlyOn (fun t => iteratedFDeriv ℝ m (f t))
    (iteratedFDeriv ℝ m g) l (Metric.sphere (0 : Ambient n) 1)

omit [NormedSpace ℝ E] in
private theorem conv {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : E → Ambient n → V} (hr : Regular (closure Y ×ˢ Metric.sphere (0 : Ambient n) 1) f)
    {ι : Type*} {l : Filter ι} {z : ι → E} (hz : ∀ᶠ t in l, z t ∈ closure Y)
    (hy : y ∈ closure Y) (ht : Tendsto z l (𝓝 y)) :
    Convergence l (fun t => f (z t)) (f y) := by
  have htk : Tendsto z l (𝓝[closure Y] y) := tendsto_nhdsWithin_iff.mpr
    ⟨ht,hz⟩
  intro m
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨U, hU, h⟩ := (isCompact_sphere (0 : Ambient n) 1).mem_uniformity_of_prod
    (f := fun w => iteratedFDeriv ℝ m (f w)) (hr.cont m) hy (Metric.dist_mem_uniformity hε)
  filter_upwards [htk.eventually hU] with t htu
  intro w hw
  rw [dist_comm]
  exact h _ htu w hw

def SmoothLimit {ι : Type*} (l : Filter ι) (s : ι → C(Sphere n,ℝ)) (h : C(Sphere n,ℝ)) :=
  Convergence l (fun i => extend (s i)) (extend h) ∧
  Convergence l (fun i => inverseGauss (s i)) (inverseGauss h)

/-- Convergence in all spatial derivatives of the volume-normalized
support functions and the corresponding inverse Gauss maps. -/
theorem smooth_limit {ι : Type*} {l : Filter ι} {hn : 0 < n}
    {X : Set (Spherical.Space n)} {x : Spherical.Space n} {u : ι → Spherical.Space n}
    (H : (Model n hn).Bounds X) (hy : x ∈ closure X)
    (hz : ∀ᶠ i in l, u i ∈ closure X) (ht : Tendsto u l (𝓝 x)) :
    SmoothLimit l (fun i => normalized (Spherical.Space.S n (u i)))
      (normalized (Spherical.Space.S n x)) := by
  let T := closure X ×ˢ Metric.sphere (0 : Ambient n) 1
  have hr := reg H
  have hs : Regular T (fun w => extend (normalized (Spherical.Space.S n w))) := by
    refine ⟨fun p hp => ?_,fun m => ?_⟩
    · rw [normalized,Spherical.Space.extend_smul]
      exact contDiffAt_const.smul (hr.smooth p hp)
    · have hcont : ContinuousOn (fun w : Spherical.Space n × Ambient n =>
          dilation (Spherical.Space.S n w.1)) T :=
        (dilation_cont H).comp continuous_fst.continuousOn (fun _ hw => hw.1)
      apply (hcont.smul (hr.cont m)).congr
      intro w hw
      dsimp only
      rw [normalized,Spherical.Space.extend_smul]
      exact iteratedFDeriv_const_smul_apply ((hr.smooth w hw).of_le (by simp))
  refine ⟨conv (z := u) hs hz hy ht,?_⟩
  have hu : Regular T (fun _ u => u) := Regular.fixed contDiff_id
  let L : (Ambient n →L[ℝ] ℝ) →L[ℝ] Ambient n :=
    (toDual ℝ (Ambient n)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hL : Regular T (fun _ _ => L) := Regular.fixed contDiff_const
  have hg := hL.bilin hs.der (ContinuousLinearMap.apply ℝ (Ambient n) |>.flip)
  have hc := hs.der.bilin hu (ContinuousLinearMap.apply ℝ ℝ |>.flip)
  let M := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] Ambient n →L[ℝ] Ambient n)
  have hx : Regular T (fun w u => inverseGauss (normalized (Spherical.Space.S n w)) u) := by
    simp only [inverseGauss, sub_eq_add_neg]
    exact (hs.bilin hu M).add (hg.add (hc.bilin hu (-M)))
  exact conv (z := u) hx hz hy ht

end UnifiedFlow


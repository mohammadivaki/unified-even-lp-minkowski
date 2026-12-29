module
public import UnifiedFlow.Moment
public import PaperLib.Geometry.Convex.SmoothBody
public import PaperLib.Geometry.Convex.DualCurvature.Basic
public import PaperLib.Geometry.Convex.PolarSection
public import PaperLib.Geometry.Convex.RadialArea
public import ChristoffelMinkowski.CentroidInclusion

@[expose] public section
noncomputable section

open Set Filter Topology MeasureTheory Metric Module
open scoped RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow

namespace UnifiedFlow
namespace Bounds
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

omit [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] in
private theorem norm_bound {x : E} (e : OrthonormalBasis (Fin (finrank ℝ E)) ℝ E)
    (h : ∀ i, |⟪e i,x⟫| ≤ 1) : ‖x‖ ≤ (finrank ℝ E : ℝ) := by
  calc
    ‖x‖ = ‖∑ i, e.repr x i • e i‖ := by rw [e.sum_repr]
    _ ≤ ∑ i, ‖e.repr x i • e i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin (finrank ℝ E), (1 : ℝ) := Finset.sum_le_sum fun i _ => by
      simpa only [norm_smul,e.norm_eq_one,Real.norm_eq_abs,e.repr_apply_apply,mul_one] using h i
    _ = _ := by simp

private theorem image_bound (A : E →ₗ[ℝ] E) (K : ConvexBody E)
    (h : ∀ x ∈ K, ‖A x‖ ≤ (finrank ℝ E : ℝ)) :
    |A.det| * volume.real (K : Set E) ≤
      volume.real (closedBall (0 : E) (finrank ℝ E : ℝ)) := by
  have hs : A '' (K : Set E) ⊆ closedBall (0 : E) (finrank ℝ E : ℝ) := by
    rintro _ ⟨x,hx,rfl⟩
    rw [mem_closedBall,dist_zero_right]
    exact h x hx
  have hle := measureReal_mono (μ := volume) hs (isCompact_closedBall _ _).measure_lt_top.ne
  rwa [measureReal_def, Measure.addHaar_image_linearMap, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _)] at hle

/-- A dimension-dependent upper bound for the volume product suffices in the
diameter estimate. Use dual coordinates of an Auerbach basis for the body and
its polar. -/
theorem volume_product (K : ConvexBody E) (hK : (0 : E) ∈ interior (K : Set E))
    (hs : K.IsOriginSymmetric) :
    volume.real (K : Set E) * volume.real (K.polarBody hK : Set E) ≤
      volume.real (closedBall (0 : E) (finrank ℝ E : ℝ)) ^ 2 := by
  classical
  obtain ⟨b,f,hb,hf,hdual,_⟩ := K.exists_auerbach_basis hs hK
  let e := stdOrthonormalBasis ℝ E
  let A := b.equiv e.toBasis (Equiv.refl _)
  let B : E →ₗ[ℝ] E := A.symm
  have he (i) : A (b i) = e i := b.equiv_apply i e.toBasis (Equiv.refl _)
  have hc (i) (x : E) : ⟪e i,A x⟫ = f i x := by
    have hu : (innerₗ E (e i)).comp A.toLinearMap = (f i).toLinearMap := by
      apply b.ext
      intro j
      change ⟪e i,A (b j)⟫ = f i (b j)
      rw [he,hdual]
      split
      · subst j
        rw [real_inner_self_eq_norm_sq,e.norm_eq_one,one_pow]
      · exact e.inner_eq_zero ‹_›
    exact LinearMap.congr_fun hu x
  have h₁ := image_bound A.toLinearMap K (fun x hx =>
    norm_bound e (fun i => (hc i x).symm ▸ hf i x hx))
  have h₂ := image_bound (LinearMap.adjoint B) (K.polarBody hK) (by
    intro x hx
    apply norm_bound e
    intro i
    have him : B (e i) = b i := by rw [← he]; exact A.symm_apply_apply _
    rw [LinearMap.adjoint_inner_right,him]
    have hi : b i ∈ K := by
      have hh := (gauge_le_one_iff_mem_closure K.convex
        (mem_interior_iff_mem_nhds.mp hK)).mp (hb i).le
      rwa [K.isCompact.isClosed.closure_eq] at hh
    have hm := ConvexBody.mem_polarBody.mp hx
    have hl := hm _ (hs.neg_mem hi)
    rw [inner_neg_left] at hl
    exact abs_le.mpr ⟨neg_le.mp hl,hm _ hi⟩)
  have hdet : (LinearMap.adjoint B).det = B.det := by
    rw [← LinearMap.det_toMatrix e.toBasis, LinearMap.toMatrix_adjoint,
      Matrix.det_conjTranspose,LinearMap.det_toMatrix,star_trivial]
  rw [hdet] at h₂
  have hdet' : A.toLinearMap.det * B.det = 1 := by
    rw [← LinearMap.det_comp, show A.toLinearMap.comp B = LinearMap.id by
      ext x; exact A.apply_symm_apply x,LinearMap.det_id]
  have h := mul_le_mul h₁ h₂ (by positivity) measureReal_nonneg
  rw [mul_mul_mul_comm,← abs_mul,hdet',abs_one,one_mul,← sq] at h
  exact h


variable {n : ℕ} {K : ConvexBody (Ambient n)} {s : Profile n}

/-- The support function of the difference body is the width. -/
theorem width_eq (hs : Support.IsSupport K s) (u : Sphere n) :
    (K + -K).innerSupportFun u.val = Support.width s u := by
  have he (v : Sphere n) : K.innerSupportFun v.val = s v := by
    refine le_antisymm (ConvexBody.innerSupportFun_le_iff.mpr (fun x hx => hs.inner_le hx v)) ?_
    obtain ⟨x,hx,he⟩ := (hs v).1
    rw [← he]
    exact ConvexBody.inner_le_innerSupportFun _ hx
  rw [ConvexBody.innerSupportFun_add,ConvexBody.innerSupportFun_neg,he]
  exact congrArg (s u + ·) (he (-u))

theorem polar_volume (hK : (0 : Ambient n) ∈ interior (K : Set (Ambient n))) :
    (∫ u : Sphere n, K.innerSupportFun u.val ^ (-((n:ℝ)+1)) ∂dω n) =
      ((n:ℝ)+1) * volume.real (K.polarBody hK : Set (Ambient n)) := by
  let L := K.polarBody hK
  have hL : Convex.IsStarBody (L : Set (Ambient n)) :=
    Convex.isStarBody_of_isCompact_convex L.isCompact L.convex
      (K.zero_mem_interior_polarBody hK)
  rw [← Convex.dualMixedVolume_zero_eq_volumeReal (K : Set (Ambient n)) hL,
    Convex.dualMixedVolume_def,finrank_euclideanSpace_fin,Nat.cast_add,Nat.cast_one,
    ← mul_assoc, mul_inv_cancel₀ (by positivity),one_mul]
  apply integral_congr_ae
  filter_upwards with u
  have hne : u.val ≠ 0 := by
    intro he
    have hu := u.property
    simp [he] at hu
  rw [Real.rpow_zero,one_mul,sub_zero,K.radialFun_polarBody_eq_inv_innerSupportFun hK hne,
    Real.rpow_neg ((ConvexBody.innerSupportFun_pos_iff hK).mpr hne).le,
    Real.inv_rpow ((ConvexBody.innerSupportFun_pos_iff hK).mpr hne).le]

def polarBound (n : ℕ) (a : ℝ) :=
  ((n:ℝ)+1) * (volume.real (closedBall (0 : Ambient n) ((n:ℝ)+1)) ^ 2 / a)

/-- The upper polar-volume estimate used in the proof of the diameter bound.
It depends on the lower volume bound alone. -/
theorem width_polar_bound {a : ℝ} (ha : 0 < a) (hv : a ≤ volume.real (K : Set (Ambient n)))
    (hK : (0 : Ambient n) ∈ interior (K : Set (Ambient n))) (hs : Support.IsSupport K s) :
    (∫ u, Support.width s u ^ (-((n:ℝ)+1)) ∂dω n) ≤ polarBound n a := by
  let Q := K + -K
  have hsub : (K : Set (Ambient n)) ⊆ Q := by
    intro x hx
    exact ⟨x,hx,0,ConvexBody.mem_neg.mpr (by rw [neg_zero]; exact interior_subset hK),add_zero x⟩
  have hQ := interior_mono hsub hK
  have hsym : Q.IsOriginSymmetric := by
    rw [ConvexBody.isOriginSymmetric_def]
    rintro _ ⟨x,hx,y,hy,rfl⟩
    exact ⟨-y,ConvexBody.mem_neg.mp hy,-x,ConvexBody.mem_neg.mpr (by simpa using hx),
      by rw [neg_add_rev]⟩
  have hvQ := hv.trans (measureReal_mono hsub Q.isCompact.measure_lt_top.ne)
  simp_rw [← width_eq hs]
  rw [polar_volume hQ]
  unfold polarBound
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [le_div_iff₀' ha]
  have h := volume_product Q hQ hsym
  rw [finrank_euclideanSpace_fin,Nat.cast_add,Nat.cast_one] at h
  exact (mul_le_mul_of_nonneg_right hvQ measureReal_nonneg).trans h

end Bounds
end UnifiedFlow

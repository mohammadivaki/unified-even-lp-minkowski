module

public import CurvatureImageIterations.ConvexGeometry.MixedVolumeBridge
public import ExtraPaperLib.Geometry.Symmetrization.Basic
public import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

/-! # Orthogonal invariance of the measure on the sphere -/

open scoped RealInnerProductSpace Pointwise Topology ENNReal NNReal
open Set Metric Filter MeasureTheory

namespace CurvatureImageIterations

noncomputable section

/-! ### Orthogonal invariance of `sphereMeasure n` -/

/-- Homeomorphism of `Sphere n` induced by a linear isometry equivalence `T : E n ≃ₗᵢ[ℝ] E n`. -/
def sphereHomeomorphOfLinearIsometryEquiv {n : ℕ} (T : E n ≃ₗᵢ[ℝ] E n) :
    Sphere n ≃ₜ Sphere n where
  toFun u := ⟨T u.1, by simp [mem_sphere_zero_iff_norm.mp u.2]⟩
  invFun u := ⟨T.symm u.1, by simp [mem_sphere_zero_iff_norm.mp u.2]⟩
  left_inv u := by ext; simp
  right_inv u := by ext; simp
  continuous_toFun := (T.continuous.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := (T.symm.continuous.comp continuous_subtypeVal).subtype_mk _

/-- Every linear isometry equivalence `T : E n ≃ₗᵢ[ℝ] E n` preserves `sphereMeasure n`. -/
theorem measurePreserving_sphere_of_linearIsometryEquiv {n : ℕ} (T : E n ≃ₗᵢ[ℝ] E n) :
    MeasurePreserving (sphereHomeomorphOfLinearIsometryEquiv T) (sphereMeasure n) (sphereMeasure n) := by
  let e := sphereHomeomorphOfLinearIsometryEquiv T
  refine ⟨e.continuous.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply e.continuous.measurable hs, sphereMeasure,
    Measure.toSphere_apply' _ (e.continuous.measurable hs),
    Measure.toSphere_apply' _ hs]
  congr 1
  have hset : Set.Ioo (0 : ℝ) 1 • (Subtype.val '' (e ⁻¹' s)) =
      T ⁻¹' (Set.Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
    ext x
    simp only [Set.mem_image, Set.mem_preimage, Set.mem_smul]
    constructor
    · rintro ⟨t, ht, _, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨t, ht, T u.1, ⟨e u, hu, rfl⟩, (map_smul T t u.1).symm⟩
    · rintro ⟨t, ht, _, ⟨u, hu, rfl⟩, hTx⟩
      refine ⟨t, ht, T.symm u.1, ⟨e.symm u, ?_, rfl⟩, ?_⟩
      · simpa [e, sphereHomeomorphOfLinearIsometryEquiv] using hu
      · apply T.injective
        rw [map_smul, T.apply_symm_apply, hTx]
  rw [hset]
  exact T.measurePreserving.measure_preimage_emb T.toHomeomorph.measurableEmbedding _

end
end CurvatureImageIterations

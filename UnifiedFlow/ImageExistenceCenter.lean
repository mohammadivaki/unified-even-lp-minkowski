module

public import ChristoffelMinkowski.CentroidLimit
public import RadiiFlow.Basic
public import CurvatureImageIterations.ConvexGeometry.MixedVolumeBridge
public import PaperLib.Geometry.Convex.MixedVolume.MinkowskiPolytope

/-! # The centroid normalization

Equality of the surface area measures determines the body up to translation.
Equality of the centroids fixes the translation.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow

namespace UnifiedFlow.Image

variable {n : ℕ} {K L : ConvexBody (Ambient n)}

open CurvatureImageIterations (translate translate_eq_vadd supportOnSphere
  continuous_supportOnSphere abs_supportOnSphere_sub_le_dist)

def center (K : ConvexBody (Ambient n)) : Ambient n :=
  centroid (K : Set (Ambient n))

theorem center_translate (hK : (interior (K : Set (Ambient n))).Nonempty) (v : Ambient n) :
    center (v +ᵥ K) = center K + v := by
  rw [← translate_eq_vadd]
  exact centroid_translate K.isCompact hK v

theorem interior_translate (hK : (interior (K : Set (Ambient n))).Nonempty) (v : Ambient n) :
    (interior ((v +ᵥ K : ConvexBody (Ambient n)) : Set (Ambient n))).Nonempty := by
  obtain ⟨x,hx⟩ := hK
  rw [← translate_eq_vadd]
  refine ⟨x + v, CurvatureImageIterations.mem_interior_of_hasOriginInInterior_translate_neg ?_⟩
  rw [CurvatureImageIterations.translate_translate, show v + -(x + v) = -x by abel]
  exact CurvatureImageIterations.hasOriginInInterior_translate_neg hx

private def support (K : ConvexBody (Ambient n)) : C(Sphere n, ℝ) :=
  ⟨supportOnSphere K, continuous_supportOnSphere K⟩

private theorem body_support (K : ConvexBody (Ambient n)) :
    Approximation.body (support K) = (K : Set (Ambient n)) := by
  ext x
  exact CurvatureImageIterations.mem_iff_forall_inner_le_supportOnSphere.symm

private theorem support_continuous : Continuous (support (n := n)) := by
  have hlip : LipschitzWith 1 (support (n := n)) := by
    refine LipschitzWith.of_dist_le_mul fun K L => ?_
    rw [NNReal.coe_one, one_mul, ContinuousMap.dist_le dist_nonneg]
    exact fun u => Real.dist_eq _ _ ▸ abs_supportOnSphere_sub_le_dist K L u
  exact hlip.continuous

theorem center_tendsto {ι : Type*} {l : Filter ι} {B : ι → ConvexBody (Ambient n)}
    (hK : (interior (K : Set (Ambient n))).Nonempty) (hlim : Tendsto B l (𝓝 K)) :
    Tendsto (fun i => center (B i)) l (𝓝 (center K)) := by
  have h := continuousAt_centroid (support K) (by rwa [body_support])
  have ht := h.tendsto.comp (support_continuous.continuousAt.tendsto.comp hlim)
  simpa only [Function.comp_def, body_support, center] using ht

theorem center_continuousAt (hK : (interior (K : Set (Ambient n))).Nonempty) :
    ContinuousAt center K :=
  center_tendsto hK (B := id) tendsto_id

theorem unique (hn : 0 < n) (hK : (interior (K : Set (Ambient n))).Nonempty)
    (hL : (interior (L : Set (Ambient n))).Nonempty)
    (harea : ConvexBody.areaMeasure n K = ConvexBody.areaMeasure n L)
    (hcenter : center K = center L) : K = L := by
  obtain ⟨v,hv⟩ := ConvexBody.exists_vadd_eq_of_areaMeasure_eq (by omega : 2 ≤ n+1)
    hK hL harea
  rw [← hv, center_translate hK v] at hcenter
  have h : v = 0 := (add_left_cancel (hcenter.symm.trans (add_zero _).symm))
  rw [h, zero_vadd] at hv
  exact hv

/-- Translations vary continuously with the vector and the convex body. -/
theorem translate_tendsto {ι : Type*} {l : Filter ι} {B : ι → ConvexBody (Ambient n)}
    {w : ι → Ambient n} {v : Ambient n} (hw : Tendsto w l (𝓝 v))
    (hB : Tendsto B l (𝓝 K)) :
    Tendsto (fun i => w i +ᵥ B i) l (𝓝 (v +ᵥ K)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hsum : Tendsto (fun i => dist (B i) K + dist (w i) v) l (𝓝 0) := by
    simpa using (hB.dist (tendsto_const_nhds (x := K))).add
      (hw.dist (tendsto_const_nhds (x := v)))
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) hsum
  rw [← translate_eq_vadd, ← translate_eq_vadd]
  apply CurvatureImageIterations.dist_le_of_abs_supportOnSphere_sub_le (by positivity)
  intro u
  unfold supportOnSphere
  rw [CurvatureImageIterations.supportFn_translate, CurvatureImageIterations.supportFn_translate,
    add_sub_add_comm, ← inner_sub_left]
  refine (abs_add_le _ _).trans (add_le_add (abs_supportOnSphere_sub_le_dist (B i) K u) ?_)
  simpa [dist_eq_norm, mem_sphere_zero_iff_norm.mp u.property] using
    abs_real_inner_le_norm (w i - v) u.val

end UnifiedFlow.Image

module

public import UnifiedFlow.Limit
public import UnifiedFlow.PolarBody
public import ChristoffelMinkowski.PaperLimit

/-! # The bodies in Section 4.1 and the curvature function of the limit -/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory InnerProductSpace
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow RadiiFlow.Motion

namespace UnifiedFlow

variable {n : ℕ} {p c : ℝ} {D : Set ℝ} {g : Profile n}
    {Z L : Surface n} {X : ℝ → Surface n}
    {ν : ℝ → Sphere n → Sphere n} {K : ConvexBody (Ambient n)}

namespace Hausdorff

/-- K is the strictly convex body enclosed by the image of Z. -/
structure Encloses (Z : Surface n) (K : ConvexBody (Ambient n)) : Prop where
  frontier_eq : range Z = frontier (K : Set (Ambient n))
  inside : (0 : Ambient n) ∈ interior (K : Set (Ambient n))
  smooth : K.IsSmoothStrictlyConvex
  support : K.innerSupportFun = extend (Embedding.support Z)
  volume : MeasureTheory.volume.real (K : Set (Ambient n)) = V (Embedding.support Z)

theorem body_of (hZ : InitialHypersurface Z) (hp : ∀ u, 0 < Embedding.support Z u) :
    Encloses Z (Paper.bodyOf hZ) := by
  refine ⟨hZ.strictInitial.boundary.2.2.2,?_,?_,?_,rfl⟩
  · apply (Approximation.mem_interior_iff (Embedding.support Z).continuous).mpr
    intro u
    simpa [Homotopy.gap] using hp u
  · rw [ConvexBody.isSmoothStrictlyConvex_def]
    have h := Paper.bodyOf_smooth hZ
    exact ⟨h,Introduction.Area.isC2Plus_of_prescribed (h.of_le (by simp))
      (Paper.bodyOf_prescribed n hZ)⟩
  · funext x
    by_cases hx : x = 0
    · simp [hx,Spherical.extend,ConvexBody.innerSupportFun_zero]
    let u : Directions n := ⟨‖x‖⁻¹ • x,by simp [norm_smul,hx]⟩
    have hu : ‖x‖ • u.val = x := smul_inv_smul₀ (norm_ne_zero_iff.mpr hx) _
    have h := (Paper.bodyOf hZ).innerSupportFun_smul_of_nonneg u.val (norm_nonneg x)
    rw [hu,Paper.bodyOf_support] at h
    rw [Spherical.extend,dite_eq_right hx]
    exact h

theorem volume_pos (hZ : InitialHypersurface Z) : 0 < V (Embedding.support Z) := by
  change 0 < volume.real (Paper.bodyOf hZ : Set (Ambient n))
  exact ENNReal.toReal_pos (Measure.measure_pos_of_nonempty_interior volume
    (Paper.bodyOf_full hZ)).ne' (Paper.bodyOf hZ).isCompact.measure_lt_top.ne

theorem density (hZ : InitialHypersurface Z) :
    HasDensity n (Embedding.support Z) (Paper.density n Z) := by
  intro u
  obtain ⟨r,hr,he⟩ := (Paper.density_principal n hZ).1 u
  exact ⟨r,hr,by rw [sigma,Nat.choose_self,Nat.cast_one,div_one,he]⟩

theorem rescale_volume (hZ : InitialHypersurface Z) (hp : ∀ u, 0 < Embedding.support Z u) :
    V (Embedding.support (rescale Z)) = ball n := by
  have hh : Newton.Smooth (extend (Embedding.support Z)) := by
    rw [← (body_of hZ hp).support]
    exact fun u => (Paper.bodyOf_smooth hZ).contDiffAt
      (isClosed_singleton.isOpen_compl.mem_nhds (norm_ne_zero_iff.mp (by simp)))
  obtain ⟨x,hx⟩ := Space.lift _ hh
  have he : ⇑(Spherical.Space.S n x) = Embedding.support Z := by rw [hx]
  have hv := volume_pos hZ
  rw [support_rescale hv,← hx]
  have hd := density hZ
  rw [← he] at hd hp hv
  exact (V_scale (x:=x) hp hd (dilation_pos hv)).trans (dilation_pow hv)

/-- The normalized body is the dilation of the enclosed body by
(V(B)/V(K))^(1/(n+1)). -/
structure Rescaled (Z : Surface n) (K : ConvexBody (Ambient n)) : Prop where
  original : ∃ J : ConvexBody (Ambient n), Encloses Z J ∧
    K = (ball n / volume.real (J : Set (Ambient n)))^(((n:ℝ)+1)⁻¹) • J
  enclosed : Encloses (rescale Z) K
  volume_eq : volume.real (K : Set (Ambient n)) = ball n

theorem rescaled (hZ : InitialHypersurface Z) (hp : ∀ u, 0 < Embedding.support Z u) :
    ∃ K : ConvexBody (Ambient n), Rescaled Z K := by
  have hv := volume_pos hZ
  have ha := dilation_pos hv
  have hz : InitialHypersurface (rescale Z) := Paper.scale_hypersurface ha hZ
  have hp' : ∀ u, 0 < Embedding.support (rescale Z) u := by
    rw [support_rescale hv]
    exact fun u => mul_pos ha (hp u)
  exact ⟨Paper.bodyOf hz,⟨Paper.bodyOf hZ,body_of hZ hp,Paper.bodyOf_dilate ha hZ⟩,
    body_of hz hp',(body_of hz hp').volume.trans (rescale_volume hZ hp)⟩

/-- The density of the surface area measure with respect to the round measure. -/
def curvatureFunction (K : ConvexBody (Ambient n)) (u : Sphere n) := (K.gaussCurvature u)⁻¹

/-- The geometric equation of Section 4.1. The curvature function is
both the reciprocal Gauss curvature and the density of area measure. -/
structure StationaryBody (p : ℝ) (g : Profile n) (L : Surface n)
    (K : ConvexBody (Ambient n)) (c : ℝ) : Prop where
  enclosed : Encloses L K
  volume_eq : volume.real (K : Set (Ambient n)) = ball n
  continuous : Continuous (curvatureFunction K)
  positive : ∀ u, 0 < curvatureFunction K u
  measure_eq : ConvexBody.areaMeasure n K = (dω n).withDensity
    (fun u => ENNReal.ofReal (curvatureFunction K u))
  pos : 0 < c
  equation : ∀ u : Sphere n, g u * K.innerSupportFun u.val ^ (1-p) * curvatureFunction K u = c

theorem stationary (hn : 0 < n) (H : Limit p g D X L c) :
    StationaryBody p g L (Paper.bodyOf H.smooth) c := by
  have h := body_of H.smooth H.equation.1
  let A : Polar.Body n := ⟨Paper.bodyOf H.smooth,hn,h.inside,h.smooth⟩
  have hd : HasDensity n (Embedding.support L) (curvatureFunction (Paper.bodyOf H.smooth)) := by
    have he : A.h = Embedding.support L := funext (Paper.bodyOf_support H.smooth)
    rw [← he]
    exact A.density
  have he := hd.unique (density H.smooth)
  refine ⟨h,h.volume.trans H.volume,by rw [he]; exact (Paper.density_principal n H.smooth).2,
    hd.pos le_rfl,?_,H.equation.2.1,?_⟩
  · rw [he]
    simpa only [Nat.choose_self,Nat.cast_one,one_smul] using Paper.areaOf (le_refl n) H.smooth
  · obtain ⟨σ,hσ,hc⟩ := H.equation.2.2
    intro u
    rw [Paper.bodyOf_support,hd.unique hσ]
    exact hc u

end Hausdorff
end UnifiedFlow

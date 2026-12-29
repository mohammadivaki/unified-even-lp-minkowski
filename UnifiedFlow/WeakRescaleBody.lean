module

public import UnifiedFlow.HausdorffC1
public import UnifiedFlow.ShortSolutions
public import UnifiedFlow.WeakMeasureLimit
public import PaperLib.Geometry.Convex.MixedVolume.SmoothVolume

@[expose] public section
noncomputable section
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
open RadiiFlow RadiiFlow.Motion RadiiFlow.Parabolic

namespace UnifiedFlow.WeakRescale

variable {n : ℕ} {p c : ℝ} {D : Set ℝ} {φ s : Ambient n → ℝ} {Z L : Surface n}
    {X : ℝ → Surface n} {ν : ℝ → Sphere n → Sphere n} {z : ℝ → Spherical.Space n}
    {a r : ℝ → ℝ} {hn : 0 < n} {g : Profile n}
    {B : ℝ → ConvexBody (Ambient n)} {K J : ConvexBody (Ambient n)}

set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 180000

/-- Support function restricted to the sphere. -/
def sh (K : ConvexBody (Ambient n)) : C(Sphere n,ℝ) :=
  ⟨_,Convex.continuous_innerSupportFun_sphere K⟩

theorem volume_eq (K : ConvexBody (Ambient n)) :
    V (sh K) = volume.real (K : Set (Ambient n)) := by
  change volume.real (Convex.wulffShape (fun u : Sphere n => K.innerSupportFun u.val)) = _
  rw [Convex.wulffShape_innerSupportFun_eq]

theorem volume_pos (h₀ : (0 : Ambient n) ∈ interior (K : Set (Ambient n))) :
    0 < V (sh K) := by
  rw [volume_eq]
  exact ENNReal.toReal_pos (Measure.measure_pos_of_nonempty_interior volume
    (show (interior (K : Set (Ambient n))).Nonempty from ⟨0,h₀⟩)).ne' K.isCompact.measure_lt_top.ne

theorem extend_sh (K : ConvexBody (Ambient n)) :
    extend (sh K) = K.innerSupportFun := by
  funext x
  by_cases hx : x = 0
  · simp [hx,Spherical.extend,ConvexBody.innerSupportFun_zero]
  let u : Sphere n := ⟨‖x‖⁻¹ • x,by simp [norm_smul,hx]⟩
  have hu : ‖x‖ • u.val = x := smul_inv_smul₀ (norm_ne_zero_iff.mpr hx) _
  have h := K.innerSupportFun_smul_of_nonneg u.val (norm_nonneg x)
  rw [hu] at h
  rw [Spherical.extend,dite_eq_right hx]
  exact h.symm

theorem enclosed_sh (h : Hausdorff.Encloses L K) : sh K = Embedding.support L := by
  ext u
  change K.innerSupportFun u.val = _
  rw [h.support,extend_dir]

theorem metric (K J : ConvexBody (Ambient n)) : dist (sh K) (sh J) = dist K J := by
  apply le_antisymm
  · rw [ContinuousMap.dist_le dist_nonneg]
    intro u
    change dist (K.innerSupportFun u.val) (J.innerSupportFun u.val) ≤ _
    rw [Real.dist_eq,abs_le]
    have h := WeakMeasure.support_bound J K u
    rw [dist_comm] at h
    exact ⟨by linarith,WeakMeasure.support_bound K J u⟩
  · refine Hausdorff.dist_le dist_nonneg (fun x hx => ?_)
    have hu : dist (sh K) (sh J) ≤ dist (sh K) (sh J) := le_rfl
    rw [ContinuousMap.dist_le dist_nonneg] at hu
    exact hu (⟨x,hx⟩ : Sphere n)

theorem normalized_tendsto (hK : Tendsto B atTop (𝓝 K))
    (h₀ : (0 : Ambient n) ∈ interior (K : Set (Ambient n))) :
    Tendsto (fun u => normalized (sh (B u))) atTop (𝓝 (normalized (sh K))) := by
  have h := tendsto_iff_dist_tendsto_zero.mp hK
  have hs : Tendsto (fun u => sh (B u)) atTop (𝓝 (sh K)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simpa only [metric] using h
  have hv : Tendsto (fun u => V (sh (B u))) atTop (𝓝 (V (sh K))) := by
    simp only [volume_eq]
    exact ConvexBody.continuous_volume_real.continuousAt.tendsto.comp hK
  have hd : Tendsto (fun u => dilation (sh (B u))) atTop (𝓝 (dilation (sh K))) :=
    (tendsto_const_nhds.div hv (volume_pos h₀).ne').rpow_const
      (Or.inl (div_pos (ball_pos _) (volume_pos h₀)).ne')
  exact hd.smul hs

theorem stationary (hn : 0 < n) (hL : InitialHypersurface L)
    (hv : V (Embedding.support L) = ball n) (hs : Soliton n p g (Embedding.support L) c) :
    Hausdorff.StationaryBody p g L (Paper.bodyOf hL) c := by
  have h := Hausdorff.body_of hL hs.1
  let A : Polar.Body n := ⟨Paper.bodyOf hL,hn,h.inside,h.smooth⟩
  have hd : HasDensity n (Embedding.support L) (Hausdorff.curvatureFunction (Paper.bodyOf hL)) := by
    have he : A.h = Embedding.support L := funext (Paper.bodyOf_support hL)
    rw [← he]
    exact A.density
  have he := hd.unique (Hausdorff.density hL)
  refine ⟨h,h.volume.trans hv,by rw [he]; exact (Paper.density_principal n hL).2,
    hd.pos le_rfl,?_,hs.2.1,?_⟩
  · rw [he]
    simpa only [Nat.choose_self,Nat.cast_one,one_smul] using Paper.areaOf (le_refl n) hL
  · obtain ⟨σ,hσ,hc⟩ := hs.2.2
    intro u
    rw [Paper.bodyOf_support,hd.unique hσ]
    exact hc u

/-- Dilate a smooth stationary limit to the volume of the unit ball,
and realize it as a hypersurface in the Gauss parametrization. -/
theorem realize (hn : 0 < n) (h₀ : (0 : Ambient n) ∈ interior (K : Set (Ambient n)))
    (hsm : K.IsSmoothStrictlyConvex)
    (hsol : Soliton n p g (fun u => K.innerSupportFun u.val) c) :
    ∃ (L : Surface n) (J : ConvexBody (Ambient n)) (d : ℝ),
      InitialHypersurface L ∧ Embedding.Outward L id ∧
      V (Embedding.support L) = ball n ∧ Soliton n p g (Embedding.support L) d ∧
      Embedding.support L = normalized (sh K) ∧ Hausdorff.StationaryBody p g L J d := by
  have hs : Newton.Smooth (extend (sh K)) := by
    rw [extend_sh]
    rw [ConvexBody.isSmoothStrictlyConvex_def] at hsm
    exact fun u => hsm.1.contDiffAt
      (isClosed_singleton.isOpen_compl.mem_nhds (norm_ne_zero_iff.mp (by simp)))
  obtain ⟨x,hx⟩ := Spherical.Space.lift _ hs
  have hv : 0 < V (sh K) := volume_pos h₀
  have ha := dilation_pos hv
  have hs' : Newton.Smooth (extend (normalized (sh K))) := by
    rw [normalized,← hx,← map_smul]
    exact Spherical.Space.smooth _
  have hs₀ : Soliton n p g (sh K) c := hsol
  have hs₁ : Soliton n p g (normalized (sh K)) (dilation (sh K) ^ (1+(n:ℝ)-p) * c) :=
    scale_soliton hs₀ ha
  obtain ⟨L,hL,hν,he,_⟩ := realized hs' hs₁
  have hV : V (Embedding.support L) = ball n := by
    rw [he,normalized,← hx]
    rw [← hx] at hv hs₀
    obtain ⟨hp,_,σ,hσ,_⟩ := hs₀
    exact (V_scale (x:=x) hp hσ (dilation_pos hv)).trans (dilation_pow hv)
  have he' : Soliton n p g (Embedding.support L) (dilation (sh K) ^ (1+(n:ℝ)-p) * c) :=
    by rw [he]; exact hs₁
  exact ⟨L,_,_,hL,hν,hV,he',he,stationary hn hL hV he'⟩

end UnifiedFlow.WeakRescale

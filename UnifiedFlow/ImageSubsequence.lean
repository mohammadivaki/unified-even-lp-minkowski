module

public import UnifiedFlow.FirstOrder
import PaperLib.Geometry.Convex.MixedVolume.SmoothVolume

/-! # The subsequence argument in §4.1

We first choose a subsequence at the fixed moment and regularize its
Hausdorff limit. The change to physical time and normalization by volume
then give C¹ convergence in radial parametrizations.
-/

@[expose] public section
noncomputable section

open Set Filter Topology MeasureTheory
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open RadiiFlow RadiiFlow.Motion RadiiFlow.Parabolic

namespace UnifiedFlow.Image

variable {n : ℕ} {hn : 0 < n} {p c : ℝ} {D : Set ℝ} {φ s : Ambient n → ℝ}
    {Z L : Surface n} {X : ℝ → Surface n} {ν : ℝ → Sphere n → Sphere n}
    {z : ℝ → Spherical.Space n} {a r : ℝ → ℝ} {g : Profile n}
    {K J : ConvexBody (Ambient n)}

set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 200000

/-- All the Hausdorff limits at the fixed moment solve the same equation
of measures. -/
def Identified (p : ℝ) (g : Profile n) (z : ℝ → Spherical.Space n) : Prop :=
  ∃ c > (0:ℝ), ∀ (w : ℕ → ℝ) (B : ℕ → ConvexBody (Ambient n))
    (K : ConvexBody (Ambient n)), (∀ i, 0 ≤ w i) → Tendsto w atTop atTop →
    (∀ i, ∀ u : Sphere n, (B i).innerSupportFun u.val = supp z (w i) u) →
    Tendsto B atTop (𝓝 K) → WeakCluster.Stationary p g c K

/-- The selected physical times increase to the maximal lifetime.
The radial parametrizations have the same images as the corresponding
normalized hypersurfaces. -/
structure C1Subsequence (p : ℝ) (g : Profile n) (D : Set ℝ) (X : ℝ → Surface n)
    (t : ℕ → D) (L : Surface n) (c : ℝ) : Prop where
  strict : StrictMono t
  time : Tendsto t atTop atTop
  smooth : InitialHypersurface L
  normal : Embedding.Outward L id
  volume : V (Embedding.support L) = ball n
  equation : Soliton n p g (Embedding.support L) c
  bodies : ∃ (B : D → ConvexBody (Ambient n)) (K : ConvexBody (Ambient n)),
    (∀ s : D, Hausdorff.Rescaled (X s.val) (B s)) ∧ Hausdorff.StationaryBody p g L K c ∧
    Tendsto (B ∘ t) atTop (𝓝 K)
  radial : ∃ (R : D → Ambient n → Ambient n) (Rlim : Ambient n → Ambient n),
    (∀ s : D, WeakRescale.RadialSurface (rescale (X s.val)) (R s)) ∧
    WeakRescale.RadialSurface L Rlim ∧ Hausdorff.C1 atTop (R ∘ t) Rlim
  converges : Hausdorff.C1 atTop
    (fun i => extend (Embedding.support (rescale (X (t i).val))))
    (extend (Embedding.support L))

private theorem physical_times (U : Unscale n p φ s z D a r) :
    ∃ t : ℕ → D, StrictMono t ∧ Tendsto t atTop atTop := by
  have he (i : ℕ) : ∃ t : D, r t.val = i := by
    have hi : (i:ℝ) ∈ r '' D := by rw [U.range]; exact Nat.cast_nonneg i
    obtain ⟨t,ht,hr⟩ := hi
    exact ⟨⟨t,ht⟩,hr⟩
  choose t ht using he
  refine ⟨t,?_,tendsto_atTop.2 fun u => ?_⟩
  · intro i j hij
    by_contra! h
    have h' := U.mono.monotoneOn (t j).prop (t i).prop h
    rw [ht,ht] at h'
    exact hij.not_ge (Nat.cast_le.mp h')
  · filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (r u.val))] with i hi
    by_contra! h
    have h' := U.mono (t i).prop u.prop h
    rw [ht] at h'
    exact h'.not_ge hi

private theorem solution (F : Start hn p φ s Z z)
    (hφ : Newton.Smooth φ) (hφ₀ : ∀ u : Sphere n, 0 < φ u.val)
    (U : Unscale n p φ s z D a r) (G : MaximalMotion n p (restrictSphere φ) Z D X ν)
    (h : ∀ t ∈ D, Motion.support X t = stretched a r (supp z) t) :
    Solution p (restrictSphere φ) Z D X ν := by
  obtain ⟨hmax,hfin,_⟩ := proposition_9_maximal hn hφ hφ₀ (Nonextendible.of_maximalMotion G)
  refine ⟨G,hfin,hmax,fun M => ?_⟩
  obtain ⟨l,R,hl,hh⟩ := F.bounds
  obtain ⟨t,ht,he⟩ := Started.unbounded U F.started hl (fun t ht u => (hh t ht u).1) M
  filter_upwards [eventually_ge_atTop (⟨t,ht⟩ : D)] with s hs
  rw [h _ s.prop]
  exact fun u => (he u).trans_le (increasing U.domain (Started.expands U F.started)
    hφ₀ u ht s.prop hs)

open WeakRescale

private theorem normalized_sequence {B : ℕ → ConvexBody (Ambient n)}
    (hK : Tendsto B atTop (𝓝 K))
    (h₀ : (0 : Ambient n) ∈ interior (K : Set (Ambient n))) :
    Tendsto (fun i => normalized (sh (B i))) atTop (𝓝 (normalized (sh K))) := by
  have hs : Tendsto (fun u => sh (B u)) atTop (𝓝 (sh K)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simpa only [metric] using tendsto_iff_dist_tendsto_zero.mp hK
  have hv : Tendsto (fun u => V (sh (B u))) atTop (𝓝 (V (sh K))) := by
    simp only [volume_eq]
    exact ConvexBody.continuous_volume_real.continuousAt.tendsto.comp hK
  have hd : Tendsto (fun u => dilation (sh (B u))) atTop (𝓝 (dilation (sh K))) :=
    (tendsto_const_nhds.div hv (WeakRescale.volume_pos h₀).ne').rpow_const
      (Or.inl (div_pos (ball_pos _) (WeakRescale.volume_pos h₀)).ne')
  exact hd.smul hs


private theorem physical_limit (hn : 0 < n) {t : ℕ → D}
    (mt : StrictMono t) (ht : Tendsto t atTop atTop)
    (hL : InitialHypersurface L) (hν : Embedding.Outward L id)
    (hv : V (Embedding.support L) = ball n) (he : Soliton n p g (Embedding.support L) c)
    {Q : D → ConvexBody (Ambient n)}
    (hQ : ∀ s : D, Hausdorff.Rescaled (X s.val) (Q s))
    (hJ : Hausdorff.StationaryBody p g L J c)
    (hq : Tendsto (Q ∘ t) atTop (𝓝 J)) :
    C1Subsequence p g D X t L c := by
  let Y : Polar.Body n := ⟨J,hn,hJ.enclosed.inside,hJ.enclosed.smooth⟩
  let P : D → Polar.Body n := fun s =>
    ⟨Q s,hn,(hQ s).enclosed.inside,(hQ s).enclosed.smooth⟩
  refine ⟨mt,ht,hL,hν,hv,he,⟨Q,J,hQ,hJ,hq⟩,
    ⟨fun s => (P s).Y,Y.Y,fun s => radial_surface (P s) (hQ s).enclosed,
      radial_surface Y hJ.enclosed,radial_C1 (P:=P ∘ t) (Y:=Y) hq⟩,?_⟩
  have H := Hausdorff.c1_of_hausdorff (B:=Q ∘ t) (fun i => (hQ (t i)).enclosed.smooth)
    hJ.enclosed.smooth hq
  simpa only [Function.comp_apply,(fun s => (hQ s).enclosed.support),hJ.enclosed.support] using H

/-- Selection along a prescribed increasing sequence of physical times.
No uniqueness theorem is used. -/
theorem from_physical_times (F : Start hn p φ s Z z)
    (hφ : Newton.Smooth φ) (hφ₀ : ∀ u : Sphere n, 0 < φ u.val)
    (U : Unscale n p φ s z D a r) (G : MaximalMotion n p (restrictSphere φ) Z D X ν)
    (h : ∀ t ∈ D, Motion.support X t = stretched a r (supp z) t)
    (hid : Identified p (restrictSphere φ) z) {t : ℕ → D}
    (mt : StrictMono t) (ht : Tendsto t atTop atTop) :
    ∃ (l : ℕ → ℕ) (L : Surface n) (c : ℝ), StrictMono l ∧
      C1Subsequence p (restrictSphere φ) D X (t ∘ l) L c ∧
      (Symmetric (Embedding.support Z) → Symmetric (restrictSphere φ) →
        (∀ t ∈ D, Symmetric (Motion.support X t)) ∧ Symmetric (Embedding.support L)) := by
  obtain ⟨c,hc,identify⟩ := hid
  let E := F.started.evolution
  choose B hB' using fun t : ℝ => WeakMeasure.exists_slice E (le_max_left 0 t)
  have hB (t : ℝ) (ht : 0 ≤ t) (u : Sphere n) :
      (B t).innerSupportFun u.val = supp z t u := by rw [hB',max_eq_right ht]
  let w := fun i => r (t i).val
  have hw (i) : 0 ≤ w i := U.maps (t i).prop
  have hwt : Tendsto w atTop atTop := (WeakRescale.end_time U).comp ht
  obtain ⟨x,R,hx,hh⟩ := F.bounds
  obtain ⟨K,l,ml,hK⟩ := WeakCluster.select hx hh hB hw
  have hpos : ∀ i, 0 ≤ (w ∘ l) i := fun i => hw (l i)
  have hsup (i : ℕ) (u : Sphere n) : ((B ∘ (w ∘ l)) i).innerSupportFun u.val =
      supp z ((w ∘ l) i) u := hB _ (hpos i) u
  have hstat := identify _ _ K hpos (hwt.comp ml.tendsto_atTop) hsup hK
  obtain ⟨hsm,hg⟩ := WeakRegularity.regular (p:=p) hn hstat.1 hc hφ hφ₀ hstat.2
  obtain ⟨_,hsol⟩ := WeakMeasure.soliton hn hstat.1 hsm E.posφ hc hg
  obtain ⟨L,J,d,hL,hν,hv,he,hs,hJ⟩ := WeakRescale.realize hn hstat.1 hsm hsol
  choose Q hQ using fun s : D =>
    Hausdorff.rescaled (G.flow.surface _ s.prop) (G.flow.positive _ s.prop)
  have hq (s) : sh (Q s) = normalized (sh (B (r s.val))) :=
    (enclosed_sh (hQ s).enclosed).trans (support_at F.started U G h hB s)
  have hj : sh J = normalized (sh K) := (enclosed_sh hJ.enclosed).trans hs
  have htn : Tendsto (Q ∘ (t ∘ l)) atTop (𝓝 J) := by
    have H := tendsto_iff_dist_tendsto_zero.mp (normalized_sequence hK hstat.1)
    rw [tendsto_iff_dist_tendsto_zero]
    simpa only [Function.comp_apply,w,← hq,← hj,metric] using H
  refine ⟨l,L,d,ml,physical_limit hn (mt.comp ml) (ht.comp ml.tendsto_atTop)
    hL hν hv he hQ hJ htn,?_⟩
  intro hz hgp
  have hy : ∀ s, 0 ≤ s → Symmetric (supp z s) :=
    parity hn le_rfl hφ hφ₀ (convex_Ici _) le_rfl (Trajectory.global F.started.flow)
      hgp (by rwa [F.support]) F.initial
  constructor
  · intro s hs
    rw [h s hs]
    intro u
    exact congrArg (a (r s) * ·) (hy _ (U.maps hs) u)
  · rw [hs]
    intro u
    exact congrArg (dilation (sh K) * ·) (WeakMeasure.symmetric hpos hsup hK hy u)

/-- Section 4.1 for all p ≠ 1 in the hypotheses of Theorems 1–3,
given the identification of every Hausdorff limit. -/
theorem section_4_1_subsequence (hn : 0 < n) (hp : -(n:ℝ)-1 < p) (hp1 : p ≠ 1)
    (hφ : Newton.Smooth φ) (hφ₀ : ∀ u : Sphere n, 0 < φ u.val)
    (hZ : InitialHypersurface Z) (h₀ : ∀ u, 0 < Embedding.support Z u)
    (had : Admissible p (restrictSphere φ) (Embedding.support Z))
    (hid : ∀ {s z}, Start hn p φ s Z z → p ≠ 1 → Identified p (restrictSphere φ) z) :
    ∃ D X ν t L c, Solution p (restrictSphere φ) Z D X ν ∧
      C1Subsequence p (restrictSphere φ) D X t L c ∧
      (Symmetric (Embedding.support Z) → Symmetric (restrictSphere φ) →
        (∀ t ∈ D, Symmetric (Motion.support X t)) ∧ Symmetric (Embedding.support L)) := by
  obtain ⟨s,z,F⟩ := start hn hp hφ hφ₀ hZ h₀ had
  obtain ⟨D,X,ν,G,a,r,U,h⟩ := start_motion F hφ hZ
  obtain ⟨t,mt,ht⟩ := physical_times U
  obtain ⟨l,L,c,_,hL,hs⟩ := from_physical_times F hφ hφ₀ U G h (hid F hp1) mt ht
  exact ⟨D,X,ν,t ∘ l,L,c,solution F hφ hφ₀ U G h,hL,hs⟩

end UnifiedFlow.Image

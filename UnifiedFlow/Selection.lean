module

public import UnifiedFlow.Hausdorff
public import UnifiedFlow.BoundsVolume
public import PaperLib.Geometry.Convex.Blaschke

/-! # The Hausdorff subsequence in §4.1 -/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow RadiiFlow.Motion

namespace UnifiedFlow
open Hausdorff Parabolic

variable {n : ℕ} {p c : ℝ} {D : Set ℝ} {g : Profile n}
    {Z L : Surface n} {X : ℝ → Surface n}
    {ν : ℝ → Sphere n → Sphere n} {φ s : Ambient n → ℝ}
    {z : ℝ → Spherical.Space n} {a r : ℝ → ℝ} {hn : 0 < n}

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 160000

/-- The selected sequence in §4.1. The conclusion about first
derivatives concerns this sequence itself. -/
def GeometricSubsequence (p : ℝ) (g : Profile n) (D : Set ℝ)
    (X : ℝ → Surface n) (L : Surface n) (c : ℝ) : Prop :=
  ∃ (B : D → ConvexBody (Ambient n)) (K : ConvexBody (Ambient n)),
    (∀ t, Rescaled (X t.val) (B t)) ∧ StationaryBody p g L K c ∧
    ∃ t : ℕ → D, StrictMono t ∧ Tendsto t atTop atTop ∧
      Tendsto (B ∘ t) atTop (𝓝 K) ∧
      C1 atTop (fun i => (B (t i)).innerSupportFun) K.innerSupportFun

namespace Path
variable (F : Path hn p φ s Z D X ν z a r)
include F

/-- Apply Blaschke selection to the bodies of volume V(B) using (4-1). -/
theorem blaschke {B : D → ConvexBody (Ambient n)} (hB : ∀ t, Rescaled (X t.val) (B t)) :
    ∃ (t : ℕ → D) (K : ConvexBody (Ambient n)), StrictMono t ∧
      Tendsto t atTop atTop ∧ Tendsto (B ∘ t) atTop (𝓝 K) := by
  obtain ⟨l,R,hl,hh⟩ := F.estimate_4_1
  obtain ⟨u⟩ := directions_nonempty n
  have h₀ := hh 0 F.flow.domain.initial u
  have hR : 0 < R := hl.trans_le (h₀.1.trans h₀.2)
  have hb (t : D) : (B t : Set (Ambient n)) ⊆ closedBall 0 R := by
    intro x hx
    have hi : x ∈ Approximation.body (Embedding.support (rescale (X t.val))) := by
      intro v
      have h := ConvexBody.inner_le_innerSupportFun v.val hx
      rw [(hB t).enclosed.support,extend_dir] at h
      exact h
    exact mem_closedBall_zero_iff.mpr (Approximation.body_norm_bound hi hR.le
      (fun v => (hh _ t.prop v).2))
  obtain ⟨t,mt,ht,_⟩ := F.sequence strictMono_id
  have hc := ConvexBody.isCompact_setOf_subset (isCompact_closedBall (0 : Ambient n) R)
  obtain ⟨K,_,i,mi,hi⟩ := hc.tendsto_subseq (x:=B ∘ t) (fun j => hb (t j))
  exact ⟨t ∘ i,K,mt.comp mi,ht.comp mi.tendsto_atTop,hi⟩

/-- Identify the Hausdorff limit by passing to a smooth subsequence
using the estimates of §4.2. The geometric argument for C¹ convergence
then applies to the whole subsequence chosen by Blaschke selection. -/
theorem section_4_1 :
    ∃ L c, Limit p (restrictSphere φ) D X L c ∧
      ((∀ t, 0 ≤ t → Symmetric (supp z t)) → Symmetric (Embedding.support L)) ∧
      (OneLimit hn p (restrictSphere φ) z → FullLimit D X (Embedding.support L)) ∧
      GeometricSubsequence p (restrictSphere φ) D X L c := by
  have M := F.flow.flow
  choose B hB using fun t : D => Hausdorff.rescaled (M.surface _ t.prop) (M.positive _ t.prop)
  obtain ⟨t,K,mt,ht,hK⟩ := F.blaschke hB
  obtain ⟨L,c,hL,hE,hf,l,ml,hs⟩ := F.limit_along mt ht
  have hJ := Hausdorff.stationary hn hL
  have h := Hausdorff.geometric_limit (fun i => (hB (t (l i))).enclosed) hJ.enclosed hs
  have he : K = Paper.bodyOf hL.smooth :=
    tendsto_nhds_unique (hK.comp ml.tendsto_atTop) h.bodies
  subst K
  exact ⟨L,c,hL,hE,hf,B,_,hB,hJ,t,mt,ht,hK,
    c1_of_hausdorff (fun i => (hB (t i)).enclosed.smooth) hJ.enclosed.smooth hK⟩

end Path
end UnifiedFlow

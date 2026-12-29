module

public import UnifiedFlow.Limit
public import UnifiedFlow.HausdorffC1

/-! # Section 4.1. Convergence of the volume-normalized convex bodies

The compact smooth orbit gives a subsequence and a stationary limit.
We identify its area measure, then pass from support functions to the
Hausdorff metric. The same argument applies to the whole flow when the
limit is unique. -/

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

def Subsequence (D : Set ℝ) (X : ℝ → Surface n) (B : D → ConvexBody (Ambient n))
    (L : Surface n) (K : ConvexBody (Ambient n)) : Prop :=
  ∃ t : ℕ → D, StrictMono t ∧ Tendsto t atTop atTop ∧
    GeometricLimit atTop (fun i => rescale (X (t i).val)) (fun i => B (t i)) L K

def Whole (D : Set ℝ) (X : ℝ → Surface n) (B : D → ConvexBody (Ambient n))
    (L : Surface n) (K : ConvexBody (Ambient n)) : Prop :=
  GeometricLimit atTop (fun t : D => rescale (X t.val)) B L K

end Hausdorff

open Hausdorff

/-- Each convergent sequence in the smooth limit theorem has the
geometric limit described in Section 4.1. -/
theorem Limit.hausdorff (hn : 0 < n) (H : Limit p g D X L c)
    (F : Motion.Solves n p g D X ν) :
    ∃ (B : D → ConvexBody (Ambient n)) (K : ConvexBody (Ambient n)),
      (∀ t : D, Rescaled (X t.val) (B t)) ∧ StationaryBody p g L K c ∧
      Subsequence D X B L K ∧ (FullLimit D X (Embedding.support L) → Whole D X B L K) := by
  choose B hB using fun t : D => Hausdorff.rescaled (F.surface _ t.prop) (F.positive _ t.prop)
  have hK := Hausdorff.stationary hn H
  obtain ⟨t,mt,ht,he⟩ := H.converges
  exact ⟨B,_,hB,hK,⟨t,mt,ht,geometric_limit (fun i => (hB (t i)).enclosed) hK.enclosed he⟩,
    fun hc => geometric_limit (fun i => (hB i).enclosed) hK.enclosed hc⟩

/-- Section 4.1, including the equation for the positive continuous
curvature function of the limit. The limit body contains the origin in
its interior and has the volume of the unit ball. -/
theorem Path.hausdorff_subsequence {hn : 0 < n} {φ s : Ambient n → ℝ}
    {z : ℝ → Spherical.Space n} {a r : ℝ → ℝ} (F : Path hn p φ s Z D X ν z a r) :
    ∃ (B : D → ConvexBody (Ambient n)) (K : ConvexBody (Ambient n)) (L : Surface n) (c : ℝ),
      (∀ t : D, Rescaled (X t.val) (B t)) ∧ StationaryBody p (restrictSphere φ) L K c ∧
      Subsequence D X B L K ∧ (OneLimit hn p (restrictSphere φ) z → Whole D X B L K) := by
  obtain ⟨L,c,hL,_,h⟩ := F.limit_surface
  obtain ⟨B,K,hB,hK,hs,hh⟩ := hL.hausdorff hn F.flow.flow
  exact ⟨B,K,L,c,hB,hK,hs,fun hu => hh (h hu)⟩

/-- The sequence of times may be prescribed in advance. We use the
compactness of the normalized trajectory at those times, and the same
entropy argument as for the smooth limit. -/
theorem Path.hausdorff_from_sequence {hn : 0 < n} {φ s : Ambient n → ℝ}
    {z : ℝ → Spherical.Space n} {a r : ℝ → ℝ} (F : Path hn p φ s Z D X ν z a r)
    {t : ℕ → D} (ht : Tendsto t atTop atTop) :
    ∃ (B : D → ConvexBody (Ambient n)) (K : ConvexBody (Ambient n)) (L : Surface n) (c : ℝ),
      (∀ s : D, Rescaled (X s.val) (B s)) ∧ StationaryBody p (restrictSphere φ) L K c ∧
      ∃ l : ℕ → ℕ, StrictMono l ∧ StrictMono (t ∘ l) ∧ Tendsto (t ∘ l) atTop atTop ∧
        GeometricLimit atTop (fun i => rescale (X (t (l i)).val)) (fun i => B (t (l i))) L K := by
  let : NoMaxOrder D := ⟨fun v => by
    obtain ⟨T,hT,hl,_⟩ := F.flow.domain.window.later _ v.prop
    exact ⟨⟨T,hT⟩,hl⟩⟩
  obtain ⟨j,hj,hj'⟩ := strictMono_subseq_of_tendsto_atTop ht
  have H := F.solution.estimates.some
  have hτ : Tendsto (fun i => r (t (j i)).val) atTop atTop :=
    F.end_time.comp (ht.comp hj.tendsto_atTop)
  obtain ⟨x,hx,he,i,hi,hu⟩ := UnifiedFlow.subsequence F.solution.evolution H hτ
    (fun m => F.time.maps (t (j m)).prop)
  have hs := scale_soliton he (dilation_pos (V_pos H hx))
  obtain ⟨L,hL,hν,heq,_⟩ := realized (normalized_smooth x) hs
  let l := j ∘ i
  have hl : StrictMono l := hj.comp hi
  have hm : StrictMono (t ∘ l) := hj'.comp hi
  have ht' := ht.comp hl.tendsto_atTop
  have hc : UnifiedFlow.SmoothLimit atTop
      (fun m => Embedding.support (rescale (X (t (l m)).val))) (Embedding.support L) := by
    rw [heq]
    exact F.limit (t := t ∘ l) hx hu
  have hh : ∃ c, Limit p (restrictSphere φ) D X L c :=
    ⟨_,hL,hν,by rw [heq]; exact normalized_volume H hx,by rw [heq]; exact hs,
      t ∘ l,hm,ht',hc⟩
  obtain ⟨c,hc'⟩ := hh
  have hK := Hausdorff.stationary hn hc'
  choose B hB using fun v : D => Hausdorff.rescaled (F.flow.flow.surface _ v.prop) (F.flow.flow.positive _ v.prop)
  exact ⟨B,_,L,c,hB,hK,l,hl,hm,ht',geometric_limit
    (fun m => (hB (t (l m))).enclosed) hK.enclosed hc⟩

end UnifiedFlow

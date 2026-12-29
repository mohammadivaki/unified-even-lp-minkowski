module

public import UnifiedFlow.Path

@[expose] public section
noncomputable section
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

open RadiiFlow
namespace UnifiedFlow
open RadiiFlow.Motion RadiiFlow.Orbit Parabolic
variable {n : ℕ} {p : ℝ} {D : Set ℝ} {φ s : Ambient n → ℝ} {Z : Surface n}
    {X : ℝ → Surface n} {ν : ℝ → Sphere n → Sphere n} {z : ℝ → Spherical.Space n}
    {a r : ℝ → ℝ} {hn : 0 < n} {g : Profile n}
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 180000

def FullLimit (D : Set ℝ) (X : ℝ → Surface n) (h : C(Sphere n,ℝ)) : Prop :=
  UnifiedFlow.SmoothLimit atTop (fun t : D => Embedding.support (rescale (X t.val))) h

def SubsequenceLimit (D : Set ℝ) (X : ℝ → Surface n) (h : C(Sphere n,ℝ)) : Prop :=
  ∃ t : ℕ → D, StrictMono t ∧ Tendsto t atTop atTop ∧
    UnifiedFlow.SmoothLimit atTop (fun i => Embedding.support (rescale (X (t i).val))) h

/-- Smooth strictly convex limit in the Gauss parametrization. -/
structure Limit (p : ℝ) (g : Profile n) (D : Set ℝ) (X : ℝ → Surface n)
    (L : Surface n) (c : ℝ) : Prop where
  smooth : InitialHypersurface L
  normal : Embedding.Outward L id
  volume : V (Embedding.support L) = ball n
  equation : Soliton n p g (Embedding.support L) c
  converges : SubsequenceLimit D X (Embedding.support L)

theorem normalized_smooth (x : Spherical.Space n) :
    Newton.Smooth (extend (normalized (Spherical.Space.S n x))) := by
  rw [normalized,← map_smul]
  exact Spherical.Space.smooth _

/-- Identify a stationary limit along a subsequence of the prescribed times. -/
theorem choice_of_limit (F : RadiiFlow.Orbit.Evolution hn p g z)
    (H : (Model n hn).Bounds (z '' Ici 0))
    {w : ℕ → ℝ} (hw : Tendsto w atTop atTop) (hw₀ : ∀ i, 0 ≤ w i) :
    ∃ x ∈ closure (z '' Ici 0), (∃ c, Soliton n p g (Spherical.Space.S n x) c) ∧
      (∃ l : ℕ → ℕ, StrictMono l ∧ Tendsto (fun i => z (w (l i))) atTop (𝓝 x)) ∧
      (OneLimit hn p g z → Tendsto z atTop (𝓝 x)) := by
  by_cases hu : OneLimit hn p g z
  · obtain ⟨x,hx,he,ht⟩ := F.convergence H hu
    exact ⟨x,hx,⟨_,he⟩,⟨id,strictMono_id,ht.comp hw⟩,fun _ => ht⟩
  obtain ⟨x,hx,he,ht⟩ := subsequence F H hw hw₀
  exact ⟨x,hx,⟨_,he⟩,ht,fun h => (hu h).elim⟩

namespace Path
variable (F : Path hn p φ s Z D X ν z a r)
include F

theorem limit_along {t : ℕ → D} (mt : StrictMono t) (ht : Tendsto t atTop atTop) :
    ∃ L c, Limit p (restrictSphere φ) D X L c ∧
      ((∀ t, 0 ≤ t → Symmetric (supp z t)) → Symmetric (Embedding.support L)) ∧
      (OneLimit hn p (restrictSphere φ) z → FullLimit D X (Embedding.support L)) ∧
      ∃ l : ℕ → ℕ, StrictMono l ∧
        UnifiedFlow.SmoothLimit atTop
          (fun i => Embedding.support (rescale (X (t (l i)).val))) (Embedding.support L) := by
  have H := F.solution.estimates.some
  obtain ⟨x,hx,⟨c,he⟩,⟨l,hl,hw⟩,hu⟩ := choice_of_limit F.solution.evolution H
    (F.end_time.comp ht) (fun i => F.time.maps (t i).prop)
  have hs := scale_soliton he (dilation_pos (V_pos H hx))
  obtain ⟨L,hL,hν,heq,_⟩ := realized (normalized_smooth x) hs
  have hlim : UnifiedFlow.SmoothLimit atTop
      (fun i => Embedding.support (rescale (X (t (l i)).val))) (Embedding.support L) := by
    rw [heq]
    exact F.limit (t := t ∘ l) hx hw
  refine ⟨L,_,⟨hL,hν,by rw [heq]; exact normalized_volume H hx,by rw [heq]; exact hs,
    t ∘ l,mt.comp hl,ht.comp hl.tendsto_atTop,hlim⟩,?_,?_,l,hl,hlim⟩
  · intro h
    rw [heq]
    intro u
    exact congrArg (dilation (Spherical.Space.S n x) * ·) (symmetric_limit h hx u)
  · intro h
    rw [heq]
    exact F.limit (t := id) hx ((hu h).comp F.end_time)

theorem limit_surface :
    ∃ L c, Limit p (restrictSphere φ) D X L c ∧
      ((∀ t, 0 ≤ t → Symmetric (supp z t)) → Symmetric (Embedding.support L)) ∧
      (OneLimit hn p (restrictSphere φ) z → FullLimit D X (Embedding.support L)) := by
  obtain ⟨t,mt,ht,_⟩ := F.sequence strictMono_id
  obtain ⟨L,c,hL,hE,hf,_⟩ := F.limit_along mt ht
  exact ⟨L,c,hL,hE,hf⟩

theorem symmetric (he : ∀ t, 0 ≤ t → Symmetric (supp z t)) :
    ∀ t ∈ D, Symmetric (Motion.support X t) := by
  intro t ht
  rw [F.repr t ht]
  intro u
  exact congrArg (a (r t) * ·) (he _ (F.time.maps ht) u)

end Path
end UnifiedFlow

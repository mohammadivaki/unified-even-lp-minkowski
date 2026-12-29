module

public import UnifiedFlow.FiniteDensity
public import UnifiedFlow.Estimates
public import UnifiedFlow.Expansion

@[expose] public section
noncomputable section
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

open RadiiFlow
namespace UnifiedFlow
open Motion Parabolic
variable {n : ℕ} {p a b t T c m M : ℝ} {D E : Set ℝ} {φ s : Ambient n → ℝ}
    {X Y : ℝ → Surface n} {ν μ : ℝ → Sphere n → Sphere n}
    {z : ℝ → Spherical.Space n} {H S : ℝ → Profile n}
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 180000

/-- Maximality for (1-1) means that there is no proper smooth extension
of the solution. No conclusion on the lifetime or size is included. -/
structure Nonextendible (p : ℝ) (g : Profile n) (D : Set ℝ)
    (X : ℝ → Surface n) (ν : ℝ → Sphere n → Sphere n) : Prop where
  domain : Lifetime D
  flow : Solves n p g D X ν
  maximal : ∀ {J Y μ}, Lifetime J → Solves n p g J Y μ → D ⊆ J →
    EqOn X Y D → EqOn ν μ D → J ⊆ D

namespace Nonextendible

variable (F : Nonextendible p (restrictSphere φ) D X ν)
include F

/-- The uniqueness of the flow with the initial parametrization gives
agreement on the lifetime of every competing solution. -/
theorem agrees (hφ : Newton.Smooth φ) (hp : ∀ u : Sphere n, 0 < φ u.val)
    (hE : Lifetime E) (G : Solves n p (restrictSphere φ) E Y μ) (hi : Y 0 = X 0) :
    E ⊆ D ∧ EqOn X Y E := by
  have he : E ⊆ D := by
    by_contra h
    obtain ⟨t,ht,ht'⟩ := Set.not_subset.mp h
    have hu : D ⊆ E := by
      intro r hr
      have hh := F.domain.slab hr
      apply (hE.slab ht).2
      exact ⟨hh.1,le_of_not_ge (fun htr => ht' (hh.2 ⟨(hE.slab ht).1,htr⟩))⟩
    obtain ⟨hx,hn⟩ := F.flow.unique (G.restrict hu) F.domain.window le_rfl hp hφ.cont hi.symm
    exact h (F.maximal hE G hu hx hn)
  exact ⟨he,((F.flow.restrict he).unique G hE.window le_rfl hp hφ.cont hi.symm).1⟩

open WindowEstimate in
theorem represents (hφ : Newton.Smooth φ) (hp : ∀ u : Sphere n, 0 < φ u.val)
    (hw : Motion.Window E) (hf : ExpandsOn n p (restrictSphere φ) E H S)
    (hs : ∀ t ∈ E, 0 < t → Local.SmoothOn t H)
    (hc : 0 < c) (hi : ∀ u, c * H 0 u = Motion.support X 0 u) (ht : t ∈ E) :
    ∃ τ ∈ D, ∀ u, c * H t u = Motion.support X τ u := by
  obtain ⟨b,hb,hb',hsub⟩ := hw.later t ht
  have hb₀ := (hw.nonneg _ ht).trans_lt hb'
  let J := Ico (0:ℝ) b
  have hJ : Lifetime J := Or.inr ⟨b,hb₀,rfl⟩
  have hj : J ⊆ E := Ico_subset_Icc_self.trans hsub
  let I := interval J n p c 0
  have hI : Lifetime I := WindowEstimate.domain hJ hJ.initial hc n p
  have hmap : MapsTo (clock n p c 0) I J := fun _ h => h.2
  have he := scales hc (hf.restrict hj) hmap
  have hsm (u) (hu : u ∈ I) (hu₀ : 0 < u) : Local.SmoothOn u (hbar p c 0 H) :=
    WindowEstimate.smooth hJ hJ.initial hc hu₀ (hmap hu) (fun _ hu => hs _ (hj hu))
  have hs₀ : hbar p c 0 H 0 = Embedding.support (X 0) := by
    funext u
    simpa [hbar,clock,Motion.support] using hi u
  obtain ⟨Y,μ,h₀,G,hy⟩ := Motion.reparametrize hI.window le_rfl he hsm
    (F.flow.surface _ F.domain.initial) hs₀
  obtain ⟨hsub',heq⟩ := F.agrees hφ hp hI G h₀
  let τ := t / WindowEstimate.rate n p c
  have hq : 0 < WindowEstimate.rate n p c := Real.rpow_pos_of_pos hc _
  have ht' : clock n p c 0 τ = t := by
    rw [clock,zero_add,mul_div_cancel₀ _ hq.ne']
  have hτ : τ ∈ I := ⟨div_nonneg (hw.nonneg _ ht) hq.le,by rw [ht']; exact ⟨hw.nonneg _ ht,hb'⟩⟩
  refine ⟨τ,hsub' hτ,fun u => ?_⟩
  have h₁ := congrFun (hy hτ) u
  rw [hbar,ht'] at h₁
  rw [Motion.support,heq hτ]
  exact h₁.symm

/-- Every normalized slice on a compact time interval is a dilation of
a slice of the original motion. -/
theorem represents_slab (hn : 0 < n) (hφ : Newton.Smooth φ)
    (hp : ∀ u : Sphere n, 0 < φ u.val) (G : Slab n p φ T z)
    (hc : 0 < c) (hi : ∀ u, c * supp z 0 u = Motion.support X 0 u)
    (ht : t ∈ Ico 0 T) :
    ∃ d ≥ c, ∃ τ ∈ D, ∀ u, d * supp z t u = Motion.support X τ u := by
  let _ : Nonempty (Sphere n) := directions_nonempty _
  have hT := ht.1.trans_lt ht.2
  let K := Icc (0:ℝ) T ×ˢ (univ : Set (Sphere n))
  have hcomp : IsCompact K := isCompact_Icc.prod isCompact_univ
  have cz : ContinuousOn (fun q : ℝ × Sphere n => (z q.1,q.2)) K :=
    (G.cont.comp (s := K) continuous_fst.continuousOn (fun _ hw => hw.1)).prodMk
      continuous_snd.continuousOn
  have ch : ContinuousOn (supp z).uncurry K :=
    (RadiiFlow.Orbit.joint (RadiiFlow.Orbit.Model n hn)).1.comp_continuousOn cz
  obtain ⟨a,ha,hl⟩ := hcomp.exists_forall_le' ch (fun w hw => ((G.eqn _ hw.1).2 w.2).1)
  obtain ⟨b,hb⟩ := hcomp.exists_bound_of_continuousOn ch
  have hh (s) (hs : s ∈ Ico 0 T) (u) : supp z s u ∈ Icc a b :=
    ⟨hl (s,u) ⟨Ico_subset_Icc_self hs,mem_univ _⟩,
      (Real.le_norm_self _).trans (hb (s,u) ⟨Ico_subset_Icc_self hs,mem_univ _⟩)⟩
  have hb' := hh t ht (Classical.arbitrary _)
  have f (s) (hs : s ∈ Ioo 0 T) : Slab n p φ s z := G.restrict hs.2.le (fun _ _ => rfl)
  obtain ⟨R,J,A,r,U⟩ := FiniteClock.expander hn hφ hp hT f ha (ha.trans_le (hb'.1.trans hb'.2)) hh
  obtain ⟨t',ht',rfl⟩ := show t ∈ r '' J by rwa [U.range]
  have hi' (u) : c * supp (FiniteClock.state A r z) 0 u = Motion.support X 0 u := by
    rw [FiniteClock.support,stretched,U.zero,U.start,one_mul,hi]
  obtain ⟨τ,hτ,he⟩ := F.represents hφ hp U.window (U.expands f)
    (fun _ => U.smooth hφ f) hc hi' ht'
  refine ⟨c * A (r t'),le_mul_of_one_le_right hc.le (U.bound _ ht).1,τ,hτ,fun u => ?_⟩
  rw [mul_assoc,← he,FiniteClock.support,stretched]

end Nonextendible
end UnifiedFlow

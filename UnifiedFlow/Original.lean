module

public import UnifiedFlow.Slices
public import UnifiedFlow.Lemma6
public import UnifiedFlow.Lemma7
public import UnifiedFlow.Curvature

@[expose] public section
noncomputable section
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

open RadiiFlow
namespace UnifiedFlow
open RadiiFlow.Motion RadiiFlow.Orbit Parabolic
variable {n : ℕ} {p t T : ℝ} {D : Set ℝ} {φ s : Ambient n → ℝ} {Z : Surface n}
    {X : ℝ → Surface n} {ν : ℝ → Sphere n → Sphere n} {z : ℝ → Spherical.Space n}
    {a r : ℝ → ℝ} {hn : 0 < n}
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 200000

def original (a r : ℝ → ℝ) (z : ℝ → Spherical.Space n) (t : ℝ) :=
  a (r t) • z (r t)

theorem support_original :
    supp (original a r z) = stretched a r (supp z) := by
  funext t u
  rw [supp,original,map_smul]
  rfl

private theorem smul_diff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℝ → ℝ} {y : ℝ → E} (hu : DifferentiableAt ℝ u t)
    (hy : DifferentiableAt ℝ y t) : DifferentiableAt ℝ (fun s => u s • y s) t := hu.smul hy

namespace Path
variable (F : Path hn p φ s Z D X ν z a r)
include F

theorem original_cont : ContinuousOn (original a r z) D :=
  (F.time.cont.comp F.time.inverse_cont F.time.maps).smul
    (F.solution.evolution.cont.comp F.time.inverse_cont F.time.maps)

theorem original_diff (ht : t ∈ D) (ht₀ : 0 < t) :
    DifferentiableAt ℝ (original a r z) t := by
  have hr := F.time.mono F.time.domain.initial ht ht₀
  rw [F.time.zero] at hr
  have hm : r t ∈ interior (Ici (0:ℝ)) := by rwa [interior_Ici,mem_Ioi]
  have hi := (F.time.clock t ht).differentiableAt
  exact smul_diff (E := Spherical.Space n) (u := a ∘ r) (y := z ∘ r)
    ((F.time.growth _ (F.time.maps ht)).differentiableAt.comp t hi)
    ((F.solution.evolution.diff.differentiableAt (isOpen_interior.mem_nhds hm)).comp t hi)

theorem original_eq (ht : t ∈ D) :
    Motion.support X t = supp (original a r z) t := by
  rw [support_original]
  exact F.repr t ht

theorem original_flow :
    ExpandsOn n p (restrictSphere φ) D (supp (original a r z)) (dens n (original a r z)) := by
  have h := F.time.expands F.solution
  rw [← support_original] at h
  intro t ht
  have he := (Model n hn).prescribed _ _ (Entropy.prescribed_density (h t ht).1 le_rfl)
  have he' : dens n (original a r z) t = stretched (fun t => a t^n) r (dens n z) t := by
    funext u
    have hu := congrFun he u
    change (Model n hn).P (original a r z t) u / _ = _
    rw [hu,Nat.choose_self,Nat.cast_one,one_mul,div_one]
  rw [he']
  exact h t ht

theorem original_volume (ht : t ∈ D) :
    0 < V (supp (original a r z) t) := by
  have hx : z (r t) ∈ closure (z '' Ici 0) := subset_closure ⟨_,F.time.maps ht,rfl⟩
  have hv := V_pos F.solution.estimates.some hx
  obtain ⟨hp,hs⟩ := data F.solution.estimates.some hx
  rw [support_original]
  exact (mul_pos (pow_pos (F.time.pos (r t)) (n+1)) hv).trans_eq
    (V_scale (x := z (r t)) hp hs (F.time.pos (r t))).symm

theorem original_smooth (hφ : Newton.Smooth φ) (ht : t ∈ D) (ht₀ : 0 < t) :
    Local.SmoothOn t (supp (original a r z)) := by
  rw [support_original]
  exact F.time.smooth F.solution hφ ht ht₀

theorem original_joint :
    ContinuousOn (supp (original a r z)).uncurry (D ×ˢ univ) ∧
    ContinuousOn (dens n (original a r z)).uncurry (D ×ˢ univ) := by
  have hc : ContinuousOn (fun q : ℝ × Sphere n => (original a r z q.1,q.2)) (D ×ˢ univ) :=
    (F.original_cont.comp (s := D ×ˢ univ) continuous_fst.continuousOn
      (fun _ hw => hw.1)).prodMk continuous_snd.continuousOn
  exact ⟨(joint (Model n hn)).1.comp_continuousOn hc,(joint (Model n hn)).2.comp_continuousOn hc⟩

theorem dilation_original :
    ContinuousOn (fun t => dilation (supp (original a r z) t)) D := by
  have hc : ContinuousOn (fun t => dilation (supp z t)) (Ici 0) :=
    (dilation_cont F.solution.estimates.some).comp F.solution.evolution.cont
      (fun t ht => subset_closure ⟨t,ht,rfl⟩)
  apply (((hc.div F.time.cont (fun _ _ => (F.time.pos _).ne')).comp
    F.time.inverse_cont F.time.maps)).congr
  intro t ht
  have hx : z (r t) ∈ closure (z '' Ici 0) := subset_closure ⟨_,F.time.maps ht,rfl⟩
  have hv := V_pos F.solution.estimates.some hx
  obtain ⟨hp,hs⟩ := data F.solution.estimates.some hx
  rw [support_original]
  exact (eq_div_iff (F.time.pos (r t)).ne').mpr
    (dilation_scale (x := z (r t)) hp hs hv (F.time.pos (r t)))


/-- Lemma 8 for the original, unnormalized hypersurfaces. The two
density bounds used here are those of Lemmas 6 and 7. -/
theorem lemma_8 (hφ : Newton.Smooth φ) (hT : 0 < T) (ht : T ∈ D)
    {l R : ℝ} (hl : 0 < l) (hh : ∀ t ∈ Icc 0 T, ∀ u, Motion.support X t u ∈ Icc l R) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ t ∈ Icc 0 T, ∀ u v,
      PrincipalRadii (Motion.support X t) u v → ∀ i, (v i)⁻¹ ∈ Icc C₁ C₂ := by
  let w := original a r z
  have hp := F.solution.evolution.posφ
  have hi := (F.time.domain.slab ht).2
  have h (t) (hst : t ∈ Icc 0 T) (u) : supp w t u ∈ Icc l R := by
    rw [← F.original_eq (hi hst)]
    exact hh t hst u
  have hf := F.original_flow.restrict hi
  have hc := F.original_cont.mono hi
  have hd : DifferentiableOn ℝ w (Ioo 0 T) := fun _ h =>
    (F.original_diff (hi (Ioo_subset_Icc_self h)) h.1).differentiableWithinAt
  obtain ⟨c₁,c₂,hl',hr',H⟩ := UnifiedFlow.lemma_8 hn hT hφ hp hc hd hf
    (F.original_smooth hφ ht hT) hl h
  refine ⟨c₁,c₂,hl',hr',fun t h₀ => ?_⟩
  rw [F.original_eq (hi h₀)]
  exact H t h₀

end Path
end UnifiedFlow

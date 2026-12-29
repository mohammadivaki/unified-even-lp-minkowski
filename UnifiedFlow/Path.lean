module

public import UnifiedFlow.Lifetime
public import UnifiedFlow.Stationary
public import UnifiedFlow.Convergence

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
    {a r : ℝ → ℝ} {hn : 0 < n}
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 180000

/-- Dilation of the evolving embedding as in Section 1. -/
def rescale (Z : Surface n) : Surface n := dilation (Embedding.support Z) • Z

theorem support_rescale (hv : 0 < V (Embedding.support Z)) :
    Embedding.support (rescale Z) = normalized (Embedding.support Z) := by
  let c := dilation (Embedding.support Z)
  ext u
  let : Nonempty (Sphere n) := ⟨u⟩
  apply (Embedding.support_max (rescale Z) u).unique
  obtain ⟨⟨y,hy⟩,hm⟩ := Embedding.support_max Z u
  refine ⟨⟨y,?_⟩,?_⟩
  · change ⟪c • Z y,u.val⟫ = c * _
    rw [real_inner_smul_left]
    exact congrArg (c * ·) hy
  · rintro _ ⟨x,rfl⟩
    change ⟪c • Z x,u.val⟫ ≤ c * _
    rw [real_inner_smul_left]
    exact mul_le_mul_of_nonneg_left (hm (mem_range_self _)) (dilation_pos hv).le

structure Path (hn : 0 < n) (p : ℝ) (φ s : Ambient n → ℝ)
    (Z : Surface n) (D : Set ℝ) (X : ℝ → Surface n) (ν : ℝ → Sphere n → Sphere n)
    (z : ℝ → Spherical.Space n) (a r : ℝ → ℝ) : Prop where
  flow : MaximalMotion n p (restrictSphere φ) Z D X ν
  solution : NormalizedSolution hn p φ s z
  time : Unscale n p φ s z D a r
  repr : ∀ t ∈ D, Motion.support X t = stretched a r (supp z) t

namespace Path
variable (F : Path hn p φ s Z D X ν z a r)
include F

theorem rescaled (t) (ht : t ∈ D) :
    Embedding.support (rescale (X t)) = normalized (Spherical.Space.S n (z (r t))) := by
  have hx : z (r t) ∈ closure (z '' Ici 0) := subset_closure ⟨_,F.time.maps ht,rfl⟩
  have H := F.solution.estimates.some
  obtain ⟨hp,hs⟩ := data H hx
  have hv := V_pos H hx
  have he : ⇑(Embedding.support (X t)) = fun u => a (r t) * supp z (r t) u := F.repr t ht
  have h₀ : 0 < V (Embedding.support (X t)) := by
    rw [he,V_scale (x := z (r t)) hp hs (F.time.pos _)]
    exact mul_pos (pow_pos (F.time.pos _) _) hv
  rw [support_rescale h₀]
  ext u
  change dilation (Embedding.support (X t)) * (⇑(Embedding.support (X t))) u =
    dilation (supp z (r t)) * supp z (r t) u
  rw [he,← mul_assoc,dilation_scale (x := z (r t)) hp hs hv (F.time.pos _)]

theorem end_time : Tendsto (fun t : D => r t.val) atTop atTop := by
  apply tendsto_atTop.2
  intro x
  have hh : max 0 x ∈ r '' D := by rw [F.time.range]; exact le_max_left _ _
  obtain ⟨t,ht,he⟩ := hh
  filter_upwards [eventually_ge_atTop (⟨t,ht⟩ : D)] with s hs
  exact (le_max_right _ x).trans (he ▸ F.time.mono.monotoneOn ht s.prop hs : max 0 x ≤ r s.val)

theorem sequence {l : ℕ → ℕ} (hl : StrictMono l) :
    ∃ t : ℕ → D, StrictMono t ∧ Tendsto t atTop atTop ∧ ∀ i, r (t i).val = (l i : ℝ) := by
  have hm (i) : (l i : ℝ) ∈ r '' D := by rw [F.time.range]; exact Nat.cast_nonneg _
  choose t ht he using hm
  let T (i) : D := ⟨t i,ht i⟩
  have mt : StrictMono T := by
    intro i j hij
    change t i < t j
    apply (F.time.mono.lt_iff_lt (ht i) (ht j)).mp
    rw [he,he]; exact_mod_cast hl hij
  refine ⟨T,mt,tendsto_atTop.2 ?_,he⟩
  intro v
  have hl' : Tendsto (fun i => (l i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hl.tendsto_atTop
  filter_upwards [hl'.eventually (eventually_ge_atTop (r v.val))] with i hi
  exact (F.time.mono.le_iff_le v.prop (ht i)).mp ((he i).symm ▸ hi)

theorem limit {ι : Type*} {l : Filter ι} {t : ι → D} {x : Spherical.Space n}
    (hx : x ∈ closure (z '' Ici 0)) (ht : Tendsto (fun i => z (r (t i).val)) l (𝓝 x)) :
    UnifiedFlow.SmoothLimit l (fun i => Embedding.support (rescale (X (t i).val)))
      (normalized (Spherical.Space.S n x)) := by
  have he : (fun i => Embedding.support (rescale (X (t i).val))) =
      fun i => normalized (Spherical.Space.S n (z (r (t i).val))) := funext fun _ =>
    F.rescaled _ (t _).prop
  rw [he]
  exact UnifiedFlow.smooth_limit (u := fun i => z (r (t i).val)) F.solution.estimates.some hx
    (Eventually.of_forall fun i => subset_closure ⟨_,F.time.maps (t i).prop,rfl⟩) ht

end Path
end UnifiedFlow

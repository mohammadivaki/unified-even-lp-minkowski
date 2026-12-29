module

public import UnifiedFlow.Window
public import UnifiedFlow.VolumeTime

@[expose] public section
noncomputable section
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

open RadiiFlow
namespace UnifiedFlow
open RadiiFlow.Motion Parabolic
namespace WindowEstimate
variable {n : ℕ} {p t T δ c l R : ℝ} {D : Set ℝ} {φ : Profile n} {H S : ℝ → Profile n}
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 200000

/-- All the short solutions start with supports between l and R.
The right endpoint of each half-interval has the prescribed time s. -/
structure Slice (p l R δ : ℝ) (φ : Profile n) (H S : ℝ → Profile n) (t : ℝ) : Prop where
  equation : ExpandsOn n p φ (Ico 0 δ) (hbar p (dilation (H t)) t H) (sbar p (dilation (H t)) t S)
  smooth : ∀ r ∈ Ico 0 δ, 0 < r → Local.SmoothOn r (hbar p (dilation (H t)) t H)
  bounds : ∀ r ∈ Ico 0 δ, ∀ u, hbar p (dilation (H t)) t H r u ∈ Icc l (2*R)
  cont : ContinuousOn (hbar p (dilation (H t)) t H).uncurry (Ico 0 δ ×ˢ univ)
  contS : ContinuousOn (sbar p (dilation (H t)) t S).uncurry (Ico 0 δ ×ˢ univ)

theorem slice_family (hD : Lifetime D) (hf : ExpandsOn n p φ D H S)
    (cp : Continuous φ) (hp : ∀ u, 0 < φ u)
    (ch : ContinuousOn H.uncurry (D ×ˢ univ)) (cs : ContinuousOn S.uncurry (D ×ˢ univ))
    (hsm : ∀ t ∈ D, 0 < t → Local.SmoothOn t H)
    (hex : ∀ M : ℝ, ∃ t ∈ D, ∀ u, M < H t u)
    (hv : ∀ t ∈ D, 0 < V (H t)) (hR : 0 < R)
    (h₀ : ∀ t ∈ D, ∀ u, dilation (H t) * H t u ∈ Icc l R) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ D, Slice p l R δ φ H S t := by
  obtain ⟨δ,hδ,hu⟩ := uniform_window (l:=l) hR cp hp p
  refine ⟨δ,hδ,?_⟩
  intro t ht
  let c := dilation (H t)
  have hc : 0 < c := dilation_pos (hv t ht)
  let E := interval D n p c t
  have he := domain hD ht hc n p
  have hg : ExpandsOn n p φ E (hbar p c t H) (sbar p c t S) :=
    scales hc hf (fun _ hw => hw.2)
  have hch : ContinuousOn (hbar p c t H).uncurry (E ×ˢ univ) := continuous ch c
  have hcs : ContinuousOn (sbar p c t S).uncurry (E ×ˢ univ) := continuous cs (c^n)
  have hb := hu E _ _ he hg hch hcs (by
    simp only [hbar,clock,mul_zero,add_zero]
    exact h₀ t ht)
  have hend := (available hc hD ht hf hp hex
    (δ:=δ) (R:=2*R) (fun s hs h u => (hb s hs h u).2)).resolve_right hδ.not_gt
  have hi : Ico (0:ℝ) δ ⊆ E := Ico_subset_Icc_self.trans (he.slab ⟨hδ.le,hend⟩).2
  exact ⟨scales hc hf (fun _ h => (hi h).2),fun _ h hr => smooth hD ht hc hr (hi h).2 hsm,
    fun s h => hb s (hi h) h.2.le,hch.mono (prod_mono_left hi),hcs.mono (prod_mono_left hi)⟩


theorem compare_density (hD : Lifetime D) (hf : ExpandsOn n p φ D H S)
    (hp : ∀ u, 0 < φ u) (ch : ContinuousOn H.uncurry (D ×ˢ univ))
    (hv : ∀ t ∈ D, 0 < V (H t)) (ht : t ∈ D)
    {s : ℝ} (hs : s ∈ D) (hle : t ≤ s)
    (he : clock n p (dilation (H t)) t δ = s) (u : Sphere n) :
    dilation (H s)^n * S s u ≤ sbar p (dilation (H t)) t S δ u := by
  have hh : Approximation.body (H t) ⊆ Approximation.body (H s) := by
    intro x hx v
    exact (hx v).trans (increasing hD hf hp v ht hs hle)
  have he' : V (H t) ≤ V (H s) := measureReal_mono hh
    (Approximation.compact_body (Entropy.slice_cont ch hs)).measure_lt_top.ne
  have h₁ : dilation (H s) ≤ dilation (H t) := Real.rpow_le_rpow
    (div_pos (ball_pos _) (hv s hs)).le
    (div_le_div_of_nonneg_left (ball_pos _).le (hv t ht) he') (by positivity)
  rw [sbar,he]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (dilation_pos (hv s hs)).le h₁ _)
    ((hf s hs).1.pos le_rfl _).le

theorem late_times (hD : Lifetime D) (hf : ExpandsOn n p φ D H S)
    (cp : Continuous φ) (hp : ∀ u, 0 < φ u)
    (ch : ContinuousOn H.uncurry (D ×ˢ univ)) (cs : ContinuousOn S.uncurry (D ×ˢ univ))
    (hsm : ∀ t ∈ D, 0 < t → Local.SmoothOn t H)
    (hex : ∀ M : ℝ, ∃ t ∈ D, ∀ u, M < H t u)
    (hv : ∀ t ∈ D, 0 < V (H t)) (hR : 0 < R)
    (h₀ : ∀ t ∈ D, ∀ u, dilation (H t) * H t u ∈ Icc l R)
    (hc : ContinuousOn (fun s => dilation (H s)) D) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ D, rate n p (dilation (H 0)) * (δ/2) ≤ s →
      ∃ t ∈ D, clock n p (dilation (H t)) t (δ/2) = s ∧ Slice p l R δ φ H S t ∧
        ∀ u, dilation (H s)^n * S s u ≤ sbar p (dilation (H t)) t S (δ/2) u := by
  obtain ⟨δ,hδ,hi⟩ := slice_family hD hf cp hp ch cs hsm hex hv hR h₀
  refine ⟨δ,hδ,?_⟩
  intro s hs hs'
  have hu : ContinuousOn (fun t => rate n p (dilation (H t))) D :=
    hc.rpow_const (fun _ ht => Or.inl (dilation_pos (hv _ ht)).ne')
  obtain ⟨t,ht,hle,he⟩ := covers hD hu
    (fun _ ht => Real.rpow_pos_of_pos (dilation_pos (hv _ ht)) _) (half_pos hδ) hs hs'
  exact ⟨t,ht,he,hi t ht, compare_density hD hf hp ch hv ht hs hle he⟩

end WindowEstimate
end UnifiedFlow

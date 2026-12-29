module

public import UnifiedFlow.Symmetry
public import ChristoffelMinkowski.AreaUniqueness

@[expose] public section
noncomputable section
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

open RadiiFlow
namespace UnifiedFlow
open RadiiFlow.Orbit RadiiFlow.Entropy
variable {n : ℕ} {p c : ℝ} {φ : Profile n} {hn : 0 < n} {z : ℝ → Spherical.Space n}
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 800000

/-- Symmetry passes to a limit of support functions. -/
theorem symmetric_limit (he : ∀ t, 0 ≤ t → Symmetric (Parabolic.supp z t))
    {x : Spherical.Space n} (hx : x ∈ closure (z '' Ici 0)) :
    Symmetric (Spherical.Space.S n x) := by
  intro u
  have hc (v : Sphere n) : Continuous (fun w => Spherical.Space.S n w v) :=
    (ContinuousMap.evalCLM ℝ v).continuous.comp (Spherical.Space.S n).continuous
  exact closure_minimal (s := z '' Ici 0) (t := {w | Spherical.Space.S n w (-u) =
    Spherical.Space.S n w u}) (by rintro _ ⟨t,ht,rfl⟩; exact he t ht u)
    (isClosed_eq (hc _) (hc _)) hx

/-- The area measure determines the support function up to a linear
function. For even support functions this linear function vanishes. -/
theorem unique_one (hn : 0 < n) (hp : ∀ u, 0 < φ u)
    {x y : Spherical.Space n} (hx : Symmetric (Spherical.Space.S n x))
    (hy : Symmetric (Spherical.Space.S n y))
    (h : Soliton n 1 φ (Spherical.Space.S n x) c)
    (g : Soliton n 1 φ (Spherical.Space.S n y) c) :
    ⇑(Spherical.Space.S n x) = ⇑(Spherical.Space.S n y) := by
  obtain ⟨h₀,_,s,hs,he⟩ := h
  obtain ⟨g₀,_,r,hr,ge⟩ := g
  obtain ⟨B,hB,hb,rfl⟩ := support_of_profile ⟨x,rfl⟩ h₀ hs
  obtain ⟨U,hU,hu,rfl⟩ := support_of_profile ⟨y,rfl⟩ g₀ hr
  have ha (u) : pk n (B.radii u) = pk n (U.radii u) := by
    have hh := (he u).trans (ge u).symm
    simp only [RadiiFlow.rate,sub_self,Real.rpow_zero,mul_one,bodyS,sigma,Nat.choose_self,
      Nat.cast_one,div_one] at hh
    exact mul_left_cancel₀ (hp u).ne' hh
  obtain ⟨a,hal⟩ := AFJ.of_area hn le_rfl B U hB hU ha
  have hl (u : Sphere n) : Spherical.Space.S n y u = Spherical.Space.S n x u + ⟪a,u.val⟫ := by
    rw [← hb,← hu]
    exact hal u
  funext u
  have h := hl (-u)
  rw [hx u,hy u,show (-u).val = -u.val from rfl,inner_neg_right] at h
  linarith [hl u]

def OneLimit (hn : 0 < n) (p : ℝ) (φ : Profile n) (z : ℝ → Spherical.Space n) : Prop :=
  ∀ x ∈ closure (z '' Ici 0), ∀ y ∈ closure (z '' Ici 0), ∀ c,
    Soliton n p φ ((Model n hn).S x) c → Soliton n p φ ((Model n hn).S y) c →
    ⇑((Model n hn).S x) = ⇑((Model n hn).S y)

theorem one_of_gt (F : RadiiFlow.Orbit.Evolution hn p φ z)
    (H : (Model n hn).Bounds (z '' Ici 0)) (hp : 1 < p) : OneLimit hn p φ z := by
  intro x hx y hy c he hg
  have hm := (F.normalized_limit H hx).trans (F.normalized_limit H hy).symm
  rw [unique_on_closure H hx hy hn F.dim hp F.contφ F.posφ he hg hm]

theorem one_even (F : RadiiFlow.Orbit.Evolution hn p φ z)
    (H : (Model n hn).Bounds (z '' Ici 0)) (hp : 1 ≤ p)
    (he : ∀ t, 0 ≤ t → Symmetric (Parabolic.supp z t)) : OneLimit hn p φ z := by
  rcases hp.eq_or_lt with rfl|hp
  · intro x hx y hy c h g
    exact unique_one hn F.posφ (symmetric_limit he hx) (symmetric_limit he hy) h g
  exact one_of_gt F H hp

private theorem countable (E : Type) [NormedAddCommGroup E] :
    FirstCountableTopology E := inferInstance

/-- Section 4. A sequence of times approaching the end of the flow
has a subsequence on which the entropy production vanishes in the limit. -/
theorem subsequence (F : RadiiFlow.Orbit.Evolution hn p φ z)
    (H : (Model n hn).Bounds (z '' Ici 0)) {t : ℕ → ℝ}
    (ht : Tendsto t atTop atTop) (hnn : ∀ i, 0 ≤ t i) :
    ∃ x ∈ closure (z '' Ici 0), Soliton n p φ ((Model n hn).S x)
      (RadiiFlow.Orbit.volume (Model n hn) x / mass (dω n) φ) ∧
      ∃ l : ℕ → ℕ, StrictMono l ∧ Tendsto (fun i => z (t (l i))) atTop (𝓝 x) := by
  let A := Model n hn
  have hK := A.compact_of_bounds H.openSet H.contains H.smooth H.bound
  have hz (t : ℝ) (ht : 0 ≤ t) : z t ∈ closure (z '' Ici 0) := subset_closure ⟨t,ht,rfl⟩
  have hc := dissipation_cont H F.contφ F.posφ p
  have hD := uniformContinuousOn_observable hK hz hc A.S.continuous.continuousOn
    A.injective.injOn (uniform_support H F.contφ hz F.motion)
  obtain ⟨_,_,hd,_⟩ := stationary_cluster_points hK hz (volume_cont A _).neg hc hD
    F.derivative (fun t ht => nonpos H (hz t ht.le) F.contφ F.posφ p)
  let : FirstCountableTopology (Spherical.Space n) := countable (Spherical.Space n)
  obtain ⟨x,hx,l,hl,hlim⟩ := hK.tendsto_subseq (fun i => hz (t i) (hnn i))
  have hl' : Tendsto (fun i => z (t (l i))) atTop (𝓝[closure (z '' Ici 0)] x) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlim,Eventually.of_forall fun i => hz _ (hnn _)⟩
  have he := tendsto_nhds_unique ((hc x hx).tendsto.comp hl') (hd.comp (ht.comp hl.tendsto_atTop))
  exact ⟨x,hx,stationary H hx F.contφ F.posφ F.dim (F.normalized_limit H hx) he,l,hl,hlim⟩

end UnifiedFlow

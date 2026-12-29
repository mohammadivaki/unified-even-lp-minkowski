module

public import ChristoffelMinkowski.PaperSphere
public import UnifiedFlow.Dilation
public import UnifiedFlow.Bounds
public import UnifiedFlow.FiniteDensity
public import UnifiedFlow.Maximal

@[expose] public section
noncomputable section
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

open RadiiFlow
namespace UnifiedFlow
open RadiiFlow.Motion Parabolic
variable {n : ℕ} {p : ℝ} {D : Set ℝ} {φ s : Ambient n → ℝ} {Z : Surface n}
    {X : ℝ → Surface n} {ν : ℝ → Sphere n → Sphere n}
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 200000

/-- Continuation using the two-sided support, curvature and higher derivative estimates. -/
theorem existence (hn : 0 < n) (hp : -(n:ℝ)-1 < p)
    (hφ : Newton.Smooth φ) (hφ₀ : ∀ u : Sphere n, 0 < φ u.val)
    (hZ : InitialHypersurface Z) (h₀ : ∀ u, 0 < Embedding.support Z u)
    (had : Admissible p (restrictSphere φ) (Embedding.support Z)) :
    ∃ D X ν s z a r, restrictSphere s = Embedding.support Z ∧
      Path hn p φ s Z D X ν z a r := by
  obtain ⟨s,hs,hpos,hstrict,he⟩ := Motion.initial_support hZ h₀
  have hs' : restrictSphere s = Embedding.support Z := he
  have data' : Admissible p (restrictSphere φ) (restrictSphere s) := by rwa [hs']
  have hb (t) (ht : 0 < t) (w : ℝ → Spherical.Space n) (hi : supp w 0 = scaledInitial p φ s)
      (hm : UnitMoment p φ (w 0)) (F : ∀ b ∈ Ioo 0 t, Slab n p φ b w) :
      Nonempty ((Orbit.Model n hn).Bounds (w '' Ico 0 t)) := by
    have hc : Convex ℝ (Ico (0:ℝ) t) := convex_Ico _ _
    have ht₀ : (0:ℝ) ∈ Ico 0 t := ⟨le_rfl,ht⟩
    have G := Trajectory.finite F
    have H := normalized_data hn hφ hφ₀ hs hpos hc ht₀ G hi data'
    obtain ⟨a,b,ha,hh⟩ := support_bounds hn hp hφ hφ₀ hc ht₀ G hm.1 hm.2 H
    obtain ⟨A,d,hA,hσ⟩ := finite_density hn hφ hφ₀ ht F ha hh
    obtain ⟨l,R,hl,hr,hR⟩ := radii_bounds hn hφ hφ₀ hc ht₀
      (fun s hst h => by rw [interior_Ico]; exact ⟨h,hst.2⟩) G ha hh hA hσ
    exact Regularity.bounds_ico hn le_rfl hφ hφ₀ ht F hl hr hR
  obtain ⟨z,hinit,hf,E⟩ := UnifiedFlow.normalized_global hn le_rfl hφ hφ₀ hs hpos hstrict hb
  have hc : Convex ℝ (Ici (0:ℝ)) := convex_Ici _
  have G := Trajectory.global hf
  have H := normalized_data hn hφ hφ₀ hs hpos hc le_rfl G hinit data'
  have hm := unit_initial (y := z 0) hφ hφ₀ hs hpos hinit
  obtain ⟨l,R,hl,hh⟩ := support_bounds hn hp hφ hφ₀ hc le_rfl G hm.1 hm.2 H
  obtain ⟨x,y,hx,hr,hR⟩ := global_bounds hn hφ hφ₀ hs hpos ⟨hf,E⟩ hl hh
  obtain ⟨u⟩ := directions_nonempty n
  have hu := hr 0 le_rfl u
  have hz : NormalizedSolution hn p φ s z :=
    ⟨hinit,hf,E,E.bounds_of_radii (Regularity.smooth_datum φ (fun _ => rfl) hφ)
      (Regularity.smooth_of_slabs hφ hf) hx (hu.1.trans hu.2) hr hR⟩
  obtain ⟨D,X,ν,hX,a,r,U,h⟩ := motion hz hφ hs hpos hZ he
  exact ⟨D,X,ν,s,z,a,r,he,hX,hz,U,h⟩

/-- The solution in the initial labels, together with the lifetime and the
expansion assertion of Proposition 9. -/
structure Solution (p : ℝ) (g : Profile n) (Z : Surface n) (D : Set ℝ)
    (X : ℝ → Surface n) (ν : ℝ → Sphere n → Sphere n) : Prop where
  maximal : MaximalMotion n p g Z D X ν
  finite : p < (n:ℝ)+1 → ∃ T : ℝ, 0 < T ∧ D = Ico 0 T
  max_support : Tendsto (fun t : D => ⨆ u, Motion.support X t.val u) atTop atTop
  expansion : ∀ M : ℝ, ∀ᶠ t : D in atTop, ∀ u, M < Motion.support X t.val u

theorem Path.result {hn : 0 < n} {z : ℝ → Spherical.Space n} {a r : ℝ → ℝ}
    (F : Path hn p φ s Z D X ν z a r) (hφ : Newton.Smooth φ) :
    Solution p (restrictSphere φ) Z D X ν := by
  obtain ⟨hmax,hfin,hglobal⟩ := proposition_9_maximal hn hφ F.solution.evolution.posφ
    (Nonextendible.of_maximalMotion F.flow)
  refine ⟨F.flow,hfin,hmax,?_⟩
  rcases lt_or_ge p ((n:ℝ)+1) with h|h
  · exact proposition_9 F.flow F.solution.evolution.contφ F.solution.evolution.posφ
  exact (hglobal h).2

/-- A smooth function on the sphere admits a representative smooth
near the sphere. Its radial extension suffices. -/
theorem extend_weight {g : Profile n} (hg : ChristoffelMinkowski.Paper.Smooth g) :
    ∃ f : Ambient n → ℝ, Newton.Smooth f ∧ restrictSphere f = g :=
  ⟨ChristoffelMinkowski.Paper.radial g,
    ChristoffelMinkowski.Paper.smooth_iff.mp hg,funext (ChristoffelMinkowski.Paper.radial_val g)⟩

variable {g : Profile n}

/-- Theorem 1. The support function of the evolving body is even. For
p ≥ 1 the whole volume-normalized flow converges to the same limit. -/
theorem theorem_1 (hn : 2 ≤ n) (hp : -(n:ℝ)-1 < p)
    (hg : ChristoffelMinkowski.Paper.Smooth g) (hφ₀ : ∀ u, 0 < g u)
    (he : Symmetric g)
    (hZ : InitialHypersurface Z) (h₀ : ∀ u, 0 < Embedding.support Z u)
    (hs : Symmetric (Embedding.support Z)) :
    ∃ D X ν L c, Solution p g Z D X ν ∧
      (∀ t ∈ D, Symmetric (Motion.support X t)) ∧
      Limit p g D X L c ∧ GeometricSubsequence p g D X L c ∧
      Symmetric (Embedding.support L) ∧
      (1 ≤ p → FullLimit D X (Embedding.support L)) := by
  obtain ⟨φ,hφ,rfl⟩ := extend_weight hg
  have hn' : 0 < n := by omega
  obtain ⟨D,X,ν,s,z,a,r,h,F⟩ := existence hn' hp hφ hφ₀ hZ h₀ (Or.inl ⟨hs,he⟩)
  have hy : ∀ t, 0 ≤ t → Symmetric (supp z t) :=
    parity hn' le_rfl hφ hφ₀ (convex_Ici _) le_rfl (Trajectory.global F.solution.flow)
      he (by rwa [h]) F.solution.initial
  obtain ⟨L,c,hL,hE,hf,hG⟩ := F.section_4_1
  exact ⟨D,X,ν,L,c,F.result hφ,F.symmetric hy,hL,hG,hE hy,fun h₁ =>
    hf (one_even F.solution.evolution F.solution.estimates.some h₁ hy)⟩

/-- Theorem 2. No symmetry of the speed or the initial body is required. -/
theorem theorem_2 (hn : 2 ≤ n) (hp : -(n:ℝ)-1 < p) (hp' : p ≤ -(n:ℝ))
    (hg : ChristoffelMinkowski.Paper.Smooth g) (hφ₀ : ∀ u, 0 < g u)
    (hZ : InitialHypersurface Z) (h₀ : ∀ u, 0 < Embedding.support Z u)
    (hm : (∫ u : Sphere n, (1 / (g u * Embedding.support Z u ^ (1-p))) • u.val ∂dω n) = 0) :
    ∃ D X ν L c, Solution p g Z D X ν ∧
      Limit p g D X L c ∧ GeometricSubsequence p g D X L c := by
  obtain ⟨φ,hφ,rfl⟩ := extend_weight hg
  have hc := (centered_iff hφ.cont hφ₀ (Embedding.support Z).continuous h₀ (p := p)).mpr hm
  obtain ⟨D,X,ν,s,z,a,r,_,F⟩ := existence (by omega) hp hφ hφ₀ hZ h₀
    (Or.inr ⟨hc,Or.inl hp'⟩)
  obtain ⟨L,c,hL,_,_,hG⟩ := F.section_4_1
  exact ⟨D,X,ν,L,c,F.result hφ,hL,hG⟩

/-- Theorem 3. The volume normalization fixes the radius of the limiting sphere. -/
theorem theorem_3 (hn : 2 ≤ n) (hp : -(n:ℝ)-1 < p) (hp' : p ≠ 1)
    (hZ : InitialHypersurface Z) (h₀ : ∀ u, 0 < Embedding.support Z u)
    (hm : (∫ u : Sphere n, (1 / Embedding.support Z u ^ (1-p)) • u.val ∂dω n) = 0) :
    ∃ D X ν, Solution p (fun _ => 1) Z D X ν ∧ FullLimit D X 1 := by
  have hφ : Newton.Smooth (fun _ : Ambient n => (1:ℝ)) := fun _ => contDiffAt_const
  have hc : Centered p (fun _ => 1) (Embedding.support Z) :=
    (centered_iff continuous_const (fun _ => one_pos) (Embedding.support Z).continuous h₀).mpr
      (by simpa only [one_mul] using hm)
  obtain ⟨D,X,ν,s,z,a,r,_,F⟩ := existence (by omega) hp hφ (fun _ => one_pos) hZ h₀
    (Or.inr ⟨hc,Or.inr ⟨fun _ => rfl,hp'⟩⟩)
  exact ⟨D,X,ν,F.result hφ,round hn hp hp' F⟩

/-- Corollary 4. Start from the unit sphere, choose the subsequential
limit in Theorem 1 and dilate it by the factor on p. 262. -/
theorem corollary_4 (hn : 2 ≤ n) (hp : -(n:ℝ)-1 < p)
    (hφ : ChristoffelMinkowski.Paper.Smooth g) (hφ₀ : ∀ u, 0 < g u)
    (he : Symmetric g) :
    ∃ B, Minkowski p g B := by
  obtain ⟨Z,hZ,_,hz⟩ := sphere_surface n
  obtain ⟨D,X,ν,L,c,_,_,hL,_,hs,_⟩ := theorem_1 hn hp hφ hφ₀ he hZ
    (by rw [hz]; exact fun _ => one_pos) (by rw [hz]; exact fun _ => rfl)
  obtain ⟨B,hB,_⟩ := dilate_limit hφ₀ hL hs
  exact ⟨B,hB⟩

end UnifiedFlow

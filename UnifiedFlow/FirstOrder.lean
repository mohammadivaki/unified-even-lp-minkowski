module

public import ChristoffelMinkowski.PaperSphere
public import UnifiedFlow.WeakStart
public import UnifiedFlow.WeakCluster
public import UnifiedFlow.WeakRegularity
public import UnifiedFlow.WeakRescaleRadial
public import UnifiedFlow.Maximal

/-! # Section 4.1 for p > n+1

Only the limit body is regularized in this argument. The finite-time
estimates for the initial value problem are in WeakStart.
-/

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

/-- The solution in the initial labels, together with the lifetime and the
expansion assertion of Proposition 9. -/
structure Solution (p : ℝ) (g : Profile n) (Z : Surface n) (D : Set ℝ)
    (X : ℝ → Surface n) (ν : ℝ → Sphere n → Sphere n) : Prop where
  maximal : MaximalMotion n p g Z D X ν
  finite : p < (n:ℝ)+1 → ∃ T : ℝ, 0 < T ∧ D = Ico 0 T
  max_support : Tendsto (fun t : D => ⨆ u, Motion.support X t.val u) atTop atTop
  expansion : ∀ M : ℝ, ∀ᶠ t : D in atTop, ∀ u, M < Motion.support X t.val u

/-- A smooth function on the sphere admits a representative smooth
near the sphere. Its radial extension suffices. -/
theorem extend_weight {g : Profile n} (hg : ChristoffelMinkowski.Paper.Smooth g) :
    ∃ f : Ambient n → ℝ, Newton.Smooth f ∧ restrictSphere f = g :=
  ⟨ChristoffelMinkowski.Paper.radial g,
    ChristoffelMinkowski.Paper.smooth_iff.mp hg,funext (ChristoffelMinkowski.Paper.radial_val g)⟩

variable {g : Profile n}

/-- The convergence of the whole family in §4.1 for p > n+1. -/
structure C1Limit (p : ℝ) (g : Profile n) (D : Set ℝ)
    (X : ℝ → Surface n) (L : Surface n) (c : ℝ) : Prop where
  smooth : InitialHypersurface L
  normal : Embedding.Outward L id
  volume : V (Embedding.support L) = ball n
  equation : Soliton n p g (Embedding.support L) c
  bodies : ∃ (B : D → ConvexBody (Ambient n)) (K : ConvexBody (Ambient n)),
    (∀ t, Hausdorff.Rescaled (X t.val) (B t)) ∧ Hausdorff.StationaryBody p g L K c ∧
    Tendsto B atTop (𝓝 K)
  radial : WeakRescale.RadialLimit D X L
  converges : Hausdorff.C1 atTop (fun t : D => extend (Embedding.support (rescale (X t.val))))
    (extend (Embedding.support L))

theorem section_4_1_c1 (hn : 0 < n) (hp : (n:ℝ)+1 < p)
    (hφ : Newton.Smooth φ) (hφ₀ : ∀ u : Sphere n, 0 < φ u.val)
    (hZ : InitialHypersurface Z) (h₀ : ∀ u, 0 < Embedding.support Z u)
    (had : Admissible p (restrictSphere φ) (Embedding.support Z)) :
    ∃ D X ν L c, Solution p (restrictSphere φ) Z D X ν ∧
      C1Limit p (restrictSphere φ) D X L c ∧
      (Symmetric (Embedding.support Z) → Symmetric (restrictSphere φ) →
        (∀ t ∈ D, Symmetric (Motion.support X t)) ∧ Symmetric (Embedding.support L)) := by
  have hn' := Nat.cast_nonneg (α:=ℝ) n
  have hp' : 1 < p := by linarith
  obtain ⟨s,z,F⟩ := start hn (p:=p) (by linarith) hφ hφ₀ hZ h₀ had
  obtain ⟨D,X,ν,G,a,r,U,h⟩ := start_motion F hφ hZ
  obtain ⟨hmax,hfin,hglobal⟩ := proposition_9_maximal hn hφ hφ₀
    (Nonextendible.of_maximalMotion G)
  obtain ⟨l,R,hl,hh⟩ := F.bounds
  obtain ⟨B,K,c,hB,hK,hstat,hsm,hsol,hsym⟩ :=
    WeakCluster.convergence F.started.evolution hp' hl hh
      (fun c hc K H => WeakRegularity.regular (p:=p) hn H.1 hc hφ hφ₀ H.2)
  obtain ⟨L,J,Q,d,hL,hν,hv,he,hs,hQ,hJ,ht,hc⟩ :=
    WeakRescale.transfer F.started U G h hB hK hstat.1 hsm hsol
  refine ⟨D,X,ν,L,d,⟨G,hfin,hmax,(hglobal hp.le).2⟩,
    ⟨hL,hν,hv,he,⟨Q,J,hQ,hJ,ht⟩,WeakRescale.radial_convergence hn hQ hJ ht,hc⟩,?_⟩
  intro hz hg
  have hy : ∀ t, 0 ≤ t → Symmetric (supp z t) :=
    parity hn le_rfl hφ hφ₀ (convex_Ici _) le_rfl (Trajectory.global F.started.flow)
      hg (by rwa [F.support]) F.initial
  constructor
  · intro t hD
    rw [h t hD]
    intro u
    exact congrArg (a (r t) * ·) (hy _ (U.maps hD) u)
  · intro u
    rw [hs,hs]
    exact congrArg (dilation (fun v => K.innerSupportFun v.val) * ·) (hsym hy u)

/-- Theorem 1 for p > n+1, with the C¹ conclusion of the paper. -/
theorem theorem_1_c1 (hn : 2 ≤ n) (hp : (n:ℝ)+1 < p)
    (hg : ChristoffelMinkowski.Paper.Smooth g) (hφ₀ : ∀ u, 0 < g u)
    (he : Symmetric g)
    (hZ : InitialHypersurface Z) (h₀ : ∀ u, 0 < Embedding.support Z u)
    (hs : Symmetric (Embedding.support Z)) :
    ∃ D X ν L c, Solution p g Z D X ν ∧
      (∀ t ∈ D, Symmetric (Motion.support X t)) ∧
      C1Limit p g D X L c ∧ Symmetric (Embedding.support L) := by
  obtain ⟨φ,hφ,rfl⟩ := extend_weight hg
  obtain ⟨D,X,ν,L,c,G,hL,h⟩ := section_4_1_c1 (by omega) hp hφ hφ₀ hZ h₀
    (Or.inl ⟨hs,he⟩)
  exact ⟨D,X,ν,L,c,G,(h hs he).1,hL,(h hs he).2⟩

/-- Theorem 3 for p > n+1. The volume normalization fixes the radius. -/
theorem theorem_3_c1 (hn : 2 ≤ n) (hp : (n:ℝ)+1 < p)
    (hZ : InitialHypersurface Z) (h₀ : ∀ u, 0 < Embedding.support Z u)
    (hm : (∫ u : Sphere n, (1 / Embedding.support Z u ^ (1-p)) • u.val ∂dω n) = 0) :
    ∃ D X ν L c, Solution p (fun _ => 1) Z D X ν ∧
      C1Limit p (fun _ => 1) D X L c ∧ Embedding.support L = 1 := by
  have hφ : Newton.Smooth (fun _ : Ambient n => (1:ℝ)) := fun _ => contDiffAt_const
  have hc : Centered p (fun _ => 1) (Embedding.support Z) :=
    (centered_iff continuous_const (fun _ => one_pos) (Embedding.support Z).continuous h₀).mpr
      (by simpa only [one_mul] using hm)
  have hp' : 1 < p := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  obtain ⟨D,X,ν,L,c,G,hL,_⟩ := section_4_1_c1 (by omega) hp hφ (fun _ => one_pos) hZ h₀
    (Or.inr ⟨hc,Or.inr ⟨fun _ => rfl,hp'.ne'⟩⟩)
  have hy := surface_support hL.smooth hL.equation.1
  have he := Entropy.constant_soliton (by omega : 0 < n) le_rfl hp' hy hL.equation
  exact ⟨D,X,ν,L,c,G,hL,ContinuousMap.coe_injective (unit_of_constant hL.volume he)⟩

end UnifiedFlow

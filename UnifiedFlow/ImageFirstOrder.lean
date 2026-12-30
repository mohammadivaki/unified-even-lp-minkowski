module

public import UnifiedFlow.ImageSection
public import UnifiedFlow.ImageSubsequence
public import UnifiedFlow.Expansion

/-! # The C¹ conclusion of §4.1 via the curvature image of Ivaki (2016) -/

@[expose] public section
noncomputable section
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

open RadiiFlow
namespace UnifiedFlow.Image
open RadiiFlow.Motion Parabolic
variable {n : ℕ} {p : ℝ} {D : Set ℝ} {φ s : Ambient n → ℝ} {Z : Surface n}
    {X : ℝ → Surface n} {ν : ℝ → Sphere n → Sphere n}
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 200000

variable {g : Profile n}

/-- The center in the prescribed measure stays at the origin. -/
theorem initial_centered {hn : 0 < n} {z : ℝ → Spherical.Space n}
    (F : Start hn p φ s Z z)
    (hφ : Newton.Smooth φ) (hφ₀ : ∀ u : Sphere n, 0 < φ u.val)
    (had : Admissible p (restrictSphere φ) (Embedding.support Z)) :
    Centered p (restrictSphere φ) (supp z 0) := by
  have had' : Admissible p (restrictSphere φ) (restrictSphere s) := by rwa [F.support]
  rcases normalized_data hn hφ hφ₀ F.smooth F.positive (convex_Ici _) le_rfl
      (Trajectory.global F.started.flow) F.initial had' with ⟨he,hg⟩|⟨hc,_⟩
  · exact centered_of_even p hg (he 0 le_rfl)
  · exact hc

/-- The C¹ subsequence of §8.1 in the hypotheses of §4.1.
This includes the planar case n = 1. -/
theorem section_8_1_c1 (hn : 0 < n) (hp : -(n:ℝ)-1 < p) (hp1 : p ≠ 1)
    (hφ : Newton.Smooth φ) (hφ₀ : ∀ u : Sphere n, 0 < φ u.val)
    (hZ : InitialHypersurface Z) (h₀ : ∀ u, 0 < Embedding.support Z u)
    (had : Admissible p (restrictSphere φ) (Embedding.support Z)) :
    ∃ D X ν t L c, Solution p (restrictSphere φ) Z D X ν ∧
      C1Subsequence p (restrictSphere φ) D X t L c ∧
      (Symmetric (Embedding.support Z) → Symmetric (restrictSphere φ) →
        (∀ t ∈ D, Symmetric (Motion.support X t)) ∧ Symmetric (Embedding.support L)) := by
  refine section_4_1_subsequence hn hp hp1 hφ hφ₀ hZ h₀ had ?_
  intro s z F hp'
  obtain ⟨l,R,hl,hh⟩ := F.bounds
  exact identify F.started.evolution hp' (initial_centered F hφ hφ₀ had) hl hh

/-- For p > 1 uniqueness removes the subsequence. -/
theorem section_4_1_c1 (hn : 0 < n) (hp : 1 < p)
    (hφ : Newton.Smooth φ) (hφ₀ : ∀ u : Sphere n, 0 < φ u.val)
    (hZ : InitialHypersurface Z) (h₀ : ∀ u, 0 < Embedding.support Z u)
    (had : Admissible p (restrictSphere φ) (Embedding.support Z)) :
    ∃ D X ν L c, Solution p (restrictSphere φ) Z D X ν ∧
      C1Limit p (restrictSphere φ) D X L c ∧
      (Symmetric (Embedding.support Z) → Symmetric (restrictSphere φ) →
        (∀ t ∈ D, Symmetric (Motion.support X t)) ∧ Symmetric (Embedding.support L)) := by
  have hn' := Nat.cast_nonneg (α:=ℝ) n
  obtain ⟨s,z,F⟩ := start hn (p:=p) (by linarith) hφ hφ₀ hZ h₀ had
  obtain ⟨D,X,ν,G,a,r,U,h⟩ := start_motion F hφ hZ
  obtain ⟨hmax,hfin,_⟩ := proposition_9_maximal hn hφ hφ₀
    (Nonextendible.of_maximalMotion G)
  obtain ⟨l,R,hl,hh⟩ := F.bounds
  obtain ⟨B,K,c,hB,hK,hstat,hsm,hsol,hsym⟩ :=
    WeakCluster.convergence_of_identification F.started.evolution hp hl hh
      (identify F.started.evolution hp.ne' (initial_centered F hφ hφ₀ had) hl hh)
      (fun c hc K H => WeakRegularity.regular (p:=p) hn H.1 hc hφ hφ₀ H.2)
  obtain ⟨L,J,Q,d,hL,hν,hv,he,hs,hQ,hJ,ht,hc⟩ :=
    WeakRescale.transfer F.started U G h hB hK hstat.1 hsm hsol
  refine ⟨D,X,ν,L,d,⟨G,hfin,hmax,proposition_9 G F.started.evolution.contφ F.started.evolution.posφ⟩,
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

/-- Theorem 1 for p > 1, with the C¹ conclusion of the paper. -/
theorem theorem_1_c1 (hn : 0 < n) (hp : 1 < p)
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

/-- Theorem 3 for p > 1. The volume normalization fixes the radius. -/
theorem theorem_3_c1 (hn : 0 < n) (hp : 1 < p)
    (hZ : InitialHypersurface Z) (h₀ : ∀ u, 0 < Embedding.support Z u)
    (hm : (∫ u : Sphere n, (1 / Embedding.support Z u ^ (1-p)) • u.val ∂dω n) = 0) :
    ∃ D X ν L c, Solution p (fun _ => 1) Z D X ν ∧
      C1Limit p (fun _ => 1) D X L c ∧ Embedding.support L = 1 := by
  have hφ : Newton.Smooth (fun _ : Ambient n => (1:ℝ)) := fun _ => contDiffAt_const
  have hc : Centered p (fun _ => 1) (Embedding.support Z) :=
    (centered_iff continuous_const (fun _ => one_pos) (Embedding.support Z).continuous h₀).mpr
      (by simpa only [one_mul] using hm)
  obtain ⟨D,X,ν,L,c,G,hL,_⟩ := section_4_1_c1 (by omega) hp hφ (fun _ => one_pos) hZ h₀
    (Or.inr ⟨hc,Or.inr ⟨fun _ => rfl,hp.ne'⟩⟩)
  have hy := surface_support hL.smooth hL.equation.1
  have he := Entropy.constant_soliton (by omega : 0 < n) le_rfl hp hy hL.equation
  exact ⟨D,X,ν,L,c,G,hL,ContinuousMap.coe_injective (unit_of_constant hL.volume he)⟩

/-- For −n−1 < p < 1 and constant datum, the classification of
Brendle, Choi and Daskalopoulos removes the subsequence. The fixed
coefficient determines the radius before volume normalization. -/
theorem theorem_3_below_one_c1 (hn : 2 ≤ n) (hp : -(n:ℝ)-1 < p) (hp' : p < 1)
    (hZ : InitialHypersurface Z) (h₀ : ∀ u, 0 < Embedding.support Z u)
    (hm : (∫ u : Sphere n, (1 / Embedding.support Z u ^ (1-p)) • u.val ∂dω n) = 0) :
    ∃ D X ν L c, Solution p (fun _ => 1) Z D X ν ∧
      C1Limit p (fun _ => 1) D X L c ∧ Embedding.support L = 1 := by
  have hn' : 0 < n := by omega
  have hφ : Newton.Smooth (fun _ : Ambient n => (1:ℝ)) := fun _ => contDiffAt_const
  have hc : Centered p (fun _ => 1) (Embedding.support Z) :=
    (centered_iff continuous_const (fun _ => one_pos) (Embedding.support Z).continuous h₀).mpr
      (by simpa only [one_mul] using hm)
  have had : Admissible p (fun _ => 1) (Embedding.support Z) :=
    Or.inr ⟨hc,Or.inr ⟨fun _ => rfl,hp'.ne⟩⟩
  obtain ⟨s,z,F⟩ := start hn' hp hφ (fun _ => one_pos) hZ h₀ had
  obtain ⟨D,X,ν,G,a,r,U,hX⟩ := start_motion F hφ hZ
  obtain ⟨hmax,hfin,_⟩ := proposition_9_maximal hn' hφ (fun _ => one_pos)
    (Nonextendible.of_maximalMotion G)
  obtain ⟨l,R,hl,hh⟩ := F.bounds
  have hid := identify F.started.evolution hp'.ne (initial_centered F hφ (fun _ => one_pos) had) hl hh
  obtain ⟨B,K,c,hB,hK,hstat,hsm,hsol,_⟩ :=
    WeakCluster.convergence_of_unique F.started.evolution
      (by
        rintro f j d ⟨x,rfl⟩ ⟨y,rfl⟩ hx hy _
        exact Rigidity.soliton_unique hn hp hp' hx hy)
      hl hh hid (fun c hc K H => WeakRegularity.regular (p:=p) hn' H.1 hc hφ
        (fun _ => one_pos) H.2)
  obtain ⟨L,J,Q,d,hL,hν,hv,he,_,hQ,hJ,ht,hc₁⟩ :=
    WeakRescale.transfer F.started U G hX hB hK hstat.1 hsm hsol
  have hconst := Rigidity.soliton_constant hn hp hp' (surface_support hL he.1) he
  exact ⟨D,X,ν,L,d,⟨G,hfin,hmax,proposition_9 G F.started.evolution.contφ F.started.evolution.posφ⟩,
    ⟨hL,hν,hv,he,⟨Q,J,hQ,hJ,ht⟩,WeakRescale.radial_convergence hn' hQ hJ ht,hc₁⟩,
    ContinuousMap.coe_injective (unit_of_constant hv hconst)⟩

end UnifiedFlow.Image

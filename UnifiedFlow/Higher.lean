module

public import UnifiedFlow.FirstOrder
public import UnifiedFlow.Dilation

/-! # Higher order convergence on the sequence of §4.1

We now apply the uniform estimates to the solution of §4.1.
Every smoothly convergent subsequence has the limit found there.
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

/-- Continuation using the two-sided support, curvature and higher derivative estimates. -/
theorem existence (hn : 0 < n) (hp : -(n:ℝ)-1 < p)
    (hφ : Newton.Smooth φ) (hφ₀ : ∀ u : Sphere n, 0 < φ u.val)
    (hZ : InitialHypersurface Z) (h₀ : ∀ u, 0 < Embedding.support Z u)
    (had : Admissible p (restrictSphere φ) (Embedding.support Z)) :
    ∃ D X ν s z a r, restrictSphere s = Embedding.support Z ∧
      Path hn p φ s Z D X ν z a r := by
  obtain ⟨s,z,F⟩ := start hn hp hφ hφ₀ hZ h₀ had
  obtain ⟨D,X,ν,hX,a,r,U,h⟩ := start_motion F hφ hZ
  obtain ⟨l,R,hl,hh⟩ := F.bounds
  obtain ⟨x,y,hx,hr,hR⟩ := global_bounds hn hφ hφ₀ F.smooth F.positive F.started hl hh
  obtain ⟨u⟩ := directions_nonempty n
  have hu := hr 0 le_rfl u
  have E := F.started.evolution
  have hz : NormalizedSolution hn p φ s z :=
    ⟨F.initial,F.started.flow,E,E.bounds_of_radii (Regularity.smooth_datum φ (fun _ => rfl) hφ)
      (Regularity.smooth_of_slabs hφ F.started.flow) hx (hu.1.trans hu.2) hr hR⟩
  exact ⟨D,X,ν,s,z,a,r,F.support,hX,hz,U,h⟩

theorem Path.result {hn : 0 < n} {z : ℝ → Spherical.Space n} {a r : ℝ → ℝ}
    (F : Path hn p φ s Z D X ν z a r) (hφ : Newton.Smooth φ) :
    Solution p (restrictSphere φ) Z D X ν := by
  obtain ⟨hmax,hfin,hglobal⟩ := proposition_9_maximal hn hφ F.solution.evolution.posφ
    (Nonextendible.of_maximalMotion F.flow)
  refine ⟨F.flow,hfin,hmax,?_⟩
  rcases lt_or_ge p ((n:ℝ)+1) with h|h
  · exact proposition_9 F.flow F.solution.evolution.contφ F.solution.evolution.posφ
  exact (hglobal h).2

variable {g : Profile n} {c : ℝ} {L : Surface n}

/-- The order on the physical time interval has a cofinal sequence. -/
private theorem eventually_of_subsequence {ι : Type} [LinearOrder ι]
    {P : ι → Prop} {s : ℕ → ι}
    (hs : Tendsto s atTop atTop)
    (h : ∀ t : ℕ → ι, Tendsto t atTop atTop →
      ∃ l : ℕ → ℕ, ∀ᶠ i in atTop, P (t (l i))) :
    ∀ᶠ t in atTop, P t := by
  let : Nonempty ι := ⟨s 0⟩
  by_contra hn
  have hf : ∃ᶠ t in atTop, ¬ P t := not_eventually.mp hn
  choose t ht he using fun i => frequently_atTop.mp hf (s i)
  obtain ⟨l,hl⟩ := h t (tendsto_atTop_mono ht hs)
  obtain ⟨i,hi⟩ := hl.exists
  exact he _ hi

private theorem first_countable (E : Type) [NormedAddCommGroup E] :
    FirstCountableTopology E := inferInstance

/-- On the times selected in §4.1, every subsequence has a smooth
subsequence with the same limit. This applies to the whole family
when the C¹ limit is unique. -/
theorem Path.upgrade_along {hn : 0 < n} {z : ℝ → Spherical.Space n} {a r : ℝ → ℝ}
    (F : Path hn p φ s Z D X ν z a r)
    {ι : Type} [LinearOrder ι] {q : ι → D} {w : ℕ → ι} (hw : Tendsto w atTop atTop)
    (H : Hausdorff.C1 atTop (fun i => extend (Embedding.support (rescale (X (q i).val))))
      (extend (Embedding.support L))) :
    UnifiedFlow.SmoothLimit atTop (fun i => Embedding.support (rescale (X (q i).val)))
      (Embedding.support L) := by
  have sub (t : ℕ → ι) (ht : Tendsto t atTop atTop) :
      ∃ l : ℕ → ℕ, UnifiedFlow.SmoothLimit atTop
        (fun i => Embedding.support (rescale (X (q (t (l i))).val))) (Embedding.support L) := by
    let A := RadiiFlow.Orbit.Model n hn
    have B := F.solution.estimates.some
    have hk := A.compact_of_bounds B.openSet B.contains B.smooth B.bound
    have hz (i : ℕ) : z (r (q (t i)).val) ∈ closure (z '' Ici 0) :=
      subset_closure ⟨_,F.time.maps (q (t i)).prop,rfl⟩
    let : FirstCountableTopology (Spherical.Space n) := first_countable (Spherical.Space n)
    obtain ⟨x,hx,l,ml,hlim⟩ := hk.tendsto_subseq hz
    have h := F.limit (t:=q ∘ t ∘ l) hx hlim
    have he : normalized (Spherical.Space.S n x) = Embedding.support L := by
      ext u
      have h₁ := (Hausdorff.uniform_of_smooth h.1).tendsto_at u.prop
      have h₂ := (H.1.tendsto_at u.prop).comp (ht.comp ml.tendsto_atTop)
      simpa only [extend_dir] using tendsto_nhds_unique h₁ h₂
    rw [he] at h
    exact ⟨l,h⟩
  constructor
  · intro m
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    apply eventually_of_subsequence hw
    intro t ht
    obtain ⟨l,hl⟩ := sub t ht
    exact ⟨l,Metric.tendstoUniformlyOn_iff.mp (hl.1 m) ε hε⟩
  · intro m
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    apply eventually_of_subsequence hw
    intro t ht
    obtain ⟨l,hl⟩ := sub t ht
    exact ⟨l,Metric.tendstoUniformlyOn_iff.mp (hl.2 m) ε hε⟩

/-- Smooth convergence of the whole family to the limit of §4.1. -/
theorem Path.upgrade {hn : 0 < n} {z : ℝ → Spherical.Space n} {a r : ℝ → ℝ}
    (F : Path hn p φ s Z D X ν z a r)
    (H : C1Limit p (restrictSphere φ) D X L c) :
    FullLimit D X (Embedding.support L) := by
  obtain ⟨w,_,hw,_⟩ := F.sequence strictMono_id
  exact F.upgrade_along (q:=id) (L:=L) hw H.converges

/-- Apply the estimates of §4.2 to the maximal motion of §4.1.
By maximality the time intervals agree even for a finite lifetime.
By uniqueness the embeddings agree on this interval. -/
theorem Solution.estimates (G : Solution p g Z D X ν)
    (hn : 0 < n) (hp : -(n:ℝ)-1 < p)
    (hg : ChristoffelMinkowski.Paper.Smooth g) (hφ₀ : ∀ u, 0 < g u)
    (hZ : InitialHypersurface Z) (h₀ : ∀ u, 0 < Embedding.support Z u)
    (had : Admissible p g (Embedding.support Z)) :
    ∃ φ s z a r, restrictSphere φ = g ∧ Path hn p φ s Z D X ν z a r := by
  obtain ⟨φ,hφ,rfl⟩ := extend_weight hg
  obtain ⟨E,Y,μ,s,z,a,r,_,F⟩ := existence hn hp hφ hφ₀ hZ h₀ had
  have he : E = D := Set.Subset.antisymm
    (G.maximal.unique F.flow.domain F.flow.initial F.flow.flow).1
    (F.flow.unique G.maximal.domain G.maximal.initial G.maximal.flow).1
  subst E
  obtain ⟨_,hxy,_⟩ := G.maximal.unique F.flow.domain F.flow.initial F.flow.flow
  refine ⟨φ,s,z,a,r,rfl,G.maximal,F.solution,F.time,fun t ht => ?_⟩
  unfold Motion.support
  rw [hxy ht]
  exact F.repr t ht

/-- When uniqueness removes the subsequence in §4.1, smooth compactness
applies along the whole maximal time interval. -/
theorem Solution.upgrade_of_c1 (G : Solution p g Z D X ν) (H : C1Limit p g D X L c)
    (hn : 0 < n) (hp : -(n:ℝ)-1 < p)
    (hg : ChristoffelMinkowski.Paper.Smooth g) (hφ₀ : ∀ u, 0 < g u)
    (hZ : InitialHypersurface Z) (h₀ : ∀ u, 0 < Embedding.support Z u)
    (had : Admissible p g (Embedding.support Z)) :
    FullLimit D X (Embedding.support L) ∧ Limit p g D X L c ∧
      GeometricSubsequence p g D X L c := by
  obtain ⟨φ,s,z,a,r,rfl,P⟩ := G.estimates hn hp hg hφ₀ hZ h₀ had
  have hfull := P.upgrade H
  obtain ⟨t,mt,ht,_⟩ := P.sequence strictMono_id
  obtain ⟨B,K,hB,hK,hbk⟩ := H.bodies
  have hc := hbk.comp ht
  refine ⟨hfull,⟨H.smooth,H.normal,H.volume,H.equation,t,mt,ht,?_,?_⟩,
    B,K,hB,hK,t,mt,ht,hc,Hausdorff.c1_of_hausdorff
      (fun i => (hB (t i)).enclosed.smooth) hK.enclosed.smooth hc⟩
  · intro m
    rw [Metric.tendstoUniformlyOn_iff]
    exact fun ε hε => ht.eventually (Metric.tendstoUniformlyOn_iff.mp (hfull.1 m) ε hε)
  · intro m
    rw [Metric.tendstoUniformlyOn_iff]
    exact fun ε hε => ht.eventually (Metric.tendstoUniformlyOn_iff.mp (hfull.2 m) ε hε)

/-- The additional smooth convergence for p > n+1. -/
theorem Solution.upgrade (G : Solution p g Z D X ν) (H : C1Limit p g D X L c)
    (hn : 0 < n) (hp : (n:ℝ)+1 < p)
    (hg : ChristoffelMinkowski.Paper.Smooth g) (hφ₀ : ∀ u, 0 < g u)
    (hZ : InitialHypersurface Z) (h₀ : ∀ u, 0 < Embedding.support Z u)
    (had : Admissible p g (Embedding.support Z)) :
    FullLimit D X (Embedding.support L) ∧ Limit p g D X L c ∧
      GeometricSubsequence p g D X L c := by
  exact G.upgrade_of_c1 H hn (by linarith [Nat.cast_nonneg (α:=ℝ) n]) hg hφ₀ hZ h₀ had

/-- Additional smooth convergence of the same solution to the limit
in Theorem 1 for p > n+1. -/
theorem theorem_1_smooth (hn : 2 ≤ n) (hp : (n:ℝ)+1 < p)
    (hg : ChristoffelMinkowski.Paper.Smooth g) (hφ₀ : ∀ u, 0 < g u)
    (he : Symmetric g)
    (hZ : InitialHypersurface Z) (h₀ : ∀ u, 0 < Embedding.support Z u)
    (hs : Symmetric (Embedding.support Z)) :
    ∃ D X ν L c, Solution p g Z D X ν ∧
      (∀ t ∈ D, Symmetric (Motion.support X t)) ∧
      C1Limit p g D X L c ∧ Symmetric (Embedding.support L) ∧
      FullLimit D X (Embedding.support L) ∧ Limit p g D X L c ∧
      GeometricSubsequence p g D X L c := by
  obtain ⟨D,X,ν,L,c,G,hX,H,hL⟩ := theorem_1_c1 hn hp hg hφ₀ he hZ h₀ hs
  exact ⟨D,X,ν,L,c,G,hX,H,hL,G.upgrade H (by omega) hp hg hφ₀ hZ h₀ (Or.inl ⟨hs,he⟩)⟩

/-- Additional smooth convergence to the unit sphere in Theorem 3. -/
theorem theorem_3_smooth (hn : 2 ≤ n) (hp : (n:ℝ)+1 < p)
    (hZ : InitialHypersurface Z) (h₀ : ∀ u, 0 < Embedding.support Z u)
    (hm : (∫ u : Sphere n, (1 / Embedding.support Z u ^ (1-p)) • u.val ∂dω n) = 0) :
    ∃ D X ν L c, Solution p (fun _ => 1) Z D X ν ∧
      C1Limit p (fun _ => 1) D X L c ∧ Embedding.support L = 1 ∧ FullLimit D X 1 := by
  obtain ⟨D,X,ν,L,c,G,H,he⟩ := theorem_3_c1 hn hp hZ h₀ hm
  have hc : Centered p (fun _ => 1) (Embedding.support Z) :=
    (centered_iff continuous_const (fun _ => one_pos) (Embedding.support Z).continuous h₀).mpr
      (by simpa only [one_mul] using hm)
  have hg : ChristoffelMinkowski.Paper.Smooth (fun _ : Sphere n => (1:ℝ)) :=
    fun _ => ⟨fun _ => 1,contDiffAt_const,Eventually.of_forall fun _ => rfl⟩
  have hp' : 1 < p := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  have h := G.upgrade H (by omega) hp hg (fun _ => one_pos) hZ h₀
    (Or.inr ⟨hc,Or.inr ⟨fun _ => rfl,hp'.ne'⟩⟩)
  exact ⟨D,X,ν,L,c,G,H,he,by rw [← he]; exact h.1⟩

end UnifiedFlow

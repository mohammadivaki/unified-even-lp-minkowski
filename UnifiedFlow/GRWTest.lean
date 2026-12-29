module

public import UnifiedFlow.GRWNorm

/-! # The auxiliary function of Lemma 8 -/

@[expose] public section
noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open RadiiFlow RadiiFlow.Estimates RadiiFlow.Estimates.Least RadiiFlow.Gauss
open RadiiFlow.EvolutionTensor Spherical.Newton Homotopy Parabolic

namespace UnifiedFlow.GRW



variable {n : ℕ} {z : ℝ → Spherical.Space n} {t α : ℝ} {D : Set ℝ} {X : ℝ → Body n}

structure Slices (z : ℝ → Spherical.Space n) (D : Set ℝ) (X : ℝ → Body n) : Prop where
  strict : ∀ t ∈ D, (X t).Strict
  graph : ∀ t ∈ D, (X t).s = Spatial.extSupport (z t)
  density : ∀ t ∈ D, ∀ u, sigma n ((X t).radii u) = dens n z t u

theorem Slices.hom (hx : Slices z D X) (ht : t ∈ D) : Hom (X t).s := by
  rw [hx.graph t ht]
  exact homogeneous (z t)

theorem Slices.supp_eq (hx : Slices z D X) (ht : t ∈ D) (u : Directions n) :
    (X t).s u.val = supp z t u := by
  rw [hx.graph t ht]
  exact extend_dir _ _

def curvatureSq (X : ℝ → Body n) (a : ℝ × Directions n) := W (κ (X a.1) a.2)

def test (z : ℝ → Spherical.Space n) (X : ℝ → Body n) (α : ℝ) (a : ℝ × Directions n) :=
  Real.log (curvatureSq X a) / 2 - α * Real.log (supp z a.1 a.2)

variable [Nonempty (Fin n)]

theorem Slices.W_pos (hx : Slices z D X) (ht : t ∈ D) (u : Directions n) :
    0 < curvatureSq X (t,u) := by
  obtain ⟨i⟩ := ‹Nonempty (Fin n)›
  exact GRW.W_pos (fun j => k_pos _ _ j (hx.strict _ ht)) i

theorem Slices.moving (hx : Slices z D X) (ht : t ∈ D) (B : Body n)
    (u : Directions n) : normSq (inverse (timeMatrix B u z t)) = curvatureSq X (t,u) := by
  have he : timeMatrix B u z t = fixed B u (z t,u) := (fixed_at B u (z t)).symm
  rw [he]
  exact normSq_eq (fixed_principal B u (z t) (X t) (hx.graph _ ht) u (regular_pos u))
    (hx.strict _ ht u)

/-- A fixed orthonormal frame gives a continuous matrix representation in
a neighborhood of each point even if the principal curvatures coincide. -/
theorem Slices.continuous (hx : Slices z D X) (hc : ContinuousOn z D) :
    ContinuousOn (curvatureSq X) (D ×ˢ univ) := by
  intro p hp
  let B := X p.1
  let u := p.2
  let g (x : ℝ × Directions n) := fixed B u (z x.1,x.2)
  have he : g p = diag (B.radii u) :=
    (fixed_at _ _ _).trans (time_initial B u (z:=z) (t:=p.1) (hx.graph _ hp.1))
  have hg : ContinuousWithinAt g (D ×ˢ univ) p := by
    have hz : ContinuousWithinAt (fun x : ℝ × Directions n => (z x.1,x.2)) (D ×ˢ univ) p :=
      ((hc.comp continuous_fst.continuousOn (fun (x : ℝ × Directions n) (hx : x ∈ D ×ˢ univ) => hx.1)).prodMk
        continuous_snd.continuousOn) p hp
    exact (fixed_c B u (z p.1)).comp_continuousWithinAt (f:=fun x : ℝ × Directions n => (z x.1,x.2)) hz
  have hi : ContinuousAt inverse (g p) := by
    rw [he]; exact (inverse_c (hx.strict _ hp.1 u)).continuousAt
  have hf : ContinuousWithinAt (fun x => normSq (inverse (g x))) (D ×ˢ univ) p :=
    normSq_cont.continuousAt.comp_continuousWithinAt (hi.comp_continuousWithinAt hg)
  have hv : ContinuousAt (fun x : ℝ × Directions n => x.2.val) p :=
    continuous_subtypeVal.continuousAt.comp continuous_snd.continuousAt
  have hw : normSq (inverse (g p)) = curvatureSq X p :=
    normSq_eq (fixed_principal B u _ B (hx.graph _ hp.1) u (regular_pos u)) (hx.strict _ hp.1 u)
  unfold ContinuousWithinAt at hf ⊢
  rw [← hw]
  apply hf.congr'
  filter_upwards [self_mem_nhdsWithin,
    (hv.eventually (regular_near u)).filter_mono nhdsWithin_le_nhds] with x hx' hu
  exact normSq_eq (fixed_principal B u _ (X x.1) (hx.graph _ hx'.1) x.2 hu.2)
    (hx.strict _ hx'.1 _)

theorem Slices.test_cont (hx : Slices z D X) (hc : ContinuousOn z D) :
    ContinuousOn (test z X α) (D ×ˢ univ) := by
  have hh : ContinuousOn (fun x : ℝ × Directions n => supp z x.1 x.2) (D ×ˢ univ) :=
    ((((Spherical.Space.S n).continuous.comp_continuousOn hc).comp
      continuous_fst.continuousOn (fun (x : ℝ × Directions n) (hx : x ∈ D ×ˢ univ) => hx.1))).eval continuous_snd.continuousOn
  exact (((hx.continuous hc).log (fun x ht => (hx.W_pos ht.1 x.2).ne')).div_const _).sub
    (continuousOn_const.mul (hh.log (fun x ht => ((X x.1).positive x.2 |>.trans_eq (hx.supp_eq ht.1 x.2)).ne')))

end UnifiedFlow.GRW

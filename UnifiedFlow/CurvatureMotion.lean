module

public import UnifiedFlow.GRWUniform
public import RadiiFlow.Motion

/-! # Lemma 5. The homogeneous support and the moving normal -/

@[expose] public section
noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open RadiiFlow RadiiFlow.Motion RadiiFlow.Parabolic RadiiFlow.EvolutionTensor
open Spherical.Newton Homotopy LabelFlow Spherical.Space Continuation

namespace UnifiedFlow.Material

variable {n : ℕ} {D : Set ℝ} {p t : ℝ} {Y : ℝ → Surface n}
    {ν : ℝ → Sphere n → Sphere n} {f : Spherical.Space n}
    {s : ℝ → Ambient n → ℝ} {B : Body n} {u : Directions n}


def homogeneousPath (g : ℝ → Ambient n → ℝ) (r : ℝ) (x : Ambient n) :=
  ‖x‖ * g r (Continuation.unit x)

theorem at_unit (g : ℝ → Ambient n → ℝ) (r : ℝ) (v : Directions n) :
    homogeneousPath g r v.val = g r v.val := by simp [homogeneousPath,Continuation.unit]

theorem path_smooth (hg : Geometry D s) (ht : t ∈ D) {x : Ambient n} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (homogeneousPath s).uncurry (t,x) := by
  let v : Directions n := ⟨_,unit_mem hx⟩
  have hc : ContDiffAt ℝ ∞ (fun w : ℝ × Ambient n => (w.1,Continuation.unit w.2)) (t,x) :=
    by
      have hu : ContDiffAt ℝ ∞ Continuation.unit (t,x).2 := unit_smooth hx
      exact contDiffAt_fst.prodMk (hu.comp (f:=Prod.snd) (t,x) contDiffAt_snd)
  exact ((contDiffAt_norm ℝ hx).comp (f:=Prod.snd) (t,x) contDiffAt_snd).mul
    ((hg.smooth t ht v).comp (g:=s.uncurry) (t,x) hc)

theorem path_hom (hg : Geometry D s) (ht : t ∈ D) :
    Hom (homogeneousPath s t) := by
  constructor
  · intro a ha x
    rcases ha.eq_or_lt with rfl|hp
    · simp [homogeneousPath]
    simp [homogeneousPath,Continuation.unit,norm_smul,abs_of_pos hp,smul_smul,
      mul_assoc,hp.ne']
  · intro x hx
    exact (path_smooth hg ht hx).comp (f:=fun y => (t,y)) x
      (contDiffAt_const.prodMk contDiffAt_id)

theorem representative (hy : Solves n p (Spherical.Space.S n f) D Y ν) (hD : Window D) :
    ∃ s, Geometry D s ∧ (∀ r ∈ D, Hom (s r)) ∧
      (∀ r ∈ D, ∀ v : Directions n, s r v.val = Motion.support Y r v) ∧
      (∀ r ∈ D, ∀ x : Ambient n, x ≠ 0 → ContDiffAt ℝ ∞ s.uncurry (r,x)) := by
  obtain ⟨g,hg,he⟩ := hy.geometry hD
  refine ⟨homogeneousPath g,⟨fun _ ht v => path_smooth hg ht (unit_ne v),?_,?_⟩,
    fun _ ht => path_hom hg ht,fun r hr v => (at_unit g r v).trans (he r hr v),
    fun _ ht _ hx => path_smooth hg ht hx⟩
  · intro r hr v
    rw [at_unit]
    exact hg.positive _ hr _
  · intro r hr v
    simp only [at_unit]
    exact hg.radii _ hr _

structure Data (D : Set ℝ) (p : ℝ) (f : Spherical.Space n)
    (Y : ℝ → Surface n) (ν : ℝ → Sphere n → Sphere n)
    (s : ℝ → Ambient n → ℝ) (t : ℝ) (B : Body n) : Prop where
  sol : Solves n p (Spherical.Space.S n f) D Y ν
  window : Window D
  geom : Geometry D s
  homogen : ∀ r ∈ D, Hom (s r)
  values : ∀ r ∈ D, ∀ v : Directions n, s r v.val = Motion.support Y r v
  smooth : ∀ r ∈ D, ∀ x : Ambient n, x ≠ 0 → ContDiffAt ℝ ∞ s.uncurry (r,x)
  atTime : t ∈ D
  graph : B.s = s t
  strict : B.Strict

theorem data_exists (hy : Solves n p (Spherical.Space.S n f) D Y ν) (hD : Window D)
    (ht : t ∈ D) : ∃ s B, Data D p f Y ν s t B := by
  obtain ⟨g,hg,hh,he,hs⟩ := representative hy hD
  obtain ⟨C,hb,hc⟩ := hg.model ht
  exact ⟨g,C,hy,hD,hg,hh,he,hs,ht,hb,hc⟩

namespace Data

variable (H : Data D p f Y ν s t B) (v : Directions n) (y : Sphere n)
include H

theorem hom : Hom B.s := H.graph.symm ▸ H.homogen _ H.atTime

theorem radii : PrincipalRadii (Motion.support Y t) v (B.radii v) := by
  refine ⟨H.strict _ ,?_⟩
  have he := B.principal v
  simp only [H.graph,H.values _ H.atTime] at he
  exact he

theorem sigma_eq : sigma n (B.radii v) = Motion.density n s t v := by
  have hr : PrincipalRadii (fun w : Directions n => s t w.val) v (B.radii v) := by
    simp only [H.values _ H.atTime]
    exact H.radii v
  rw [sigma,Motion.density,Newton.density_eq n (H.geom.spatial H.atTime) hr]

theorem position : Y t y = G s t (ν t y).val :=
  H.geom.gauss H.atTime (H.sol.outward _ H.atTime) (H.values _ H.atTime) y

theorem speed_eq : dt s t v.val = GRW.speedAt B v p f := by
  obtain ⟨y,hy⟩ := H.sol.surjective H.atTime v
  have hh := (H.sol.components H.window le_rfl H.geom H.values H.atTime y).1
  rw [hy] at hh
  rw [hh,GRW.speedAt,σ_initial B v n H.hom,H.sigma_eq v,Θ,
    show Continuation.unit v.val = v.val by simp [Continuation.unit],
    H.graph,H.values _ H.atTime,Estimates.Spatial.extSupport,extend_dir,RadiiFlow.speed]

theorem dt_hom {x : Ambient n} (hx : x ≠ 0) :
    dt s t x = ‖x‖ * dt s t (Continuation.unit x) := by
  have ht := H.atTime
  have hd := has_dt ((H.smooth _ ht _ hx).differentiableAt (by simp))
  have hv := has_dt ((H.geom.smooth _ ht ⟨_,unit_mem hx⟩).differentiableAt (by simp))
  have he (r) (hr : r ∈ D) : s r x = ‖x‖ * s r (Continuation.unit x) := by
    rw [← (H.homogen r hr).hom _ (norm_nonneg x),Continuation.unit,smul_smul,
      mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx),one_smul]
  exact ((hd.hasDerivWithinAt).derivWithin (H.window.unique ht)).symm.trans
    (((hv.const_mul ‖x‖).hasDerivWithinAt.congr he (he _ ht)).derivWithin (H.window.unique ht))

theorem velocity_germ [Nonempty (Fin n)] :
    dt s t =ᶠ[𝓝 v.val] EvolutionTensor.velocity B v n p f 0 := by
  filter_upwards [regular_near v] with x hx
  let a : Directions n := ⟨_,unit_mem hx.1⟩
  have he : σ B v n x = σ B a n a.val := by
    rw [σ_initial B a n H.hom,EvolutionTensor.σ,sigma,
      (EvolutionTensor.principal B v hx.1 H.hom hx.2).matrixPk_eq]
  rw [H.dt_hom hx.1,show dt s t (Continuation.unit x) = _ from H.speed_eq a,
    GRW.speedAt,EvolutionTensor.velocity,he,mul_zero,sub_zero]
  have h₀ : Continuation.unit a.val = a.val := by simp [Continuation.unit]
  rw [Θ,Θ,h₀]

end Data

end UnifiedFlow.Material

module

public import UnifiedFlow.CurvatureNormal

/-! # The shape operator in a moving normal chart -/

@[expose] public section
noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open RadiiFlow RadiiFlow.Motion RadiiFlow.Parabolic RadiiFlow.EvolutionTensor
open Spherical.Newton Homotopy LabelFlow Spherical.Space Continuation

namespace UnifiedFlow.Material

variable {n : ℕ} {B : Body n} {u : Directions n} {p : ℝ} {f : Spherical.Space n}
    {D : Set ℝ} {t : ℝ} {Y : ℝ → Surface n}
    {ν : ℝ → Sphere n → Sphere n} {s : ℝ → Ambient n → ℝ}


open GRW Pinching Evolution Estimates
variable (B u s) (i j : Fin n)

/-- The radius matrix and its inverse in the frame transported
on radial geodesics from the chosen normal. -/
def spatial (r : ℝ) (x : Ambient n) : Newton.Mat n :=
  fun i j => dd (s r) (Continuation.unit x) (transport B u i x) (transport B u j x)

def operator (r : ℝ) (x : Ambient n) := inverse (spatial B u s r x)

def component (r : ℝ) (x : Ambient n) := operator B u s r x i j

theorem spatial_at (r : ℝ) : spatial B u s r u.val i j =
    dd (s r) u.val (direction B u i) (direction B u j) := by
  simp [spatial,transport,Continuation.unit]

theorem spatial_principal [Nonempty (Fin n)] (r : ℝ) (C : Body n)
    (hy : C.s = s r) (hh : Hom C.s) (v : Directions n) (hp : 0 < regular u v.val) :
    PrincipalMatrix (C.radii v) (spatial B u s r v.val) := by
  have hn := unit_ne v
  have hv : Continuation.unit v.val = v.val := by simp [Continuation.unit]
  have ht (a) : ⟪v.val,transport B u a v.val⟫ = 0 := by
    simpa only [hv] using EvolutionTensor.tangent B u a hn hp
  let g (a) : Tangent v := ⟨_,Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (ht a)⟩
  have hg : Orthonormal ℝ g := by
    exact orthonormal_iff_ite.mpr fun a b =>
      orthonormal_iff_ite.mp (EvolutionTensor.orthonormal B u hn hp) a b
  let e := basis C v
  let f := OrthonormalBasis.mk hg (hg.linearIndependent.span_eq_top_of_card_eq_finrank
    (Module.finrank_eq_card_basis e.toBasis).symm).ge
  let P := principalFrame 1 (C.radii v) 0 0 0 0
  suffices Spectral P (spatial B u s r v.val) from this.principal
  refine ⟨fun i j => ⟪e i,f j⟫,fun i j => ?_,fun i => ?_,fun i j => ?_⟩
  · have h₀ := e.sum_inner_mul_inner (f i) (f j)
    rw [f.inner_eq_ite] at h₀
    simpa only [real_inner_comm _ (f i)] using h₀
  · simpa only [_root_.sq,e.norm_eq_one,one_mul] using f.sum_sq_inner_left (e i)
  · change spatial B u s r v.val i j = ∑ m, C.radii v m * ⟪e m,f i⟫ * ⟪e m,f j⟫
    have he : spatial B u s r v.val i j = form C.s v.val (g i).val (g j).val := by
      rw [spatial,hv,hh.form_eq hn,hy]
    rw [he]
    simpa only [e,f,OrthonormalBasis.coe_mk] using! bilinear C v (g i) (g j)


theorem inverse_principal {R : Fin n → ℝ} {M : Newton.Mat n}
    (h : PrincipalMatrix R M) (hr : ∀ i, 0 < R i) :
    PrincipalMatrix R⁻¹ (inverse M) := by
  obtain ⟨P,U,hU,hM⟩ := h
  let A := Matrix.of M
  have he : Matrix.diagonal R * Matrix.diagonal R⁻¹ = (1:Square n) := by
    rw [Matrix.diagonal_mul_diagonal]
    simpa only [Pi.inv_apply, mul_inv_cancel₀ (hr _).ne'] using
      (Matrix.diagonal_one (n := Fin n) (α := ℝ))
  have hi : A⁻¹ = P * Matrix.diagonal R⁻¹ * U := by
    apply Matrix.inv_eq_right_inv
    rw [← mul_assoc,← mul_assoc,show A*P = _ from hM,mul_assoc P,he,mul_one,hU]
  refine ⟨P,U,hU,?_⟩
  change A⁻¹ * P = P * Matrix.diagonal R⁻¹
  rw [hi,mul_assoc _ U P,mul_eq_one_comm.mp hU,mul_one]

variable {B s}
namespace Data
variable (H : Data D p f Y ν s t B)
include H

theorem operator_principal [Nonempty (Fin n)] (r : ℝ) (hr : r ∈ D)
    (v : Directions n) (hp : 0 < regular u v.val) :
    ∃ R, PrincipalRadii (Motion.support Y r) v R ∧
      PrincipalMatrix R⁻¹ (operator B u s r v.val) := by
  obtain ⟨C,hb,hc⟩ := H.geom.model hr
  refine ⟨C.radii v,⟨hc _,?_⟩,
    inverse_principal (spatial_principal B u s r C hb
      (hb.symm ▸ H.homogen _ hr) v hp) (hc _)⟩
  have he := C.principal v
  simp only [hb,H.values _ hr] at he
  exact he

theorem spatial_germ : spatial B u s t =ᶠ[𝓝 u.val] shape B u := by
  filter_upwards [regular_near u] with x hx
  funext a b
  rw [spatial,shape_entry B u a b hx.1 H.hom,H.hom.form_eq (unit_ne ⟨_,unit_mem hx.1⟩),H.graph]

theorem spatial_diag : spatial B u s t u.val = Newton.diag (B.radii u) :=
  (H.spatial_germ u).eq_of_nhds.trans (shape_initial B u H.hom)

theorem operator_germ : operator B u s t =ᶠ[𝓝 u.val] op B u := by
  filter_upwards [H.spatial_germ u] with x hx
  exact congrArg inverse hx

theorem smooth_spatial : ContDiffAt ℝ ∞ (spatial B u s).uncurry (t,u.val) := by
  have hu : ContDiffAt ℝ ∞ Continuation.unit (t,u.val).2 := unit_smooth (unit_ne u)
  have hc : ContDiffAt ℝ ∞ (fun w : ℝ × Ambient n => (w.1,Continuation.unit w.2)) (t,u.val) :=
    contDiffAt_fst.prodMk (hu.comp (f:=Prod.snd) (t,u.val) contDiffAt_snd)
  have hg : ContDiffAt ℝ ∞ (dx (dx s)).uncurry (t,Continuation.unit u.val) := by
    rw [show Continuation.unit u.val = u.val by simp [Continuation.unit]]
    exact smooth_dx (smooth_dx (H.geom.smooth _ H.atTime u))
  have he (a) : ContDiffAt ℝ ∞ (transport B u a) (t,u.val).2 :=
    contDiffAt_const.sub ((q_c B u a).smul (contDiffAt_const.add hu))
  refine contDiffAt_pi.mpr fun a => contDiffAt_pi.mpr fun b => ?_
  exact ((hg.comp (g:=(dx (dx s)).uncurry) (t,u.val) hc).clm_apply
    ((he a).comp (f:=Prod.snd) (t,u.val) contDiffAt_snd)).clm_apply
    ((he b).comp (f:=Prod.snd) (t,u.val) contDiffAt_snd)

theorem smooth_component : ContDiffAt ℝ ∞ (component B u s i j).uncurry (t,u.val) := by
  have hc : ContDiffAt ℝ ∞ inverse ((spatial B u s).uncurry (t,u.val)) := by
    change ContDiffAt ℝ ∞ inverse (spatial B u s t u.val)
    rw [H.spatial_diag u]
    exact inverse_c (H.strict u)
  exact contDiffAt_pi.mp (contDiffAt_pi.mp (hc.comp (t,u.val) (H.smooth_spatial u)) i) j

end Data

end UnifiedFlow.Material

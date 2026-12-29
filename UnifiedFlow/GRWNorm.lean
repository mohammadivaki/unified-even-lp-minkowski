module

public import UnifiedFlow.GRWFrame

/-! # The squared norm of the second fundamental form -/

@[expose] public section
noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open RadiiFlow RadiiFlow.Estimates RadiiFlow.Estimates.Least RadiiFlow.Gauss
open RadiiFlow.EvolutionTensor Spherical.Newton Homotopy Parabolic

namespace UnifiedFlow.GRW

variable {n : ℕ} (B : Body n) (u : Directions n) (i j a b : Fin n)


open Pinching Evolution Continuation

def normSq (A : Newton.Mat n) := ∑ i, ∑ j, A i j * A j i

theorem normSq_cont : Continuous (normSq (n:=n)) := by
  unfold normSq
  fun_prop

theorem normSq_eq {r : Fin n → ℝ} {M : Newton.Mat n}
    (h : PrincipalMatrix r M) (hr : ∀ i, 0 < r i) :
    normSq (inverse M) = W r⁻¹ := by
  obtain ⟨R,U,hU,hM⟩ := h
  let A := Matrix.of M
  have he : Matrix.diagonal r * Matrix.diagonal r⁻¹ = (1:Square n) := by
    rw [Matrix.diagonal_mul_diagonal]
    simpa only [Pi.inv_apply, mul_inv_cancel₀ (hr _).ne'] using
      (Matrix.diagonal_one (n := Fin n) (α := ℝ))
  have hi : A⁻¹ = R * Matrix.diagonal r⁻¹ * U := by
    apply Matrix.inv_eq_right_inv
    rw [← mul_assoc,← mul_assoc,show A*R = _ from hM,mul_assoc R,he,mul_one,hU]
  have h₀ : A⁻¹ * R = R * Matrix.diagonal r⁻¹ := by
    rw [hi,mul_assoc _ U R,mul_eq_one_comm.mp hU,mul_one]
  have hs : normSq (inverse M) = (A⁻¹ * A⁻¹).trace := by
    rw [Matrix.trace]
    exact Finset.sum_congr rfl fun i _ => Matrix.mul_apply.symm
  rw [hs,show A⁻¹ * A⁻¹ = (A⁻¹ * A⁻¹ * R)*U by rw [mul_assoc,hU,mul_one],
    mul_assoc A⁻¹ A⁻¹ R,h₀,← mul_assoc A⁻¹ R,h₀,mul_assoc R,Matrix.diagonal_mul_diagonal,
    Matrix.trace_mul_cycle,mul_eq_one_comm.mp hU,Matrix.one_mul,Matrix.trace_diagonal]
  simp [W,_root_.sq]

def fixed (x : Spherical.Space n × Directions n) : Newton.Mat n :=
  fun i j => Spherical.Space.second n x.1 x.2
    (transport B u i x.2.val) (transport B u j x.2.val)

theorem transport_c :
    ContinuousAt (fun v : Directions n => transport B u i v.val) u := by
  have hc : ContinuousAt (transport B u i) u.val :=
    continuousAt_const.sub ((q_c B u i).continuousAt.smul
      (continuousAt_const.add (unit_smooth (unit_ne u)).continuousAt))
  exact hc.comp continuous_subtypeVal.continuousAt

theorem fixed_c (y : Spherical.Space n) : ContinuousAt (fixed B u) (y,u) := by
  refine continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => ?_
  have h : Continuous (fun x : Spherical.Space n × Directions n => Spherical.Space.second n x.1 x.2) :=
    ((Spherical.Space.second n).continuous.comp continuous_fst).eval continuous_snd
  have hc (a) : ContinuousAt (fun x : Spherical.Space n × Directions n =>
      transport B u a x.2.val) (y,u) :=
    (transport_c B u a).comp (f:=Prod.snd) (x:=(y,u)) continuous_snd.continuousAt
  exact (h.continuousAt.clm_apply (hc i)).clm_apply (hc j)

theorem fixed_at (y : Spherical.Space n) :
    fixed B u (y,u) = timeMatrix B u (fun _ => y) 0 := by
  funext i j
  simp [fixed,timeMatrix,transport,Spherical.Space.second_apply,Spatial.extSupport,dd]

theorem fixed_principal [Nonempty (Fin n)] (y : Spherical.Space n) (C : Body n)
    (hy : C.s = Spatial.extSupport y) (v : Directions n) (hp : 0 < regular u v.val) :
    PrincipalMatrix (C.radii v) (fixed B u (y,v)) := by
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
  suffices Spectral P (fixed B u (y,v)) from this.principal
  refine ⟨fun i j => ⟪e i,f j⟫,fun i j => ?_,fun i => ?_,fun i j => ?_⟩
  · have h₀ := e.sum_inner_mul_inner (f i) (f j)
    rw [f.inner_eq_ite] at h₀
    simpa only [real_inner_comm _ (f i)] using h₀
  · simpa only [_root_.sq,e.norm_eq_one,one_mul] using f.sum_sq_inner_left (e i)
  · change fixed B u (y,v) i j = ∑ m, C.radii v m * ⟪e m,f i⟫ * ⟪e m,f j⟫
    have hh : Hom C.s := hy.symm ▸ homogeneous y
    have he : fixed B u (y,v) i j = form C.s v.val (g i).val (g j).val := by
      rw [fixed,hh.form_eq hn,hy,Spherical.Space.second_apply]
      rfl
    rw [he]
    simpa only [e,f,OrthonormalBasis.coe_mk] using! bilinear C v (g i) (g j)

end UnifiedFlow.GRW

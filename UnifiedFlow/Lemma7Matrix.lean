module

public import UnifiedFlow.Polar
public import ChristoffelMinkowski.SpacePath
import TauCeti.Analysis.Calculus.Deriv.Matrix
import TauCeti.LinearAlgebra.Matrix.Diagonal

/-! # Variation of the density of the polar body in a principal frame -/

@[expose] public section
noncomputable section

open Set Metric Real ConvexBody Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open RadiiFlow

namespace UnifiedFlow.Polar

variable {n : ℕ} {D : Set ℝ} {t p : ℝ} {φ : Profile n}

namespace Body

theorem support_smooth (A : Body n) (u : Directions n) :
    ContDiffAt ℝ ∞ A.K.innerSupportFun u.val :=
  ((isSmoothStrictlyConvex_def _).mp A.smooth).1.contDiffAt
    (isClosed_singleton.isOpen_compl.mem_nhds (norm_ne_zero_iff.mp (by simp)))

def entries {u : Directions n} (e : OrthonormalBasis (Fin n) ℝ (Tangent u))
    (h : Ambient n → ℝ) :=
  Matrix.of fun i j => fderiv ℝ (fderiv ℝ h) u.val (e j).val (e i).val

theorem entries_eq {u : Directions n} (e : OrthonormalBasis (Fin n) ℝ (Tangent u))
    {h : Ambient n → ℝ} (hh : ContDiffAt ℝ ∞ h u.val) :
    entries e h = LinearMap.toMatrix e.toBasis e.toBasis (tangentialHessian h u.val) := by
  ext i j
  rw [LinearMap.toMatrix_apply,OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply,OrthonormalBasis.coe_toBasis,real_inner_comm,
    inner_tangentialHessian_eq]
  let L := (toDual ℝ (Ambient n)).toContinuousLinearEquiv
  have he : fderiv ℝ (gradient h) u.val = L.symm.toContinuousLinearMap.comp
      (fderiv ℝ (fderiv ℝ h) u.val) :=
    (L.symm.toContinuousLinearMap.hasFDerivAt.comp u.val
      ((hh.fderiv_right (m:=∞) (by simp)).differentiableAt (by simp)).hasFDerivAt).fderiv
  rw [he,ContinuousLinearMap.comp_apply]
  exact (congrArg (fun f : StrongDual ℝ (Ambient n) => f (e i).val) (L.apply_symm_apply _)).symm

theorem entries_det (A : Body n) {u : Directions n}
    (e : OrthonormalBasis (Fin n) ℝ (Tangent u)) :
    (entries e A.K.innerSupportFun).det = A.S u := by
  rw [entries_eq e (A.support_smooth u),LinearMap.det_toMatrix,S,gaussCurvature_def,inv_inv]

theorem principal (A : Body n) (u : Directions n) :
    ∃ (e : OrthonormalBasis (Fin n) ℝ (Tangent u)) (r : Fin n → ℝ),
      (∀ i, 0 < r i) ∧ entries e A.K.innerSupportFun = Matrix.diagonal r ∧
        ∏ i, r i = A.S u := by
  obtain ⟨_,_,e,ρ,_,_,he,hρ,_⟩ := Paper.principal_radii_curvatures A.smooth.isC2Plus
    ⟨0,A.inside⟩ u
  have hd : entries e A.K.innerSupportFun = Matrix.diagonal ρ := by
    rw [entries_eq e (A.support_smooth u)]
    ext i j
    rw [LinearMap.toMatrix_apply,OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply,OrthonormalBasis.coe_toBasis,he]
    rw [real_inner_smul_right,OrthonormalBasis.inner_eq_ite,Matrix.diagonal_apply]
    split <;> simp_all
  exact ⟨e,ρ,hρ.1,hd,by rw [← A.entries_det e,hd,Matrix.det_diagonal]⟩

end Body

namespace Family
open Spherical.Space Body
variable (P : Family n D)

def b (t : ℝ) := (P.B t).dual.K.innerSupportFun
def w := dt P.b

theorem smooth_b (ht : t ∈ interior D) (u : Directions n) :
    ContDiffAt ℝ ∞ P.b.uncurry (t,u.val) :=
  (P.dual_smooth (interior_subset ht) u).contDiffAt (prod_mem_nhds (mem_interior_iff_mem_nhds.mp ht)
    univ_mem)

theorem smooth_w (ht : t ∈ interior D) (u : Directions n) :
    ContDiffAt ℝ ∞ (P.w t) u.val :=
  (smooth_dt (P.smooth_b ht u)).comp (f := fun x => (t,x)) u.val
    (contDiffAt_const.prodMk contDiffAt_id)

theorem X_time (ht : t ∈ interior D) (u : Directions n) :
    HasDerivAt (fun s => (P.B s).dual.X u) (gradient (P.w t) u.val) t := by
  have hc := P.smooth_b ht u
  have hd := has_dt (g := dx P.b) ((smooth_dx hc).differentiableAt (by simp))
  rw [dt_dx (hc.of_le (by simp))] at hd
  let L := (toDual ℝ (Ambient n)).symm.toContinuousLinearEquiv
  exact L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hd

theorem entries_time (ht : t ∈ interior D) {u : Directions n}
    (e : OrthonormalBasis (Fin n) ℝ (Tangent u)) (i j : Fin n) :
    HasDerivAt (fun s => entries e (P.b s) i j) (entries e (P.w t) i j) t := by
  have hc := P.smooth_b ht u
  have hd := has_dt (g := dx (dx P.b))
    ((smooth_dx (smooth_dx hc)).differentiableAt (by simp))
  rw [dt_dx_dx hc] at hd
  simpa only [entries,Matrix.of_apply,map_zero,add_zero] using!
    ((hd.clm_apply (hasDerivAt_const _ (e j).val)).clm_apply (hasDerivAt_const _ (e i).val))

theorem density_time (ht : t ∈ interior D) {u : Directions n}
    (e : OrthonormalBasis (Fin n) ℝ (Tangent u)) {r : Fin n → ℝ}
    (hr : ∀ i, 0 < r i) (he : entries e (P.b t) = Matrix.diagonal r) :
    HasDerivAt (fun s => P.density s u)
      (P.density t u * ∑ i, (r i)⁻¹ * entries e (P.w t) i i) t := by
  have hdet (s : ℝ) : (entries e (P.b s)).det = P.density s u := (P.B s).dual.entries_det e
  have hn : IsUnit (entries e (P.b t)).det :=
    isUnit_iff_ne_zero.mpr (by rw [hdet]; exact ((P.B t).dual.S_pos u).ne')
  have hd := Matrix.hasDerivAt_det_of_entries (A:=fun s => entries e (P.b s))
    (A':=entries e (P.w t)) (P.entries_time ht e) hn
  simp only [hdet] at hd
  rw [he, Matrix.inv_diagonal_of_ne_zero (fun i => (hr i).ne')] at hd
  simpa only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul,Pi.inv_apply] using hd

end Family
end UnifiedFlow.Polar

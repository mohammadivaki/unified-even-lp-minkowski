module

public import UnifiedFlow.GRWTest

/-! # Derivatives of the squared norm -/

@[expose] public section
noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open RadiiFlow RadiiFlow.Estimates RadiiFlow.Estimates.Least RadiiFlow.Gauss
open RadiiFlow.EvolutionTensor Spherical.Newton Homotopy Parabolic

namespace UnifiedFlow.GRW

variable {n : ℕ} (B : Body n) (u : Directions n) (i j a b : Fin n)


def fields (y : Ambient n) := normSq (op B u y)

def squares := ∑ a, ∑ b, (V₁ B u i a b)^2

def lapEntry := ∑ a, κ B u a * V₂ B u i a a

theorem fields_c (h : Hom B.s) (hs : B.Strict) :
    ContDiffAt ℝ ∞ (fields B u) u.val := by
  have hc := op_c B u h hs
  have hv (a b) := contDiffAt_pi.mp (contDiffAt_pi.mp hc a) b
  unfold fields normSq
  exact ContDiffAt.sum fun a _ => ContDiffAt.sum fun b _ => (hv a b).mul (hv b a)

theorem fields_zero (h : Hom B.s) (hs : B.Strict) :
    fields B u u.val = W (κ B u) := by
  simp [fields,op_initial B u h hs,normSq,diag,W,_root_.sq]

theorem V₁_symm (h : Hom B.s) (hs : B.Strict) :
    V₁ B u i a b = V₁ B u i b a := by
  rw [V₁_eq B u i a b h hs,V₁_eq B u i b a h hs,M,symmetric B u i a b h,mul_comm (B.radii u a)]

private theorem diag_sum (v : Fin n → ℝ) (A : Newton.Mat n) :
    (∑ a, ∑ b, (A a b * diag v b a + diag v a b * A b a)) =
      2 * ∑ a, v a * A a a := by
  simp [diag,Finset.sum_add_distrib,mul_comm,two_mul]

theorem fields_first (h : Hom B.s) (hs : B.Strict) :
    d (fields B u) u.val (direction B u i) = 2 * traceGrad B u i := by
  have hc := op_c B u h hs
  have hv (a b) := contDiffAt_pi.mp (contDiffAt_pi.mp hc a) b
  have hf (a b) := (hv a b).differentiableAt (by simp)
  have he (a) : ContDiffAt ℝ ∞ (fun x b => op B u x a b * op B u x b a) u.val :=
    contDiffAt_pi.mpr fun b => (hv a b).mul (hv b a)
  have hg : ContDiffAt ℝ ∞ (fun x a => ∑ b, op B u x a b * op B u x b a) u.val :=
    contDiffAt_pi.mpr fun a => ContDiffAt.sum (fun b _ => (hv a b).mul (hv b a))
  refine (d_sum _ hg).trans ?_
  rw [traceGrad,← diag_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [d_sum _ (he a)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [d_mul _ (hf a b) (hf b a),op_initial B u h hs,
    d_entry _ (hc.differentiableAt (by simp)),d_entry _ (hc.differentiableAt (by simp))]
  rfl

theorem fields_second (h : Hom B.s) (hs : B.Strict) :
    dd (fields B u) u.val (direction B u i) (direction B u i) =
      2 * lapEntry B u i + 2 * squares B u i := by
  have hc := op_c B u h hs
  have hv (a b) := contDiffAt_pi.mp (contDiffAt_pi.mp hc a) b
  have he (a) : ContDiffAt ℝ ∞ (fun x b => op B u x a b * op B u x b a) u.val :=
    contDiffAt_pi.mpr fun b => (hv a b).mul (hv b a)
  have hg : ContDiffAt ℝ ∞ (fun x a => ∑ b, op B u x a b * op B u x b a) u.val :=
    contDiffAt_pi.mpr fun a => ContDiffAt.sum (fun b _ => (hv a b).mul (hv b a))
  refine (dd_sum _ _ hg).trans ?_
  rw [lapEntry,← diag_sum,squares,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [dd_sum _ _ (he a),Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [dd_mul _ _ (hv a b) (hv b a),op_initial B u h hs,
    d_entry _ (hc.differentiableAt (by simp)),d_entry _ (hc.differentiableAt (by simp)),
    dd_entry _ _ hc,dd_entry _ _ hc]
  have hv₁ := V₁_symm B u i a b h hs
  unfold V₁ at hv₁
  unfold V₁ V₂
  rw [hv₁]
  ring

theorem norm_time {t : ℝ} {Y : ℝ → Newton.Mat n} {T : Newton.Mat n} {v : Fin n → ℝ}
    (hy : HasDerivAt Y T t) (h₀ : Y t = diag v) :
    HasDerivAt (fun s => normSq (Y s)) (2 * ∑ a, v a * T a a) t := by
  have hd (a b) := hasDerivAt_pi.mp (hasDerivAt_pi.mp hy a) b
  rw [← diag_sum]
  refine HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun b _ => ?_
  simpa only [h₀] using! (hd a b).mul (hd b a)

end UnifiedFlow.GRW

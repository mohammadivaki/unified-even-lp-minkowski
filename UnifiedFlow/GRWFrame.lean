module

public import UnifiedFlow.GRWDiscard
public import RadiiFlow.EvolutionTensor

/-! # The shape operator in a moving principal frame -/

@[expose] public section
noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open RadiiFlow RadiiFlow.Estimates RadiiFlow.Estimates.Least RadiiFlow.Gauss
open RadiiFlow.EvolutionTensor Spherical.Newton Homotopy Parabolic

namespace UnifiedFlow.GRW

variable {n : ℕ} (B : Body n) (u : Directions n) (i j a b : Fin n)


def κ := (B.radii u i)⁻¹

def op := inverse ∘ shape B u

def V₁ := d (op B u) u.val (direction B u i)

def V₂ := dd (op B u) u.val (direction B u i) (direction B u i)

def M := d (shape B u) u.val (direction B u i)

def H₁ : Three n := fun i a b => κ B u i * V₁ B u i a b

def grad := densityFirst n (B.radii u) (M B u i)

def sq := ∑ a, (∑ b, (M B u i a b)^2 / B.radii u b) / B.radii u a

theorem k_pos (hs : B.Strict) : 0 < κ B u i := inv_pos.mpr (hs u i)

theorem op_initial (h : Hom B.s) (hs : B.Strict) :
    op B u u.val = diag (κ B u) := by
  rw [op,Function.comp_apply,shape_initial B u h,inverse_initial (hs u)]
  rfl

theorem op_c (h : Hom B.s) (hs : B.Strict) :
    ContDiffAt ℝ ∞ (op B u) u.val :=
  inverse_comp (shape_c B u) (hs u) (shape_initial B u h)

theorem V₁_eq (h : Hom B.s) (hs : B.Strict) :
    V₁ B u i a b = - M B u i a b / (B.radii u a * B.radii u b) :=
  d_inverse _ _ _ (shape_c B u) (hs u) (shape_initial B u h)

theorem H_codazzi (h : Hom B.s) (hs : B.Strict) : Codazzi (H₁ B u) := by
  constructor
  · intro j k l
    rw [H₁,H₁,V₁_eq B u j k l h hs,V₁_eq B u k j l h hs,M,M,codazzi B u j k l h]
    unfold κ
    ring
  · intro j k l
    rw [H₁,H₁,V₁_eq B u j k l h hs,V₁_eq B u j l k h hs,M,symmetric B u j k l h,mul_comm (B.radii u k)]

theorem S_eq (h : Hom B.s) (hs : B.Strict) :
    S (κ B u) (row (H₁ B u) i) = -κ B u i * grad B u i := by
  have he : grad B u i = ∑ a, M B u i a a / B.radii u a :=
    top_first (hs u) (Newton.diagonal (M B u i))
  rw [S,he,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [row,H₁,V₁_eq B u i a a h hs]
  have hi := hs u i
  have ha := hs u a
  unfold κ
  field_simp

theorem cost_eq (h : Hom B.s) (hs : B.Strict) :
    (∑ a, ∑ b, cost (κ B u) (H₁ B u) i a b) =
      κ B u i ^ 3 * sq B u i + κ B u i * ∑ a, ∑ b, (V₁ B u i a b)^2 := by
  rw [sq,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_div,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [cost,H₁,V₁_eq B u i a b h hs]
  have hi := hs u i
  have ha := hs u a
  have hb := hs u b
  unfold κ
  field_simp

def traceGrad := ∑ a, κ B u a * V₁ B u i a a

theorem E_eq (hs : B.Strict) :
    E (κ B u) (row (H₁ B u) i) i =
      κ B u i * (2 * traceGrad B u i ^ 2 / W (κ B u)) := by
  have hq : Q (κ B u) (row (H₁ B u) i) = κ B u i * traceGrad B u i := by
    rw [Q,traceGrad,Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [row,H₁]; ring
  rw [E,hq]
  have hi := k_pos B u i hs
  have hw := W_pos (fun j => k_pos B u j hs) i
  field_simp

end UnifiedFlow.GRW

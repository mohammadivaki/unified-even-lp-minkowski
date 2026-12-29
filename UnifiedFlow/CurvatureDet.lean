module

public import UnifiedFlow.CurvatureTransport

/-! # Both differentials of the Gauss curvature in Lemma 5 -/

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

open GRW Pinching Estimates Estimates.Least RadiiFlow.Gauss GuanMa GuanMa.Parallel

variable {r : Fin n → ℝ} {M N : Newton.Mat n}

def mixed (r : Fin n → ℝ) (M N : Newton.Mat n) :=
  ∑ a, (∑ b, M a b * N a b / r b) / r a

theorem mixed_add (r : Fin n → ℝ) (M N : Newton.Mat n) :
    mixed r (M+N) (M+N) = mixed r M M + mixed r N N + 2 * mixed r M N := by
  simp only [mixed,Pi.add_apply,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← mul_div_assoc,← add_div,← add_div,Finset.mul_sum,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  exact congrArg (· / r a) (Finset.sum_congr rfl fun b _ => by ring)

theorem det_hess (hr : ∀ i, 0 < r i) (hs : ∀ i j, M i j = M j i)
    (ht : ∀ i j, N i j = N j i) :
    dd (matrixPk n) (diag r) M N = pk n r *
      (densityFirst n r M * densityFirst n r N - mixed r M N) := by
  have he (A : Newton.Mat n) (ha : ∀ i j, A i j = A j i) :
      dd (matrixPk n) (diag r) A A =
        pk n r * (densityFirst n r A ^ 2 - mixed r A A) := by
    have hh := top_second hr ha
    rw [densitySecond,density_hessian] at hh
    simp only [dd,mixed,← _root_.sq,← hh,mul_div_cancel₀ _ (pk_pos le_rfl hr).ne']
  have hc : dd (matrixPk n) (diag r) N M = dd (matrixPk n) (diag r) M N :=
    ((matrixPk_smooth n).contDiffAt.isSymmSndFDerivAt (by simp)) N M
  have hp := he (M+N) (fun i j => by simp [hs i j,ht i j])
  have hd : densityFirst n r (M+N) = densityFirst n r M + densityFirst n r N := by
    rw [densityFirst,densityFirst,densityFirst,show Newton.diagonal (M+N) =
      Newton.diagonal M + Newton.diagonal N by rfl,map_add,add_div]
  rw [hd,mixed_add] at hp
  have h₁ := he M hs
  have h₂ := he N ht
  have hbil : dd (matrixPk n) (diag r) (M+N) (M+N) =
      (dd (matrixPk n) (diag r) M M + dd (matrixPk n) (diag r) N M) +
      (dd (matrixPk n) (diag r) M N + dd (matrixPk n) (diag r) N N) := by
    simp only [dd,map_add]
    rfl
  rw [hbil] at hp
  linear_combination (hp - h₁ - h₂ - hc) / 2

variable (B u) (i j a : Fin n)

/-- Determinant, its cofactor, its covariant derivative and its second
differential evaluated on the covariant derivatives of the shape operator. -/
def K := pk n (κ B u)
def cof := d (matrixPk n) (diag (κ B u)) (diag (fun b => if b = a then 1 else 0))
def dK := d (matrixPk n) (diag (κ B u)) (H₁ B u i)
def d2K := dd (matrixPk n) (diag (κ B u)) (H₁ B u i) (H₁ B u j)

theorem K_pos (hs : B.Strict) : 0 < K B u :=
  pk_pos le_rfl (fun a => k_pos B u a hs)

theorem sigma_K (h : Hom B.s) : σ B u n u.val = (K B u)⁻¹ := by
  rw [σ_initial B u n h,K,sigma,pk_top,pk_top]
  simp [κ]

theorem cof_eq (hs : B.Strict) : cof B u a = K B u / κ B u a := by
  have hp := K_pos B u hs
  let v : Fin n → ℝ := fun b => if b = a then 1 else 0
  have he : cof B u a / K B u = ∑ i, v i / κ B u i := by
    rw [cof,d,density_differential,show Newton.diagonal (diag v) = v by ext; simp [Newton.diagonal,diag]]
    exact top_first (fun i => k_pos B u i hs) v
  rw [div_eq_iff hp.ne'] at he
  simpa [v,ite_div,mul_comm,div_eq_mul_inv] using he

theorem dK_eq (h : Hom B.s) (hs : B.Strict) :
    dK B u i = K B u * (-κ B u i * grad B u i) := by
  have he : dK B u i / K B u = GRW.S (κ B u) (row (H₁ B u) i) := by
    rw [dK,d,density_differential]
    exact top_first (fun a => k_pos B u a hs) (Newton.diagonal (H₁ B u i))
  rw [← S_eq B u i h hs,← he,mul_div_cancel₀ _ (K_pos B u hs).ne']

theorem mixed_H (h : Hom B.s) (hs : B.Strict) :
    mixed (κ B u) (H₁ B u i) (H₁ B u j) =
      κ B u i * κ B u j * mixed (B.radii u) (GRW.M B u i) (GRW.M B u j) := by
  rw [mixed,mixed,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_div,Finset.sum_div,Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [H₁,H₁,V₁_eq B u i a b h hs,V₁_eq B u j a b h hs]
  have ha := hs u a
  have hb := hs u b
  unfold κ
  field_simp

theorem d2K_eq (h : Hom B.s) (hs : B.Strict) :
    d2K B u i j = K B u * (κ B u i * κ B u j *
      (grad B u i * grad B u j - mixed (B.radii u) (GRW.M B u i) (GRW.M B u j))) := by
  have he (a) : densityFirst n (κ B u) (H₁ B u a) = -κ B u a * grad B u a :=
    (top_first (fun b => k_pos B u b hs) (Newton.diagonal (H₁ B u a))).trans (S_eq B u a h hs)
  rw [d2K,det_hess (fun b => k_pos B u b hs) ((H_codazzi B u h hs).symm i)
    ((H_codazzi B u h hs).symm j),mixed_H B u i j h hs,he,he,K]
  ring

theorem quadratic_eq (h : Hom B.s) (hs : B.Strict) :
    EvolutionTensor.quadratic B u n i j =
      σ B u n u.val * (grad B u i * grad B u j -
        mixed (B.radii u) (GRW.M B u i) (GRW.M B u j)) := by
  rw [EvolutionTensor.quadratic,σ_initial B u n h,sigma]
  simp only [Nat.choose_self,Nat.cast_one,div_one]
  exact det_hess (hs u)
    (fun a b => EvolutionTensor.symmetric B u i a b h)
    (fun a b => EvolutionTensor.symmetric B u j a b h)

theorem extra_eq (h : Hom B.s) (hs : B.Strict) :
    extra B u n i j = σ B u n u.val * mixed (B.radii u) (GRW.M B u i) (GRW.M B u j) := by
  rw [extra,linear_eq B u h hs,top_first (hs u)]
  rfl

end UnifiedFlow.Material

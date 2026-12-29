module

public import UnifiedFlow.Lemma7Matrix
import TauCeti.Analysis.Calculus.DerivativeTest
import TauCeti.Analysis.InnerProductSpace.NormPow

/-! # The spatial maximum of Θ in Lemma 7

At a maximum with value θ, the homogeneous function
∂ₜh* + θ(h* − c ‖·‖) has a minimum equal to zero. Its first and
second derivatives give (3-3) and (3-4). -/

@[expose] public section
noncomputable section

open Set Metric Real ConvexBody Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open RadiiFlow

namespace UnifiedFlow.Polar

variable {n : ℕ} {D : Set ℝ} {t p : ℝ} {φ : Profile n}

namespace Body

theorem norm_entries {u : Directions n} (e : OrthonormalBasis (Fin n) ℝ (Tangent u))
    (i : Fin n) : entries e (fun x => ‖x‖) i i = 1 := by
  have hn : u.val ≠ 0 := norm_ne_zero_iff.mp (by simp)
  have hc : ContDiffAt ℝ ∞ (fun x : Ambient n => ‖x‖) u.val := contDiffAt_id.norm ℝ hn
  rw [entries_eq e hc,tangentialHessian_norm_eq_id (norm_eq_of_mem_sphere u)]
  rw [LinearMap.toMatrix_apply,LinearMap.id_apply,Module.Basis.repr_self]
  simp

private theorem combination {f g h : Ambient n → ℝ} {x : Ambient n} (a c : ℝ)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (hh : DifferentiableAt ℝ h x) :
    HasFDerivAt (f + a • (g - c • h))
      (fderiv ℝ f x + a • (fderiv ℝ g x - c • fderiv ℝ h x)) x :=
  hf.hasFDerivAt.add ((hg.hasFDerivAt.sub (hh.hasFDerivAt.const_smul c)).const_smul a)

theorem at_minimum {u : Directions n} {f g : Ambient n → ℝ} {a c : ℝ}
    (hf : ContDiffAt ℝ ∞ f u.val) (hg : ContDiffAt ℝ ∞ g u.val)
    (hm : IsLocalMin (f + a • (g - c • fun x => ‖x‖)) u.val) :
    gradient f u.val = -a • (gradient g u.val - c • u.val) ∧
      ∀ e : OrthonormalBasis (Fin n) ℝ (Tangent u), ∀ i,
        -a * (entries e g i i - c) ≤ entries e f i i := by
  let h := fun x : Ambient n => ‖x‖
  let F := f + a • (g - c • h)
  have hn : u.val ≠ 0 := norm_ne_zero_iff.mp (by simp)
  have hc : ContDiffAt ℝ ∞ h u.val := contDiffAt_id.norm ℝ hn
  have hd : ∀ᶠ x in 𝓝 u.val, HasFDerivAt F
      (fderiv ℝ f x + a • (fderiv ℝ g x - c • fderiv ℝ h x)) x := by
    filter_upwards [(hf.of_le (show 1 ≤ (∞:ℕ∞ω) by simp)).eventually (by simp),
      (hg.of_le (show 1 ≤ (∞:ℕ∞ω) by simp)).eventually (by simp),
      (hc.of_le (show 1 ≤ (∞:ℕ∞ω) by simp)).eventually (by simp)] with x h₁ h₂ h₃
    exact combination a c (h₁.differentiableAt one_ne_zero) (h₂.differentiableAt one_ne_zero)
      (h₃.differentiableAt one_ne_zero)
  constructor
  · have hh : gradient h u.val = u.val := by
      simpa only [Real.rpow_one,norm_eq_of_mem_sphere,Real.one_rpow,mul_one,one_smul] using
        TauCeti.gradient_norm_rpow_of_ne 1 hn
    have d := hm.hasFDerivAt_eq_zero hd.self_of_nhds
    let L := (toDual ℝ (Ambient n)).symm.toContinuousLinearEquiv
    have hL := congrArg L d
    rw [map_add,map_smul,map_sub,map_smul,map_zero] at hL
    change gradient f u.val + a • (gradient g u.val - c • gradient h u.val) = 0 at hL
    rw [hh] at hL
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_left hL
  · have he : fderiv ℝ F =ᶠ[𝓝 u.val]
        (fderiv ℝ f + a • (fderiv ℝ g - c • fderiv ℝ h)) :=
      hd.mono fun _ hy => hy.fderiv
    have D {q : Ambient n → ℝ} (hq : ContDiffAt ℝ ∞ q u.val) :=
      ((hq.fderiv_right (m:=∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
    have d := (D hf).add (((D hg).sub ((D hc).const_smul c)).const_smul a)
    intro e i
    have hmin := TauCeti.fderiv_fderiv_self_nonneg_of_isLocalMin
      (hd.mono fun _ hy => hy.differentiableAt) hm (e i).val
    rw [he.fderiv_eq,d.fderiv] at hmin
    change 0 ≤ entries e f i i + a * (entries e g i i - c * entries e h i i) at hmin
    rw [show entries e h i i = 1 from norm_entries e i] at hmin
    linarith

end Body

namespace Family
open Spherical.Space Body
variable (P : Family n D) {c : ℝ}

def Θ (p : ℝ) (φ : Profile n) (c t : ℝ) (u : Directions n) :=
  (P.B t).dual.psi p φ u / P.density t u / (P.star t u - c)

theorem velocity (hf : ExpandsOn n p φ D P.h P.S) (ht : t ∈ interior D)
    (u : Directions n) (hc : c < P.star t u) :
    P.w t u.val = -P.Θ p φ c t u * (P.star t u - c) := by
  have h := (P.lemma_11 hf (interior_subset ht) (uniqueDiffWithinAt_of_mem_nhds
    (mem_interior_iff_mem_nhds.mp ht)) u).hasDerivAt (mem_interior_iff_mem_nhds.mp ht)
  have hd := has_dt (g := P.b) ((P.smooth_b ht u).differentiableAt (by simp))
  rw [w,hd.unique h,Θ,neg_mul,div_mul_cancel₀ _ (sub_pos.mpr hc).ne',neg_div]

/-- At fixed time, the time derivative of the support function is positively homogeneous. -/
theorem w_homogeneous (ht : t ∈ interior D) (u : Directions n) {a : ℝ} (ha : 0 < a) :
    P.w t (a • u.val) = a * P.w t u.val := by
  have hd := has_dt (g := P.b) ((P.smooth_b ht u).differentiableAt (by simp))
  have hs : ContDiffAt ℝ ∞ P.b.uncurry (t,a • u.val) := by
    let T := fun q : ℝ × Ambient n => (q.1,a⁻¹ • q.2)
    have hT : ContDiffAt ℝ ∞ T (t,a • u.val) := by unfold T; fun_prop
    have he : (t,u.val) = T (t,a • u.val) := Prod.ext rfl (inv_smul_smul₀ ha.ne' _).symm
    have hi := P.smooth_b ht u
    rw [he] at hi
    have H : P.b.uncurry = fun q => a * P.b.uncurry (T q) := by
      funext q
      change _ = a * (P.B q.1).dual.K.innerSupportFun (a⁻¹ • q.2)
      rw [innerSupportFun_smul_of_nonneg _ _ (inv_pos.mpr ha).le,← mul_assoc,mul_inv_cancel₀ ha.ne',
        one_mul]
      rfl
    rw [H]
    exact contDiffAt_const.mul (hi.comp _ hT)
  have hd' := has_dt (g := P.b) (hs.differentiableAt (by simp))
  have he : (fun r => P.b r (a • u.val)) = fun r => a * P.b r u.val := funext fun r =>
    innerSupportFun_smul_of_nonneg _ _ ha.le
  rw [he] at hd'
  exact hd'.unique (hd.const_mul a)

theorem contact (hf : ExpandsOn n p φ D P.h P.S) (ht : t ∈ interior D)
    (hc : ∀ v, c < P.star t v) {u : Directions n}
    (hm : ∀ v, P.Θ p φ c t v ≤ P.Θ p φ c t u) :
    let a := P.Θ p φ c t u
    gradient (P.w t) u.val = -a • ((P.B t).dual.X u - c • u.val) ∧
      ∀ e : OrthonormalBasis (Fin n) ℝ (Tangent u), ∀ i,
        -a * (entries e (P.b t) i i - c) ≤ entries e (P.w t) i i := by
  intro a
  apply Body.at_minimum (P.smooth_w ht u) ((P.B t).dual.support_smooth u)
  have hn : u.val ≠ 0 := norm_ne_zero_iff.mp (by simp)
  filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds hn] with x hx
  change P.w t u.val + a * (P.star t u - c * ‖u.val‖) ≤
    P.w t x + a * (P.b t x - c * ‖x‖)
  have hp := norm_pos_iff.mpr (show x ≠ 0 from hx)
  let v : Directions n := ⟨‖x‖⁻¹ • x,by simp [norm_smul,hp.ne']⟩
  have hv : ‖x‖ • v.val = x := smul_inv_smul₀ hp.ne' _
  have hb : P.b t x = ‖x‖ * P.star t v :=
    (congrArg (P.b t) hv.symm).trans (innerSupportFun_smul_of_nonneg _ _ hp.le)
  have hw : P.w t x = ‖x‖ * P.w t v :=
    (congrArg (P.w t) hv.symm).trans (P.w_homogeneous ht v hp)
  rw [hw,hb,P.velocity hf ht v (hc v),P.velocity hf ht u (hc u),norm_eq_of_mem_sphere]
  unfold a
  linarith only [mul_le_mul_of_nonneg_left (hm v) (mul_pos hp (sub_pos.mpr (hc v))).le]

end Family
end UnifiedFlow.Polar

module

public import UnifiedFlow.PolarRadial

/-! # Evolution of the radial function and the polar support -/

@[expose] public section
noncomputable section

open Set Metric Real ConvexBody Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open RadiiFlow

namespace UnifiedFlow.Polar.Family

variable {n : ℕ} {D : Set ℝ} {t : ℝ} (P : Family n D)

theorem along (ht : t ∈ D) (hu : UniqueDiffWithinAt ℝ D t)
    (u : Directions n) {δ : ℝ}
    (hd : HasDerivWithinAt (fun s => P.h s (P.normal t u)) δ D t)
    {z : ℝ → Ambient n} {w : Ambient n} (hz : z t = (P.normal t u).val)
    (hw : HasDerivAt z w t) :
    HasDerivAt (fun s => P.F s (z s)) (δ + P.radius t u * ⟪u.val,w⟫) t := by
  let v := P.normal t u
  let L := fderiv ℝ P.F.uncurry (t,v.val)
  have hL : HasFDerivAt P.F.uncurry L (t,v.val) :=
    ((P.smooth t ht v).differentiableAt (by simp)).hasFDerivAt
  have htime : L (1,0) = δ := by
    have d : HasDerivWithinAt (fun s => P.F s v.val) δ D t :=
      hd.congr_of_mem (fun s hs => congrFun (P.agrees _ hs) _) ht
    have d' : HasDerivAt (fun s => P.F s v.val) (L (1,0)) t :=
      hL.comp_hasDerivAt (f := fun s : ℝ => (s,v.val)) t
        ((hasDerivAt_id' t).prodMk (hasDerivAt_const _ _))
    exact (d'.hasDerivWithinAt.derivWithin hu).symm.trans (d.derivWithin hu)
  have hspace : L (0,w) = P.radius t u * ⟪u.val,w⟫ := by
    have hc := hL.comp (f:=fun y => (t,y)) v.val
      ((hasFDerivAt_const t v.val).prodMk (hasFDerivAt_id _))
    have he : fderiv ℝ (P.F t) v.val w = L (0,w) := DFunLike.congr_fun hc.fderiv w
    rw [← he,P.agrees _ ht,← inner_gradient_left]
    change ⟪(P.B t).X ((P.B t).dual.dir u),w⟫ = _
    rw [(P.B t).radial_parametrization,real_inner_smul_left]
    rfl
  refine (hL.comp_hasDerivAt_of_eq t ((hasDerivAt_id' t).prodMk hw)
    (Prod.ext rfl hz.symm)).congr_deriv ?_
  rw [show (1,w) = ((1,0) : ℝ × Ambient n) + (0,w) by simp,map_add,htime,hspace]

/-- At fixed radial direction the variation of the unit normal drops out.
We differentiate ⟪Q,z⟫ = H² on the inverse branch where Q is fixed. -/
theorem star_derivative (ht : t ∈ D) (hu : UniqueDiffWithinAt ℝ D t)
    (u : Directions n) {δ : ℝ}
    (hd : HasDerivWithinAt (fun s => P.h s (P.normal t u)) δ D t) :
    HasDerivWithinAt (fun s => P.star s u)
       (-δ * P.star t u / P.h t (P.normal t u)) D t := by
  let v := P.normal t u
  let a := P.h t v * P.radius t u
  have hh : 0 < P.h t v := (P.B t).h_pos v
  have ha : 0 < a := mul_pos hh ((P.B t).r_pos u)
  obtain ⟨Z,hZ,hz,hq⟩ := P.local_inverse ht u
  let z (s : ℝ) := Z (s,u.val)
  let w := deriv z t
  have hw : HasDerivAt z w t := by
    have hc : ContDiffAt ℝ ∞ (fun s : ℝ => (s,u.val)) t := by fun_prop
    exact ((hZ.comp (f:=fun s => (s,u.val)) t hc).differentiableAt (by simp)).hasDerivAt
  have hq' : ∀ᶠ s in 𝓝[D] t, z s ≠ 0 ∧ P.Q s (z s) = a • u.val := by
    have hc : Tendsto (fun s : ℝ => (s,u.val)) (𝓝 t) (𝓝 (t,u.val)) :=
      continuousAt_id.prodMk continuousAt_const
    exact mem_nhdsWithin_of_mem_nhds (hc.eventually hq)
  let G (s : ℝ) := P.F s (z s)
  have hG : HasDerivAt G (δ + P.radius t u * ⟪u.val,w⟫) t := P.along ht hu u hd hz hw
  have he : G t = P.h t v := by
    unfold G z
    rw [P.agrees _ ht,hz]
    rfl
  have heq : (fun s => a * ⟪u.val,z s⟫) =ᶠ[𝓝[D] t] (fun s => G s * G s) := by
    filter_upwards [self_mem_nhdsWithin,hq'] with s hs hq₁
    have h := P.Q_pair hs hq₁.1
    rw [hq₁.2,real_inner_smul_left,sq] at h
    exact h
  have d₁ := ((hasDerivAt_const t u.val).inner ℝ hw).const_mul a
  have d₂ := (hG.fun_mul hG).hasDerivWithinAt.congr_of_eventuallyEq_of_mem heq ht
  have h := (d₁.hasDerivWithinAt.derivWithin hu).symm.trans (d₂.derivWithin hu)
  rw [inner_zero_left,add_zero,he] at h
  have h' : δ + P.radius t u * ⟪u.val,w⟫ = -δ := by
    apply mul_left_cancel₀ hh.ne'
    unfold a at h
    linarith
  have eq : (fun s => P.star s u) =ᶠ[𝓝[D] t] (fun s => G s / a) := by
    filter_upwards [self_mem_nhdsWithin,hq'] with s hs hq₁
    have e := P.Q_dual hs hq₁.1
    rw [hq₁.2,innerSupportFun_smul_of_nonneg _ _ ha.le] at e
    exact (eq_div_iff ha.ne').mpr ((mul_comm _ _).trans e)
  refine ((hG.div_const a).hasDerivWithinAt.congr_of_eventuallyEq_of_mem eq ht).congr_deriv ?_
  rw [h']
  change -δ / (P.h t v * (P.B t).r u) = -δ * (P.B t).dual.h u / P.h t v
  rw [(P.B t).h_dual,div_eq_mul_inv,div_eq_mul_inv,mul_inv]
  ring

theorem radial_derivative (ht : t ∈ D) (hu : UniqueDiffWithinAt ℝ D t)
    (u : Directions n) {δ : ℝ}
    (hd : HasDerivWithinAt (fun s => P.h s (P.normal t u)) δ D t) :
    HasDerivWithinAt (fun s => P.radius s u)
       (δ * P.radius t u / P.h t (P.normal t u)) D t := by
  have hn : P.star t u ≠ 0 := ((P.B t).dual.h_pos u).ne'
  have r (s : ℝ) : P.radius s u = (P.star s u)⁻¹ := (P.B s).r_eq u
  simp only [r]
  refine ((P.star_derivative ht hu u hd).inv hn).congr_deriv ?_
  field_simp

end UnifiedFlow.Polar.Family

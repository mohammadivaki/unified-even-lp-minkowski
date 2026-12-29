module

public import UnifiedFlow.PolarFamily

/-! # Smoothness of the polar support along a smooth flow -/

@[expose] public section
noncomputable section

open Set Metric Real ConvexBody Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open RadiiFlow

namespace UnifiedFlow.Polar.Family

variable {n : ℕ} {D : Set ℝ} {t : ℝ} (P : Family n D)

theorem Q_pair (ht : t ∈ D) {z : Ambient n} (hz : z ≠ 0) :
    ⟪P.Q t z,z⟫ = (P.F t z)^2 := by
  rw [Q,P.agrees _ ht,real_inner_smul_left,inner_gradient_self_eq
    (isC2Plus_iff.mp (P.B t).smooth.isC2Plus).1
    (fun x _ hx => (P.B t).K.innerSupportFun_smul_of_nonneg x hx) hz,sq]

theorem Q_dual (ht : t ∈ D) {z : Ambient n} (hz : z ≠ 0) :
    (P.B t).dual.K.innerSupportFun (P.Q t z) = P.F t z := by
  let A := P.B t
  have hp := norm_pos_iff.mpr hz
  let v : Directions n := ⟨‖z‖⁻¹ • z,by simp [norm_smul,hz]⟩
  have he : ‖z‖ • v.val = z := smul_inv_smul₀ hp.ne' _
  have hx : gradient A.K.innerSupportFun z = A.X v := by
    conv_lhs => rw [← he]
    exact gradient_smul_of_pos (isC2Plus_iff.mp A.smooth.isC2Plus).1
      (fun x _ hx => A.K.innerSupportFun_smul_of_nonneg x hx) (norm_ne_zero_iff.mp (by simp)) hp
  rw [Q,P.agrees _ ht,hx,innerSupportFun_smul_of_nonneg _ _
    ((A.K.innerSupportFun_pos_iff A.inside).mpr hz).le,A.gradient_value,mul_one]

/-- At the given ray u we choose the inverse branch through the unit
outer normal v. Its radial coordinate is an auxiliary positive constant. -/
theorem local_inverse (ht : t ∈ D) (u : Directions n) :
    let v := P.normal t u
    let a := P.h t v * P.radius t u
    ∃ Z : ℝ × Ambient n → Ambient n, ContDiffAt ℝ ∞ Z (t,u.val) ∧ Z (t,u.val) = v.val ∧
      ∀ᶠ q in 𝓝 (t,u.val), Z q ≠ 0 ∧ P.Q q.1 (Z q) = a • q.2 := by
  intro v a
  obtain ⟨V,hV,hv,hq⟩ := P.chart_inverse ht v
  let ι (q : ℝ × Ambient n) := (q.1,a • q.2)
  have he : P.chart (t,v.val) = ι (t,u.val) := by
    refine Prod.ext rfl ?_
    change P.Q t v.val = a • u.val
    rw [Q,P.agrees _ ht]
    change P.h t v • (P.B t).X ((P.B t).dual.dir u) = a • u.val
    rw [(P.B t).radial_parametrization,smul_smul]
    rfl
  rw [he] at hV hv hq
  have hi : ContDiffAt ℝ ∞ ι (t,u.val) :=
    by unfold ι; fun_prop
  let Z := fun q => (V (ι q)).2
  have hZ : ContDiffAt ℝ ∞ Z (t,u.val) := contDiffAt_snd.comp _ (hV.comp _ hi)
  have hz : Z (t,u.val) = v.val := congrArg Prod.snd hv
  refine ⟨Z,hZ,hz,?_⟩
  filter_upwards [hZ.continuousAt.eventually_ne (show Z (t,u.val) ≠ 0 by rw [hz]; exact norm_ne_zero_iff.mp (by simp)),hi.continuousAt.eventually hq]
    with q hn hh
  have h₁ : (V (ι q)).1 = q.1 := by simpa only [chart,ι] using (congrArg Prod.fst hh)
  have h₂ : P.Q (V (ι q)).1 (Z q) = a • q.2 := by simpa only [chart,ι,Z] using (congrArg Prod.snd hh)
  exact ⟨hn,h₁ ▸ h₂⟩

theorem dual_extension (ht : t ∈ D) (u : Directions n) :
    ∃ g : ℝ → Ambient n → ℝ, ContDiffAt ℝ ∞ g.uncurry (t,u.val) ∧
      ∀ᶠ q in 𝓝 (t,u.val), q.1 ∈ D → g q.1 q.2 = (P.B q.1).dual.K.innerSupportFun q.2 := by
  let v := P.normal t u
  let a := P.h t v * P.radius t u
  have ha : 0 < a := mul_pos ((P.B t).h_pos v) ((P.B t).r_pos u)
  obtain ⟨Z,hZ,hz,hq⟩ := P.local_inverse ht u
  let ι (q : ℝ × Ambient n) := (q.1,Z q)
  have hι : ContDiffAt ℝ ∞ ι (t,u.val) := contDiffAt_fst.prodMk hZ
  have h₀ : ι (t,u.val) = (t,v.val) := Prod.ext rfl hz
  have hs : ContDiffAt ℝ ∞ P.F.uncurry (ι (t,u.val)) := h₀.symm ▸ P.smooth t ht v
  refine ⟨fun s x => P.F s (Z (s,x)) / a,(hs.comp _ hι).div_const a,?_⟩
  filter_upwards [hq] with q hq' hd
  have he := P.Q_dual hd hq'.1
  rw [hq'.2,innerSupportFun_smul_of_nonneg _ _ ha.le] at he
  exact (div_eq_iff ha.ne').mpr (he.symm.trans (mul_comm _ _))

/-- The polar support is smooth in space and time, including at the
initial time in the sense of smoothness up to the boundary. -/
theorem dual_smooth (ht : t ∈ D) (u : Directions n) :
    ContDiffWithinAt ℝ ∞ (fun q : ℝ × Ambient n => (P.B q.1).dual.K.innerSupportFun q.2)
      (D ×ˢ univ) (t,u.val) := by
  obtain ⟨g,hg,hq⟩ := P.dual_extension ht u
  refine hg.contDiffWithinAt.congr_of_eventuallyEq ?_ (hq.self_of_nhds ht).symm
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hq] with q hq₁ hq₂
  exact (hq₂ hq₁.1).symm

end UnifiedFlow.Polar.Family

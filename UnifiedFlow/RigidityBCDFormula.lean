/-
Adapted from M. N. Ivaki's Lean formalization of Iterations of curvature images,
PDE/BCDFormula.lean.
https://github.com/mohammadivaki/curvature-image-iterations/tree/227beb432bfb0c299e064e6afa2874f45d234097/CurvatureImageIterations
-/
module

public import UnifiedFlow.RigidityBCDOperator

/-! # The auxiliary functions Z and W

In a frame diagonalizing the tangential Hessian we compute the first
and second derivatives of Z and evaluate the elliptic operator. -/

@[expose] public section
noncomputable section

open scoped RealInnerProductSpace Pointwise Topology NNReal ContDiff Gradient Matrix Classical
open Set Metric Filter InnerProductSpace

namespace UnifiedFlow.Rigidity.BCD

set_option maxSynthPendingDepth 3

/-! ### Section 1: Auxiliary Functions `bcdZ` and `bcdW` -/

section AuxDefs

variable {m : ℕ}

/-- Global `0`-homogeneous BCD auxiliary function on `E (m + 1) \ {0}`:
`bcdZ m α h z = h z * tr(D² h(z)) - ((m α - 1) / (2 α)) * ‖∇ h z‖²`. -/
def bcdZ (m : ℕ) (α : ℝ) (h : E (m + 1) → ℝ) (z : E (m + 1)) : ℝ :=
  h z * LinearMap.trace ℝ (E (m + 1)) (fderiv ℝ (∇ h) z).toLinearMap -
    ((m : ℝ) * α - 1) / (2 * α) * ‖∇ h z‖ ^ 2

/-- Global continuous BCD maximum-eigenvalue auxiliary function on `E (m + 1) \ {0}`:
`bcdW m α h z = h z * ‖D² h(z)‖ - ((m α - 1) / (2 m α)) * ‖∇ h z‖²`.
On `𝕊^m`, `‖D² h(x)‖` equals the largest principal radius of curvature `r_max(x)`. -/
def bcdW (m : ℕ) (α : ℝ) (h : E (m + 1) → ℝ) (z : E (m + 1)) : ℝ :=
  h z * ‖fderiv ℝ (∇ h) z‖ -
    ((m : ℝ) * α - 1) / (2 * (m : ℝ) * α) * ‖∇ h z‖ ^ 2

lemma contDiffOn_bcdZ {L : ConvexBody (E (m + 1))} (hL : L.IsSmoothStrictlyConvex) (α : ℝ) :
    ContDiffOn ℝ ∞ (bcdZ m α L.innerSupportFun) ({0}ᶜ : Set (E (m + 1))) := by
  have ho : IsOpen ({0}ᶜ : Set (E (m + 1))) := isClosed_singleton.isOpen_compl
  have hgrad : ContDiffOn ℝ ∞ (∇ L.innerSupportFun) ({0}ᶜ : Set (E (m + 1))) :=
    (toDual ℝ (E (m + 1))).symm.contDiff.comp_contDiffOn
      (hL.contDiffOn.fderiv_of_isOpen ho le_rfl)
  have hhess : ContDiffOn ℝ ∞ (fderiv ℝ (∇ L.innerSupportFun)) ({0}ᶜ : Set (E (m + 1))) :=
    hgrad.fderiv_of_isOpen ho le_rfl
  let b0 := EuclideanSpace.basisFun (Fin (m + 1)) ℝ
  have htr : ContDiffOn ℝ ∞
      (fun z => LinearMap.trace ℝ (E (m + 1)) (fderiv ℝ (∇ L.innerSupportFun) z).toLinearMap)
      ({0}ᶜ : Set (E (m + 1))) := by
    have hfun : (fun z => LinearMap.trace ℝ (E (m + 1)) (fderiv ℝ (∇ L.innerSupportFun) z).toLinearMap) =
        fun z => ∑ i : Fin (m + 1), (fderiv ℝ (∇ L.innerSupportFun) z (b0 i)) i := funext fun z => by
      rw [LinearMap.trace_eq_matrix_trace ℝ b0.toBasis, Matrix.trace]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.diag_apply, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
        OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
      rfl
    rw [hfun]
    refine ContDiffOn.sum fun i _ => ?_
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn
      ((ContinuousLinearMap.apply ℝ (E (m + 1)) (b0 i)).contDiff.comp_contDiffOn hhess)
  have hnorm_sq : ContDiffOn ℝ ∞ (fun z => ‖∇ L.innerSupportFun z‖ ^ 2) ({0}ᶜ : Set (E (m + 1))) := by
    have hfun : (fun z => ‖∇ L.innerSupportFun z‖ ^ 2) =
        fun z => ⟪∇ L.innerSupportFun z, ∇ L.innerSupportFun z⟫ := funext fun z =>
      (real_inner_self_eq_norm_sq _).symm
    rw [hfun]
    exact hgrad.inner ℝ hgrad
  exact (hL.contDiffOn.mul htr).sub (contDiffOn_const.mul hnorm_sq)

lemma continuousOn_bcdW {L : ConvexBody (E (m + 1))} (hL : L.IsC2Plus) (α : ℝ) :
    ContinuousOn (bcdW m α L.innerSupportFun) ({0}ᶜ : Set (E (m + 1))) := by
  have ho : IsOpen ({0}ᶜ : Set (E (m + 1))) := isClosed_singleton.isOpen_compl
  have hgrad : ContDiffOn ℝ 1 (∇ L.innerSupportFun) ({0}ᶜ : Set (E (m + 1))) :=
    (toDual ℝ (E (m + 1))).symm.contDiff.comp_contDiffOn ((ConvexBody.isC2Plus_iff.mp hL).1.fderiv_of_isOpen ho le_rfl)
  have hhess : ContinuousOn (fderiv ℝ (∇ L.innerSupportFun)) ({0}ᶜ : Set (E (m + 1))) :=
    hgrad.continuousOn_fderiv_of_isOpen ho le_rfl
  unfold bcdW
  exact ((ConvexBody.isC2Plus_iff.mp hL).1.continuousOn.mul (continuous_norm.comp_continuousOn hhess)).sub
    ((continuousOn_const (c := ((m : ℝ) * α - 1) / (2 * (m : ℝ) * α))).mul
      ((continuous_norm.pow 2).comp_continuousOn hgrad.continuousOn))

lemma bcdZ_smul_pos {L : ConvexBody (E (m + 1))} (hL : L.IsC2Plus) (α : ℝ)
    {z : E (m + 1)} (hz : z ≠ 0) {t : ℝ} (ht : 0 < t) :
    bcdZ m α L.innerSupportFun (t • z) = bcdZ m α L.innerSupportFun z := by
  have hh_hom : ∀ w (c : ℝ), 0 ≤ c → L.innerSupportFun (c • w) = c * L.innerSupportFun w :=
    fun w _ hc => L.innerSupportFun_smul_of_nonneg w hc
  rw [bcdZ, bcdZ, hh_hom z t ht.le,
    ConvexBody.gradient_smul_of_pos (ConvexBody.isC2Plus_iff.mp hL).1 hh_hom hz ht,
    ConvexBody.fderiv_gradient_smul_of_pos (ConvexBody.isC2Plus_iff.mp hL).1 hh_hom hz ht]
  have hsmul : (t⁻¹ • fderiv ℝ (∇ L.innerSupportFun) z).toLinearMap =
      t⁻¹ • (fderiv ℝ (∇ L.innerSupportFun) z).toLinearMap := rfl
  rw [hsmul, map_smul, smul_eq_mul, ← mul_assoc,
    show t * L.innerSupportFun z * t⁻¹ = L.innerSupportFun z by field_simp [ht.ne']]

end AuxDefs

/-! ### Section 2: Orthogonal Rotation Package -/

section OrthRotate

variable {m : ℕ}

/-- Rotating a convex body `L` by `Q.symm` (`L' = linearImage Q.symm L`) preserves strict interior,
smoothness, Gauss curvature, `bcdZ`, `bcdW`, and turns `gnomonicSupportFn L Q` into the north-pole
gnomonic support function `gnomonicSupportFn L' refl`. -/
lemma orthRotate_props {L : ConvexBody (E (m + 1))}
    (hL_int : HasOriginInInterior L) (hL_sm : L.IsSmoothStrictlyConvex)
    (Q : E (m + 1) ≃ₗᵢ[ℝ] E (m + 1)) :
    let L' : ConvexBody (E (m + 1)) := linearImage (Q.symm : E (m + 1) →ₗ[ℝ] E (m + 1)) L
    (∀ z : E (m + 1), L'.innerSupportFun z = L.innerSupportFun (Q z)) ∧
    HasOriginInInterior L' ∧
    L'.IsSmoothStrictlyConvex ∧
    (∀ u : Sphere (m + 1),
      L'.gaussCurvature u = L.gaussCurvature (sphereHomeomorphOfLinearIsometryEquiv Q u)) ∧
    (∀ (α : ℝ) (z : E (m + 1)), z ≠ 0 →
      bcdZ m α L'.innerSupportFun z = bcdZ m α L.innerSupportFun (Q z)) ∧
    (∀ (α : ℝ) (z : E (m + 1)), z ≠ 0 →
      bcdW m α L'.innerSupportFun z = bcdW m α L.innerSupportFun (Q z)) ∧
    gnomonicSupportFn L' (LinearIsometryEquiv.refl ℝ (E (m + 1))) = gnomonicSupportFn L Q := by
  intro L'
  have hsupp : ∀ z : E (m + 1), L'.innerSupportFun z = L.innerSupportFun (Q z) := fun z => by
    rw [← supportFn_eq_innerSupportFun, ← supportFn_eq_innerSupportFun, supportFn, supportFn]
    have hset : (fun x => ⟪x, z⟫) '' (L' : Set (E (m + 1))) =
        (fun y => ⟪y, Q z⟫) '' (L : Set (E (m + 1))) := by
      ext t; constructor
      · rintro ⟨x, ⟨y, hy, rfl⟩, rfl⟩
        refine ⟨y, hy, ?_⟩
        change ⟪y, Q z⟫ = ⟪Q.symm y, z⟫
        conv_rhs => rw [← Q.inner_map_map, Q.apply_symm_apply]
      · rintro ⟨y, hy, rfl⟩
        refine ⟨Q.symm y, ⟨y, hy, rfl⟩, ?_⟩
        change ⟪Q.symm y, z⟫ = ⟪y, Q z⟫
        conv_lhs => rw [← Q.inner_map_map, Q.apply_symm_apply]
    rw [hset]
  have hL'_int : HasOriginInInterior L' :=
    hasOriginInInterior_linearImage (A := Q.symm.toLinearEquiv) hL_int
  have hL'_cd_inf : ContDiffOn ℝ ∞ L'.innerSupportFun ({0}ᶜ : Set (E (m + 1))) := by
    rw [show L'.innerSupportFun = fun z => L.innerSupportFun (Q z) from funext hsupp]
    exact hL_sm.contDiffOn.comp Q.toContinuousLinearMap.contDiff.contDiffOn fun z hz h0 =>
      hz (by simpa using congrArg Q.symm h0)
  have hL'_cd2 : ContDiffOn ℝ 2 L'.innerSupportFun ({0}ᶜ : Set (E (m + 1))) :=
    hL'_cd_inf.of_le (by simp)
  have hgrad_Q : ∀ z ≠ 0, ∇ L'.innerSupportFun z = Q.symm (∇ L.innerSupportFun (Q z)) := fun z hz => by
    have hQz : Q z ≠ 0 := fun h0 => hz (by simpa using congrArg Q.symm h0)
    have hdiff : DifferentiableAt ℝ L.innerSupportFun (Q z) :=
      ((ConvexBody.isC2Plus_iff.mp hL_sm.isC2Plus).1.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hQz)).differentiableAt (by norm_num)
    have hfd := hdiff.hasGradientAt.hasFDerivAt.comp z Q.toContinuousLinearMap.hasFDerivAt
    have hgr : HasGradientAt L'.innerSupportFun (Q.symm (∇ L.innerSupportFun (Q z))) z := by
      rw [hasGradientAt_iff_hasFDerivAt, show L'.innerSupportFun = fun w => L.innerSupportFun (Q w) from funext hsupp]
      refine hfd.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
      change ⟪∇ L.innerSupportFun (Q z), Q v⟫ = ⟪Q.symm (∇ L.innerSupportFun (Q z)), v⟫
      conv_rhs => rw [← Q.inner_map_map, Q.apply_symm_apply]
    exact hgr.gradient
  have hhess_Q : ∀ z ≠ 0, fderiv ℝ (∇ L'.innerSupportFun) z =
      Q.symm.toContinuousLinearMap.comp
        ((fderiv ℝ (∇ L.innerSupportFun) (Q z)).comp Q.toContinuousLinearMap) := fun z hz => by
    have hQz : Q z ≠ 0 := fun h0 => hz (by simpa using congrArg Q.symm h0)
    have hgr_diff : DifferentiableAt ℝ (∇ L.innerSupportFun) (Q z) := by
      have h1 : ContDiffOn ℝ 1 (∇ L.innerSupportFun) ({0}ᶜ : Set (E (m + 1))) :=
        (toDual ℝ (E (m + 1))).symm.contDiff.comp_contDiffOn
          ((ConvexBody.isC2Plus_iff.mp hL_sm.isC2Plus).1.fderiv_of_isOpen isClosed_singleton.isOpen_compl le_rfl)
      exact (h1.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hQz)).differentiableAt one_ne_zero
    have hev : ∇ L'.innerSupportFun =ᶠ[𝓝 z] fun w => Q.symm (∇ L.innerSupportFun (Q w)) :=
      Filter.eventually_of_mem (isClosed_singleton.isOpen_compl.mem_nhds hz) fun w hw => hgrad_Q w hw
    rw [hev.fderiv_eq]
    exact (Q.symm.toContinuousLinearMap.hasFDerivAt.comp z
      (hgr_diff.hasFDerivAt.comp z Q.toContinuousLinearMap.hasFDerivAt)).fderiv
  have hL'_c2p : L'.IsC2Plus := by
    refine ConvexBody.isC2Plus_iff.mpr ⟨hL'_cd2, fun u v hv => ?_⟩
    have hu_ne : u.1 ≠ 0 := norm_pos_iff.mp (by rw [mem_sphere_zero_iff_norm.mp u.2]; exact one_pos)
    rw [hhess_Q u.1 hu_ne]
    simp only [ContinuousLinearMap.comp_apply]
    change 0 < ⟪Q.symm (fderiv ℝ (∇ L.innerSupportFun) (Q u.1) (Q v.1)), v.1⟫
    rw [← Q.inner_map_map, Q.apply_symm_apply]
    let Qu : Sphere (m + 1) := sphereHomeomorphOfLinearIsometryEquiv Q u
    have hQv_orth : Q v.1 ∈ (ℝ ∙ Qu.1)ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
      change ⟪Q u.1, Q v.1⟫ = 0
      rw [Q.inner_map_map]
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.2
    exact (ConvexBody.isC2Plus_iff.mp hL_sm.isC2Plus).2 Qu ⟨Q v.1, hQv_orth⟩ fun h0 => hv <|
      Subtype.ext (by simpa using congrArg Q.symm (congrArg Subtype.val h0))
  have hK_eq : ∀ u : Sphere (m + 1),
      L'.gaussCurvature u = L.gaussCurvature (sphereHomeomorphOfLinearIsometryEquiv Q u) := fun u => by
    have hu_ne : u.1 ≠ 0 := norm_pos_iff.mp (by rw [mem_sphere_zero_iff_norm.mp u.2]; exact one_pos)
    let Qu : Sphere (m + 1) := sphereHomeomorphOfLinearIsometryEquiv Q u
    have hQ_orth : ∀ v : (ℝ ∙ u.1)ᗮ, Q v.1 ∈ (ℝ ∙ Qu.1)ᗮ := fun v => by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
      change ⟪Q u.1, Q v.1⟫ = 0
      rw [Q.inner_map_map]
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.2
    have hQi_orth : ∀ w : (ℝ ∙ Qu.1)ᗮ, Q.symm w.1 ∈ (ℝ ∙ u.1)ᗮ := fun w => by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, ← Q.inner_map_map, Q.apply_symm_apply]
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.2
    let eQ : (ℝ ∙ u.1)ᗮ ≃ₗ[ℝ] (ℝ ∙ Qu.1)ᗮ :=
      { toFun := fun v => ⟨Q v.1, hQ_orth v⟩
        invFun := fun w => ⟨Q.symm w.1, hQi_orth w⟩
        map_add' := fun a b => by ext; simp
        map_smul' := fun r a => by ext; simp
        left_inv := fun v => Subtype.ext (Q.symm_apply_apply v.1)
        right_inv := fun w => Subtype.ext (Q.apply_symm_apply w.1) }
    have hconj : ConvexBody.tangentialHessian L'.innerSupportFun u.1 =
        eQ.symm.toLinearMap.comp
          ((ConvexBody.tangentialHessian L.innerSupportFun Qu.1).comp eQ.toLinearMap) := by
      refine LinearMap.ext fun v => ?_
      apply ext_inner_right ℝ; intro w
      rw [ConvexBody.inner_tangentialHessian_eq L'.innerSupportFun u.1 v w]
      have heQ_in : ∀ a b : (ℝ ∙ Qu.1)ᗮ, ⟪eQ.symm a, eQ.symm b⟫ = ⟪a, b⟫ := fun a b =>
        Q.symm.inner_map_map a.1 b.1
      have h1 : ⟪(eQ.symm.toLinearMap.comp ((ConvexBody.tangentialHessian L.innerSupportFun Qu.1).comp
          eQ.toLinearMap)) v, w⟫ = ⟪ConvexBody.tangentialHessian L.innerSupportFun Qu.1 (eQ v), eQ w⟫ := by
        change ⟪eQ.symm (ConvexBody.tangentialHessian L.innerSupportFun Qu.1 (eQ v)), w⟫ = _
        conv_lhs => rw [← eQ.symm_apply_apply w]
        exact heQ_in _ _
      rw [h1, ConvexBody.inner_tangentialHessian_eq L.innerSupportFun Qu.1 (eQ v) (eQ w), hhess_Q u.1 hu_ne]
      simp only [ContinuousLinearMap.comp_apply]
      change ⟪Q.symm (fderiv ℝ (∇ L.innerSupportFun) (Q u.1) (Q v.1)), w.1⟫ =
        ⟪fderiv ℝ (∇ L.innerSupportFun) (Q u.1) (Q v.1), Q w.1⟫
      rw [← Q.inner_map_map, Q.apply_symm_apply]
    have hdet_conj := LinearMap.det_conj (ConvexBody.tangentialHessian L.innerSupportFun Qu.1) eQ.symm
    rw [LinearEquiv.symm_symm] at hdet_conj
    rw [ConvexBody.gaussCurvature_def, ConvexBody.gaussCurvature_def, hconj, hdet_conj]
  have hZ_eq : ∀ (α : ℝ) (z : E (m + 1)), z ≠ 0 →
      bcdZ m α L'.innerSupportFun z = bcdZ m α L.innerSupportFun (Q z) := fun α z hz => by
    rw [bcdZ, bcdZ, hsupp z, hgrad_Q z hz, Q.symm.norm_map, hhess_Q z hz]
    have htr : LinearMap.trace ℝ (E (m + 1))
        (Q.symm.toContinuousLinearMap.comp
          ((fderiv ℝ (∇ L.innerSupportFun) (Q z)).comp Q.toContinuousLinearMap)).toLinearMap =
        LinearMap.trace ℝ (E (m + 1)) (fderiv ℝ (∇ L.innerSupportFun) (Q z)).toLinearMap := by
      have h := LinearMap.trace_conj' (fderiv ℝ (∇ L.innerSupportFun) (Q z)).toLinearMap Q.symm.toLinearEquiv
      simpa [LinearEquiv.conj_apply, LinearMap.comp_assoc] using h
    rw [htr]
  have hW_eq : ∀ (α : ℝ) (z : E (m + 1)), z ≠ 0 →
      bcdW m α L'.innerSupportFun z = bcdW m α L.innerSupportFun (Q z) := fun α z hz => by
    rw [bcdW, bcdW, hsupp z, hgrad_Q z hz, Q.symm.norm_map, hhess_Q z hz]
    have hnorm : ‖Q.symm.toContinuousLinearMap.comp
        ((fderiv ℝ (∇ L.innerSupportFun) (Q z)).comp Q.toContinuousLinearMap)‖ =
        ‖fderiv ℝ (∇ L.innerSupportFun) (Q z)‖ := by
      refine le_antisymm ?_ ?_
      · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
        simp only [ContinuousLinearMap.comp_apply]
        change ‖Q.symm (fderiv ℝ (∇ L.innerSupportFun) (Q z) (Q v))‖ ≤ _
        rw [Q.symm.norm_map]
        simpa [Q.norm_map] using (fderiv ℝ (∇ L.innerSupportFun) (Q z)).le_opNorm (Q v)
      · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
        have h1 := (Q.symm.toContinuousLinearMap.comp
          ((fderiv ℝ (∇ L.innerSupportFun) (Q z)).comp Q.toContinuousLinearMap)).le_opNorm (Q.symm v)
        simp only [ContinuousLinearMap.comp_apply] at h1
        change ‖Q.symm (fderiv ℝ (∇ L.innerSupportFun) (Q z) (Q (Q.symm v)))‖ ≤ _ at h1
        rwa [Q.apply_symm_apply, Q.symm.norm_map, Q.symm.norm_map] at h1
    rw [hnorm]
  have hgnom : gnomonicSupportFn L' (LinearIsometryEquiv.refl ℝ (E (m + 1))) = gnomonicSupportFn L Q :=
    funext fun y => (gnomonicSupportFn_eq_linearImage L Q y).symm
  exact ⟨hsupp, hL'_int, (ConvexBody.isSmoothStrictlyConvex_def _).mpr ⟨hL'_cd_inf, hL'_c2p⟩, hK_eq, hZ_eq, hW_eq, hgnom⟩

end OrthRotate

/-! ### Section 3: 1D Directional-Derivative Toolkit -/

section LineDerivs

variable {m : ℕ}

lemma hasDerivAt_line {F : E m → ℝ} (hF : ContDiff ℝ 2 F) (v : E m) (s : ℝ) :
    HasDerivAt (fun t : ℝ => F (t • v)) (fderiv ℝ F (s • v) v) s := by
  have hv : HasDerivAt (fun t : ℝ => t • v) v s :=
    ((hasDerivAt_id' s).smul_const v).congr_deriv (one_smul _ _)
  exact (hF.differentiable (by norm_num) (s • v)).hasFDerivAt.comp_hasDerivAt s hv

lemma hasDerivAt_deriv_line {F : E m → ℝ} (hF : ContDiff ℝ 2 F) (v : E m) (s : ℝ) :
    HasDerivAt (fun t : ℝ => fderiv ℝ F (t • v) v)
      (fderiv ℝ (fderiv ℝ F) (s • v) v v) s := by
  have hv : HasDerivAt (fun t : ℝ => t • v) v s :=
    ((hasDerivAt_id' s).smul_const v).congr_deriv (one_smul _ _)
  have hd : DifferentiableAt ℝ (fderiv ℝ F) (s • v) :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero (s • v)
  exact ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp (s • v) hd.hasFDerivAt).comp_hasDerivAt s hv

/-- If `g : ℝ → ℝ` has derivative `g'` everywhere, `g'` has derivative `g''` at `0`, and `g s ≤ g 0`
for all `s`, then `g' 0 = 0` and `g'' 0 ≤ 0`. -/
lemma deriv1_eq_zero_and_deriv2_nonpos_of_isMax {g g' : ℝ → ℝ} {g'' : ℝ}
    (hg : ∀ s, HasDerivAt g (g' s) s) (hg' : HasDerivAt g' g'' 0)
    (hmax : ∀ s, g s ≤ g 0) :
    g' 0 = 0 ∧ g'' ≤ 0 := by
  have hloc : IsLocalMax g 0 := Filter.Eventually.of_forall hmax
  have hg'0 : g' 0 = 0 := hloc.hasDerivAt_eq_zero (hg 0)
  refine ⟨hg'0, ?_⟩
  by_contra hpos; push Not at hpos
  have hslope : Tendsto (fun s => (g' s - g' 0) / (s - 0)) (𝓝[≠] 0) (𝓝 g'') := by
    have h1 := hasDerivAt_iff_tendsto_slope.mp hg'
    have hfun : slope g' 0 = fun s => (g' s - g' 0) / (s - 0) :=
      funext fun s => slope_def_field g' 0 s
    rwa [hfun] at h1
  have hev : ∀ᶠ s in 𝓝[≠] (0 : ℝ), 0 < (g' s - g' 0) / (s - 0) :=
    hslope.eventually (Ioi_mem_nhds hpos)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hmem⟩ := hev
  have hg'_pos : ∀ s ∈ Ioo 0 δ, 0 < g' s := fun s hs => by
    have hdist : dist s 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]; exact hs.2
    have h1 := hmem hdist hs.1.ne'
    rw [hg'0, sub_zero, sub_zero] at h1
    exact (div_pos_iff_of_pos_right hs.1).mp h1
  have hmono : StrictMonoOn g (Icc 0 (δ / 2)) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 (δ / 2))
      (fun s _ => (hg s).continuousAt.continuousWithinAt) fun s hs => by
        rw [interior_Icc] at hs
        rw [(hg s).deriv]
        exact hg'_pos s ⟨hs.1, lt_trans hs.2 (half_lt_self hδ)⟩
  have hlt : g 0 < g (δ / 2) :=
    hmono (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith)) (half_pos hδ)
  linarith [hmax (δ / 2)]

end LineDerivs

/-! ### Section 4: Exact Polynomial Formula for `bcdZ` in a Gnomonic Chart & Derivatives at `0` -/

section ZFormula

variable {m : ℕ}

/-- Exact polynomial expression for `bcdZ m α L.innerSupportFun (gnomonicLift y)` in terms of the
north-pole gnomonic support function `u(y) = h(y, 1)` and its 1st and 2nd partial derivatives. -/
lemma bcdZ_gnomonicLift_eq {L : ConvexBody (E (m + 1))} (hL : L.IsC2Plus) (α : ℝ) (y : E m) :
    let u := gnomonicSupportFn L (LinearIsometryEquiv.refl ℝ (E (m + 1)))
    let e : Fin m → E m := fun i => EuclideanSpace.single i 1
    bcdZ m α L.innerSupportFun (gnomonicLift y) =
      u y * (∑ k : Fin m, fderiv ℝ (fderiv ℝ u) y (e k) (e k) +
          ∑ k : Fin m, ∑ l : Fin m, y k * y l * fderiv ℝ (fderiv ℝ u) y (e k) (e l)) -
        ((m : ℝ) * α - 1) / (2 * α) *
          (∑ k : Fin m, (fderiv ℝ u y (e k)) ^ 2 +
            (u y - ∑ k : Fin m, y k * fderiv ℝ u y (e k)) ^ 2) := by
  intro u e
  set z := gnomonicLift y
  have hz_ne : z ≠ 0 := gnomonicLift_ne_zero y
  have hu_eq : u = fun w => L.innerSupportFun (gnomonicLift w) := funext fun w => by
    dsimp only [u, gnomonicSupportFn]; exact supportFn_eq_innerSupportFun L _
  have hu_y : L.innerSupportFun z = u y := (congrFun hu_eq y).symm
  have hh_hom : ∀ w (t : ℝ), 0 ≤ t → L.innerSupportFun (t • w) = t * L.innerSupportFun w :=
    fun w _ ht => L.innerSupportFun_smul_of_nonneg w ht
  have hgrad_u : ∀ w : E m, ∇ u w = gnomonicProj m (∇ L.innerSupportFun (gnomonicLift w)) := fun w => by
    have hd : DifferentiableAt ℝ L.innerSupportFun (gnomonicLift w) :=
      ((ConvexBody.isC2Plus_iff.mp hL).1.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds (gnomonicLift_ne_zero w))).differentiableAt (by norm_num)
    have hfd : HasFDerivAt u ((fderiv ℝ L.innerSupportFun (gnomonicLift w)).comp
        (gnomonicEmbed m).toContinuousLinearMap) w := by
      rw [hu_eq]; exact hd.hasFDerivAt.comp w (hasFDerivAt_gnomonicLift w)
    have hgr : HasGradientAt u (gnomonicProj m (∇ L.innerSupportFun (gnomonicLift w))) w := by
      rw [hasGradientAt_iff_hasFDerivAt]
      convert hfd using 1; ext v
      simp only [toDual_apply_apply, ContinuousLinearMap.comp_apply,
        LinearIsometry.coe_toContinuousLinearMap, ← inner_gnomonicEmbed_right]
      rw [hd.hasGradientAt.hasFDerivAt.fderiv]; rfl
    exact hgr.gradient
  have hhess_u : fderiv ℝ (∇ u) y =
      (gnomonicProj m).toContinuousLinearMap.comp
        ((fderiv ℝ (∇ L.innerSupportFun) z).comp (gnomonicEmbed m).toContinuousLinearMap) := by
    have hgr_diff : DifferentiableAt ℝ (∇ L.innerSupportFun) z := by
      have h1 : ContDiffOn ℝ 1 (∇ L.innerSupportFun) ({0}ᶜ : Set (E (m + 1))) :=
        (toDual ℝ (E (m + 1))).symm.contDiff.comp_contDiffOn
          ((ConvexBody.isC2Plus_iff.mp hL).1.fderiv_of_isOpen isClosed_singleton.isOpen_compl le_rfl)
      exact (h1.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hz_ne)).differentiableAt one_ne_zero
    rw [show ∇ u = fun w => gnomonicProj m (∇ L.innerSupportFun (gnomonicLift w)) from funext hgrad_u]
    exact ((gnomonicProj m).toContinuousLinearMap.hasFDerivAt.comp y
      (hgr_diff.hasFDerivAt.comp y (hasFDerivAt_gnomonicLift y))).fderiv
  have hu_cd2 : ContDiff ℝ 2 u := by
    rw [hu_eq, ← contDiffOn_univ]
    exact (ConvexBody.isC2Plus_iff.mp hL).1.comp ((contDiff_gnomonicLift m).of_le (by simp)).contDiffOn fun w _ => gnomonicLift_ne_zero w
  -- 1. Gradient norm squared `‖∇ h z‖²`.
  have hgrad_coord : ∀ k : Fin m, (∇ L.innerSupportFun z) k.castSucc = fderiv ℝ u y (e k) := fun k => by
    have hd := (hu_cd2.differentiable (by norm_num) y).hasGradientAt.hasFDerivAt.fderiv
    rw [hd, toDual_apply_apply, hgrad_u y]
    change _ = ⟪gnomonicProj m (∇ L.innerSupportFun z), EuclideanSpace.single k (1 : ℝ)⟫
    rw [EuclideanSpace.inner_single_right]; simp [gnomonicProj, Fin.init]
  have hgrad_last : (∇ L.innerSupportFun z) (Fin.last m) =
      u y - ∑ k : Fin m, y k * fderiv ℝ u y (e k) := by
    have heuler := ConvexBody.inner_gradient_self_eq (ConvexBody.isC2Plus_iff.mp hL).1 hh_hom hz_ne
    rw [hu_y, PiLp.inner_apply, Fin.sum_univ_castSucc] at heuler
    simp only [RCLike.inner_apply, conj_trivial] at heuler
    have h1 : ∑ k : Fin m, z k.castSucc * (∇ L.innerSupportFun z) k.castSucc =
        ∑ k : Fin m, y k * fderiv ℝ u y (e k) :=
      Finset.sum_congr rfl fun k _ => by rw [gnomonicLift_apply_castSucc, hgrad_coord k]
    have h2 : z (Fin.last m) = 1 := gnomonicLift_apply_last y
    rw [h1, h2, one_mul] at heuler
    linarith
  have hnorm_sq : ‖∇ L.innerSupportFun z‖ ^ 2 =
      ∑ k : Fin m, (fderiv ℝ u y (e k)) ^ 2 +
        (u y - ∑ k : Fin m, y k * fderiv ℝ u y (e k)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
    simp only [Real.norm_eq_abs, sq_abs]
    rw [hgrad_last]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by rw [hgrad_coord k]
  -- 2. Trace `tr(D² h(z))`.
  let b0 := EuclideanSpace.basisFun (Fin (m + 1)) ℝ
  have hbi : ∀ k : Fin m, gnomonicEmbed m (e k) = b0 k.castSucc := fun k => by
    ext j; refine Fin.lastCases ?_ (fun i => ?_) j
    · simp [b0, e, (Fin.castSucc_ne_last k).symm]
    · simp [b0, e]
  have hbilin_u : ∀ v w : E m,
      ⟪fderiv ℝ (∇ L.innerSupportFun) z (gnomonicEmbed m v), gnomonicEmbed m w⟫ =
        fderiv ℝ (fderiv ℝ u) y w v := fun v w => by
    rw [← TauCeti.inner_hessianOperator_left, ← TauCeti.fderiv_gradient, hhess_u]
    simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
      LinearIsometry.coe_toContinuousLinearMap, ← inner_gnomonicEmbed_right]
    exact (ConvexBody.inner_fderiv_gradient_symm (ConvexBody.isC2Plus_iff.mp hL).1 hz_ne _ _).trans (real_inner_comm _ _)
  have htr : LinearMap.trace ℝ (E (m + 1)) (fderiv ℝ (∇ L.innerSupportFun) z).toLinearMap =
      ∑ k : Fin m, fderiv ℝ (fderiv ℝ u) y (e k) (e k) +
        ∑ k : Fin m, ∑ l : Fin m, y k * y l * fderiv ℝ (fderiv ℝ u) y (e k) (e l) := by
    rw [LinearMap.trace_eq_matrix_trace ℝ b0.toBasis, Matrix.trace, Fin.sum_univ_castSucc]
    have hdiag_k : ∀ k : Fin m,
        LinearMap.toMatrix b0.toBasis b0.toBasis (fderiv ℝ (∇ L.innerSupportFun) z).toLinearMap
          k.castSucc k.castSucc = fderiv ℝ (fderiv ℝ u) y (e k) (e k) := fun k => by
      rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
        OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
      change (fderiv ℝ (∇ L.innerSupportFun) z (b0 k.castSucc)) k.castSucc = _
      have hcoord : (fderiv ℝ (∇ L.innerSupportFun) z (b0 k.castSucc)) k.castSucc =
          ⟪fderiv ℝ (∇ L.innerSupportFun) z (b0 k.castSucc), b0 k.castSucc⟫ := by
        rw [show b0 k.castSucc = EuclideanSpace.single k.castSucc (1 : ℝ) from
          EuclideanSpace.basisFun_apply _ _ k.castSucc, EuclideanSpace.inner_single_right]
        simp
      rw [hcoord, ← hbi k, hbilin_u]
    have hdiag_last : LinearMap.toMatrix b0.toBasis b0.toBasis
        (fderiv ℝ (∇ L.innerSupportFun) z).toLinearMap (Fin.last m) (Fin.last m) =
        ∑ k : Fin m, ∑ l : Fin m, y k * y l * fderiv ℝ (fderiv ℝ u) y (e k) (e l) := by
      rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
        OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
      have hbl : b0 (Fin.last m) = northPoleVec m := EuclideanSpace.basisFun_apply _ _ (Fin.last m)
      change (fderiv ℝ (∇ L.innerSupportFun) z (b0 (Fin.last m))) (Fin.last m) = _
      rw [hbl]
      have hcoord : (fderiv ℝ (∇ L.innerSupportFun) z (northPoleVec m)) (Fin.last m) =
          ⟪fderiv ℝ (∇ L.innerSupportFun) z (northPoleVec m), northPoleVec m⟫ := by
        change _ = ⟪_, EuclideanSpace.single (Fin.last m) (1 : ℝ)⟫
        rw [EuclideanSpace.inner_single_right]; simp
      have hnp_eq : northPoleVec m = z - gnomonicEmbed m y := by
        dsimp only [z, gnomonicLift]; abel
      have hkill := ConvexBody.fderiv_gradient_self (ConvexBody.isC2Plus_iff.mp hL).1 hh_hom hz_ne
      have hsymm := ConvexBody.inner_fderiv_gradient_symm (ConvexBody.isC2Plus_iff.mp hL).1 hz_ne
      rw [hcoord, hnp_eq, map_sub, hkill, zero_sub, inner_neg_left, inner_sub_right,
        hsymm, hkill, inner_zero_right, zero_sub, neg_neg, hbilin_u]
      have hy_exp : y = ∑ k : Fin m, y k • e k := by
        ext j; rw [ofLp_sum_apply]; simp [e]
      have hbil : ∀ a b : E m, fderiv ℝ (fderiv ℝ u) y a b =
          ∑ k : Fin m, ∑ l : Fin m, a k * b l * fderiv ℝ (fderiv ℝ u) y (e k) (e l) := fun a b => by
        have ha : a = ∑ k : Fin m, a k • e k := by ext j; rw [ofLp_sum_apply]; simp [e]
        have hb : b = ∑ l : Fin m, b l • e l := by ext j; rw [ofLp_sum_apply]; simp [e]
        conv_lhs => rw [ha]; rw [map_sum]
        rw [FunLike.coe_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_smul]
        change a k * ((fderiv ℝ (fderiv ℝ u) y (e k)) b) = _
        conv_lhs => rw [hb]
        rw [map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [map_smul, smul_eq_mul]; ring
      exact hbil y y
    rw [Matrix.diag_apply, hdiag_last]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by rw [Matrix.diag_apply]; exact hdiag_k k
  rw [bcdZ, hu_y, htr, hnorm_sq]

private lemma hasDerivAt_finset_sum' {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (f' : ι → ℝ) {x : ℝ} (h : ∀ i ∈ s, HasDerivAt (f i) (f' i) x) :
    HasDerivAt (fun t => ∑ i ∈ s, f i t) (∑ i ∈ s, f' i) x := by
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const x (0 : ℝ)
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- Exact 1st and 2nd diagonal derivatives of `Z_c(y) = bcdZ m α h (gnomonicLift y)` at `y = 0`
in a diagonalized chart `D² u(0) = diag(r)`. -/
lemma bcdZ_derivs_at_zero {L : ConvexBody (E (m + 1))} (hL : L.IsSmoothStrictlyConvex) (α : ℝ)
    {r : Fin m → ℝ}
    (hdiag : ∀ i : Fin m,
      fderiv ℝ (∇ (gnomonicSupportFn L (LinearIsometryEquiv.refl ℝ (E (m + 1))))) 0
        (EuclideanSpace.single i 1) = r i • EuclideanSpace.single i 1) :
    let u := gnomonicSupportFn L (LinearIsometryEquiv.refl ℝ (E (m + 1)))
    let Z_c : E m → ℝ := fun y => bcdZ m α L.innerSupportFun (gnomonicLift y)
    let e : Fin m → E m := fun i => EuclideanSpace.single i 1
    let u1 : Fin m → ℝ := fun i => fderiv ℝ u 0 (e i)
    let u3 : Fin m → Fin m → Fin m → ℝ := fun i j k =>
      fderiv ℝ (fun y => fderiv ℝ (fderiv ℝ u) y (e i) (e j)) 0 (e k)
    let u4 : Fin m → Fin m → Fin m → Fin m → ℝ := fun i j k l =>
      fderiv ℝ (fun y => fderiv ℝ (fun z => fderiv ℝ (fderiv ℝ u) z (e i) (e j)) y (e k)) 0 (e l)
    let T : ℝ := ∑ k : Fin m, r k
    (∀ i : Fin m, fderiv ℝ Z_c 0 (e i) =
      u 0 * ∑ k : Fin m, u3 k k i + T * u1 i - ((m : ℝ) * α - 1) / α * (r i * u1 i)) ∧
    (∀ i : Fin m, fderiv ℝ (fderiv ℝ Z_c) 0 (e i) (e i) =
      r i * T + 2 * r i * u 0 + 2 * u1 i * ∑ k : Fin m, u3 k k i + u 0 * ∑ k : Fin m, u4 k k i i -
        ((m : ℝ) * α - 1) / α * (r i ^ 2 + ∑ k : Fin m, u1 k * u3 k i i - u 0 * r i)) := by
  intro u Z_c e u1 u3 u4 T
  have hu_eq : u = fun y => L.innerSupportFun (gnomonicLift y) := funext fun y => by
    dsimp only [u, gnomonicSupportFn]; exact supportFn_eq_innerSupportFun L _
  have hu_cd : ContDiff ℝ ∞ u := by
    rw [hu_eq, ← contDiffOn_univ]
    exact hL.contDiffOn.comp (contDiff_gnomonicLift m).contDiffOn fun y _ => gnomonicLift_ne_zero y
  have hZc_cd : ContDiff ℝ ∞ Z_c := by
    rw [← contDiffOn_univ]
    exact (contDiffOn_bcdZ hL α).comp (contDiff_gnomonicLift m).contDiffOn fun y _ => gnomonicLift_ne_zero y
  have hH0 : ∀ j k : Fin m, fderiv ℝ (fderiv ℝ u) 0 (e j) (e k) = if j = k then r j else 0 := fun j k => by
    rw [← TauCeti.inner_hessianOperator_left, ← TauCeti.fderiv_gradient]
    dsimp only [u, e]
    rw [hdiag j, real_inner_smul_left]
    simp only [EuclideanSpace.inner_single_left, starRingEnd_apply, star_one, one_mul]
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [hjk]
  have hH_symm : ∀ (y : E m) (j k : Fin m),
      fderiv ℝ (fderiv ℝ u) y (e j) (e k) = fderiv ℝ (fderiv ℝ u) y (e k) (e j) := fun y j k =>
    (hu_cd.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).contDiffAt.isSymmSndFDerivAt (by norm_num) (e j) (e k)
  -- For each fixed direction `i : Fin m`, compute 1st and 2nd derivatives of `s ↦ Z_c (s • e i)` at `s = 0`!
  have hboth : ∀ i : Fin m,
      fderiv ℝ Z_c 0 (e i) =
        u 0 * ∑ k : Fin m, u3 k k i + T * u1 i - ((m : ℝ) * α - 1) / α * (r i * u1 i) ∧
      fderiv ℝ (fderiv ℝ Z_c) 0 (e i) (e i) =
        r i * T + 2 * r i * u 0 + 2 * u1 i * ∑ k : Fin m, u3 k k i + u 0 * ∑ k : Fin m, u4 k k i i -
          ((m : ℝ) * α - 1) / α * (r i ^ 2 + ∑ k : Fin m, u1 k * u3 k i i - u 0 * r i) := by
    intro i
    -- Along the line `γ(s) = s • e i`, simplify `Z_c (γ s)`!
    let γ : ℝ → E m := fun s => s • e i
    let f_u : ℝ → ℝ := fun s => u (γ s)
    let f_u1 : Fin m → ℝ → ℝ := fun k s => fderiv ℝ u (γ s) (e k)
    let f_u2 : Fin m → Fin m → ℝ → ℝ := fun j k s => fderiv ℝ (fderiv ℝ u) (γ s) (e j) (e k)
    let f_u3 : Fin m → Fin m → ℝ → ℝ := fun j k s =>
      fderiv ℝ (fun y => fderiv ℝ (fderiv ℝ u) y (e j) (e k)) (γ s) (e i)
    have hγ_d : ∀ s, HasDerivAt γ (e i) s := fun s =>
      ((hasDerivAt_id' s).smul_const (e i)).congr_deriv (one_smul _ _)
    have hfu_d : ∀ s, HasDerivAt f_u (f_u1 i s) s := fun s =>
      (hu_cd.differentiable (by simp) (γ s)).hasFDerivAt.comp_hasDerivAt s (hγ_d s)
    have hfu1_d : ∀ k s, HasDerivAt (f_u1 k) (f_u2 i k s) s := fun k s => by
      have hd : DifferentiableAt ℝ (fun y => fderiv ℝ u y (e k)) (γ s) :=
        ((ContinuousLinearMap.apply ℝ ℝ (e k)).contDiff.comp
          (hu_cd.fderiv_right (m := ∞) (by simp))).differentiable (by simp) (γ s)
      have h1 := hd.hasFDerivAt.comp_hasDerivAt s (hγ_d s)
      have hfd : fderiv ℝ (fun y => fderiv ℝ u y (e k)) (γ s) (e i) = f_u2 i k s := by
        have h2 := ((ContinuousLinearMap.apply ℝ ℝ (e k)).hasFDerivAt.comp (γ s)
          ((hu_cd.fderiv_right (m := ∞) (by simp)).differentiable (by simp) (γ s)).hasFDerivAt).fderiv
        exact DFunLike.congr_fun h2 (e i)
      rwa [hfd] at h1
    have hfu2_d : ∀ j k s, HasDerivAt (f_u2 j k) (f_u3 j k s) s := fun j k s => by
      have hcd : ContDiff ℝ ∞ (fun y => fderiv ℝ (fderiv ℝ u) y (e j) (e k)) :=
        (ContinuousLinearMap.apply ℝ ℝ (e k)).contDiff.comp <|
          (ContinuousLinearMap.apply ℝ (E m →L[ℝ] ℝ) (e j)).contDiff.comp <|
            (hu_cd.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)
      exact (hcd.differentiable (by simp) (γ s)).hasFDerivAt.comp_hasDerivAt s (hγ_d s)
    have hfu3_d0 : ∀ j k, HasDerivAt (f_u3 j k) (u4 j k i i) 0 := fun j k => by
      have hcd : ContDiff ℝ ∞ (fun y => fderiv ℝ (fun z => fderiv ℝ (fderiv ℝ u) z (e j) (e k)) y (e i)) :=
        (ContinuousLinearMap.apply ℝ ℝ (e i)).contDiff.comp <|
          ((ContinuousLinearMap.apply ℝ ℝ (e k)).contDiff.comp <|
            (ContinuousLinearMap.apply ℝ (E m →L[ℝ] ℝ) (e j)).contDiff.comp <|
              (hu_cd.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)
      have h1 := (hcd.differentiable (by simp) (γ 0)).hasFDerivAt.comp_hasDerivAt 0 (hγ_d 0)
      rw [show γ 0 = 0 by simp [γ]] at h1
      exact h1
    -- Express `Z_c (γ s) = f_u s * A s - cZ * B s` where `A` and `B` have explicit 1st & 2nd derivatives!
    let A : ℝ → ℝ := fun s => (∑ k : Fin m, f_u2 k k s) + s ^ 2 * f_u2 i i s
    let A' : ℝ → ℝ := fun s => (∑ k : Fin m, f_u3 k k s) + 2 * s * f_u2 i i s + s ^ 2 * f_u3 i i s
    let B : ℝ → ℝ := fun s => (∑ k : Fin m, (f_u1 k s) ^ 2) + (f_u s - s * f_u1 i s) ^ 2
    let B' : ℝ → ℝ := fun s =>
      (∑ k : Fin m, 2 * f_u1 k s * f_u2 i k s) - 2 * s * (f_u s - s * f_u1 i s) * f_u2 i i s
    have hZc_line : ∀ s, Z_c (γ s) = f_u s * A s - ((m : ℝ) * α - 1) / (2 * α) * B s := fun s => by
      dsimp only [Z_c]
      rw [bcdZ_gnomonicLift_eq hL.isC2Plus α (γ s)]
      have hquad : ∑ k : Fin m, ∑ l : Fin m, (γ s) k * (γ s) l * f_u2 k l s = s ^ 2 * f_u2 i i s := by
        have hc : ∀ k : Fin m, (γ s) k = if k = i then s else 0 := fun k => by
          simp [γ, e]
        simp_rw [hc]
        simp only [ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        ring
      have hlin : ∑ k : Fin m, (γ s) k * f_u1 k s = s * f_u1 i s := by
        have hc : ∀ k : Fin m, (γ s) k = if k = i then s else 0 := fun k => by
          simp [γ, e]
        simp_rw [hc]
        simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      dsimp only [A, B]
      rw [hquad, hlin]
    have hA_d : ∀ s, HasDerivAt A (A' s) s := fun s => by
      have h1 : HasDerivAt (fun t => ∑ k : Fin m, f_u2 k k t) (∑ k : Fin m, f_u3 k k s) s :=
        hasDerivAt_finset_sum' Finset.univ (fun k t => f_u2 k k t) (fun k => f_u3 k k s) fun k _ => hfu2_d k k s
      have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * s) s :=
        (hasDerivAt_pow 2 s).congr_deriv (by ring)
      have h2 := hsq.mul (hfu2_d i i s)
      exact (h1.add h2).congr_deriv (by dsimp only [A']; ring)
    have hA'_d0 : HasDerivAt A' ((∑ k : Fin m, u4 k k i i) + 2 * r i) 0 := by
      have h1 : HasDerivAt (fun t => ∑ k : Fin m, f_u3 k k t) (∑ k : Fin m, u4 k k i i) 0 :=
        hasDerivAt_finset_sum' Finset.univ (fun k t => f_u3 k k t) (fun k => u4 k k i i) fun k _ => hfu3_d0 k k
      have h2 : HasDerivAt (fun t => 2 * t * f_u2 i i t) (2 * r i) 0 := by
        have hlin : HasDerivAt (fun t : ℝ => 2 * t) 2 0 :=
          ((hasDerivAt_id' (0 : ℝ)).const_mul 2).congr_deriv (mul_one _)
        refine (hlin.mul (hfu2_d i i 0)).congr_deriv ?_
        have h0 : f_u2 i i 0 = r i := by simpa [f_u2, γ] using hH0 i i
        rw [h0]; ring
      have h3 : HasDerivAt (fun t => t ^ 2 * f_u3 i i t) 0 0 := by
        have hsq : HasDerivAt (fun t : ℝ => t ^ 2) 0 0 :=
          (hasDerivAt_pow 2 (0 : ℝ)).congr_deriv (by ring)
        exact (hsq.mul (hfu3_d0 i i)).congr_deriv (by ring)
      exact ((h1.add h2).add h3).congr_deriv (by ring)
    have hB_d : ∀ s, HasDerivAt B (B' s) s := fun s => by
      have h1 : HasDerivAt (fun t => ∑ k : Fin m, (f_u1 k t) ^ 2)
          (∑ k : Fin m, 2 * f_u1 k s * f_u2 i k s) s :=
        hasDerivAt_finset_sum' Finset.univ (fun k t => (f_u1 k t) ^ 2)
          (fun k => 2 * f_u1 k s * f_u2 i k s) fun k _ => by
            rw [show (fun t => (f_u1 k t) ^ 2) = fun t => f_u1 k t * f_u1 k t from funext fun t => sq _]
            exact ((hfu1_d k s).mul (hfu1_d k s)).congr_deriv (by ring)
      have hinner : HasDerivAt (fun t => f_u t - t * f_u1 i t) (-(s * f_u2 i i s)) s := by
        have hm := (hasDerivAt_id' s).mul (hfu1_d i s)
        exact ((hfu_d s).sub hm).congr_deriv (by ring)
      have h2 : HasDerivAt (fun t => (f_u t - t * f_u1 i t) ^ 2)
          (-2 * s * (f_u s - s * f_u1 i s) * f_u2 i i s) s := by
        rw [show (fun t => (f_u t - t * f_u1 i t) ^ 2) =
          fun t => (f_u t - t * f_u1 i t) * (f_u t - t * f_u1 i t) from funext fun t => sq _]
        exact (hinner.mul hinner).congr_deriv (by ring)
      exact (h1.add h2).congr_deriv (by dsimp only [B']; ring)
    have hB'_d0 : HasDerivAt B'
        (2 * (r i ^ 2 + ∑ k : Fin m, u1 k * u3 k i i - u 0 * r i)) 0 := by
      have h1 : HasDerivAt (fun t => ∑ k : Fin m, 2 * f_u1 k t * f_u2 i k t)
          (∑ k : Fin m, (2 * f_u2 i k 0 * f_u2 i k 0 + 2 * f_u1 k 0 * f_u3 i k 0)) 0 :=
        hasDerivAt_finset_sum' Finset.univ (fun k t => 2 * f_u1 k t * f_u2 i k t)
          (fun k => 2 * f_u2 i k 0 * f_u2 i k 0 + 2 * f_u1 k 0 * f_u3 i k 0) fun k _ =>
            (((hfu1_d k 0).const_mul 2).mul (hfu2_d i k 0)).congr_deriv (by ring)
      have h2 : HasDerivAt (fun t => 2 * t * (f_u t - t * f_u1 i t) * f_u2 i i t)
          (2 * u 0 * r i) 0 := by
        have hlin : HasDerivAt (fun t : ℝ => 2 * t) 2 0 :=
          ((hasDerivAt_id' (0 : ℝ)).const_mul 2).congr_deriv (mul_one _)
        have hinner : HasDerivAt (fun t => f_u t - t * f_u1 i t) 0 0 := by
          have hm := (hasDerivAt_id' (0 : ℝ)).mul (hfu1_d i 0)
          exact ((hfu_d 0).sub hm).congr_deriv (by ring)
        have hprod := (hlin.mul hinner).mul (hfu2_d i i 0)
        refine hprod.congr_deriv ?_
        have h0 : f_u2 i i 0 = r i := by simpa [f_u2, γ] using hH0 i i
        have hu0 : f_u 0 = u 0 := by simp [f_u, γ]
        simp only [Pi.mul_apply]; rw [h0, hu0]; ring
      refine (h1.sub h2).congr_deriv ?_
      have hsum_eq : ∑ k : Fin m, (2 * f_u2 i k 0 * f_u2 i k 0 + 2 * f_u1 k 0 * f_u3 i k 0) =
          2 * r i ^ 2 + 2 * ∑ k : Fin m, u1 k * u3 k i i := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        · have hterm : ∀ k : Fin m, 2 * f_u2 i k 0 * f_u2 i k 0 = if k = i then 2 * r i ^ 2 else 0 := fun k => by
            have hk : f_u2 i k 0 = if i = k then r i else 0 := by simpa [f_u2, γ] using hH0 i k
            rw [hk]
            by_cases hki : k = i
            · subst hki; simp; ring
            · simp [hki, Ne.symm hki]
          simp_rw [hterm]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        · refine Finset.sum_congr rfl fun k _ => ?_
          have hsym3 : f_u3 i k 0 = u3 k i i := by
            dsimp only [f_u3, u3, γ]; rw [zero_smul]
            rw [show (fun y => fderiv ℝ (fderiv ℝ u) y (e i) (e k)) =
              fun y => fderiv ℝ (fderiv ℝ u) y (e k) (e i) from funext fun y => hH_symm y i k]
          have hf1 : f_u1 k 0 = u1 k := by simp [f_u1, u1, γ]
          rw [hsym3, hf1]; ring
      rw [hsum_eq]; ring
    -- Combine into 1st and 2nd derivatives of `s ↦ Z_c (γ s)`!
    let Z1 : ℝ → ℝ := fun s => f_u1 i s * A s + f_u s * A' s - ((m : ℝ) * α - 1) / (2 * α) * B' s
    have hZ_d : ∀ s, HasDerivAt (fun t => Z_c (γ t)) (Z1 s) s := fun s => by
      rw [show (fun t => Z_c (γ t)) = fun t => f_u t * A t - ((m : ℝ) * α - 1) / (2 * α) * B t from
        funext hZc_line]
      exact ((hfu_d s).mul (hA_d s)).sub ((hB_d s).const_mul _)
    have hZ1_eq : ∀ s, fderiv ℝ Z_c (γ s) (e i) = Z1 s := fun s =>
      (hasDerivAt_line (hZc_cd.of_le (by simp)) (e i) s).unique (hZ_d s)
    -- Values at `s = 0`.
    have hA0 : A 0 = T := by
      dsimp only [A, T]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, add_zero]
      exact Finset.sum_congr rfl fun k _ => by simpa [f_u2, γ] using hH0 k k
    have hA'0 : A' 0 = ∑ k : Fin m, u3 k k i := by
      dsimp only [A', u3, f_u3, γ]; simp
    have hB'0 : B' 0 = 2 * r i * u1 i := by
      dsimp only [B']
      simp only [mul_zero, zero_mul, sub_zero]
      have hterm : ∀ k : Fin m, 2 * f_u1 k 0 * f_u2 i k 0 = if k = i then 2 * r i * u1 i else 0 := fun k => by
        have hk : f_u2 i k 0 = if i = k then r i else 0 := by simpa [f_u2, γ] using hH0 i k
        rw [hk]
        by_cases hki : k = i
        · subst hki; simp [f_u1, u1, γ]; ring
        · simp [hki, Ne.symm hki]
      simp_rw [hterm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hfd1 : fderiv ℝ Z_c 0 (e i) =
        u 0 * ∑ k : Fin m, u3 k k i + T * u1 i - ((m : ℝ) * α - 1) / α * (r i * u1 i) := by
      have h0 := hZ1_eq 0
      simp only [γ, zero_smul] at h0
      rw [h0]; dsimp only [Z1]; rw [hA0, hA'0, hB'0]
      have hfu0 : f_u 0 = u 0 := by simp [f_u, γ]
      have hfu10 : f_u1 i 0 = u1 i := by simp [f_u1, u1, γ]
      rw [hfu0, hfu10]; ring
    -- Second derivative at `s = 0`!
    have hZ1_d0 : HasDerivAt Z1
        (r i * T + 2 * r i * u 0 + 2 * u1 i * ∑ k : Fin m, u3 k k i + u 0 * ∑ k : Fin m, u4 k k i i -
          ((m : ℝ) * α - 1) / α * (r i ^ 2 + ∑ k : Fin m, u1 k * u3 k i i - u 0 * r i)) 0 := by
      have hm1 := (hfu1_d i 0).mul (hA_d 0)
      have hm2 := (hfu_d 0).mul hA'_d0
      have hm3 := hB'_d0.const_mul (((m : ℝ) * α - 1) / (2 * α))
      refine ((hm1.add hm2).sub hm3).congr_deriv ?_
      have h2ii : f_u2 i i 0 = r i := by simpa [f_u2, γ] using hH0 i i
      have hu0 : f_u 0 = u 0 := by simp [f_u, γ]
      have hu1i : f_u1 i 0 = u1 i := by simp [f_u1, u1, γ]
      rw [h2ii, hA0, hA'0, hu0, hu1i]; ring
    have hfd2 : fderiv ℝ (fderiv ℝ Z_c) 0 (e i) (e i) =
        r i * T + 2 * r i * u 0 + 2 * u1 i * ∑ k : Fin m, u3 k k i + u 0 * ∑ k : Fin m, u4 k k i i -
          ((m : ℝ) * α - 1) / α * (r i ^ 2 + ∑ k : Fin m, u1 k * u3 k i i - u 0 * r i) := by
      have hline2 := hasDerivAt_deriv_line (hZc_cd.of_le (by simp)) (e i) 0
      rw [zero_smul] at hline2
      have hfun : (fun t => fderiv ℝ Z_c (t • e i) (e i)) = Z1 := funext hZ1_eq
      rw [hfun] at hline2
      exact hline2.unique hZ1_d0
    exact ⟨hfd1, hfd2⟩
  exact ⟨fun i => (hboth i).1, fun i => (hboth i).2⟩

end ZFormula

/-! ### Section 5: Exact Evaluation of `bcdOp α (±2α) h (bcdZ m α h)` at a Diagonalized Point -/

section OpEval

variable {m : ℕ}

/-- Exact evaluation of `bcdOp α (-2 * α) h Z` and `bcdOp α (2 * α) h Z` at `northPoleVec m` in a
diagonalized chart (`D² u(0) = diag(r)`), when `L` solves `K_L = h_L^{α⁻¹}` (`α > 0`). -/
theorem bcdOp_bcdZ_at_northPole {L : ConvexBody (E (m + 1))}
    (hL_int : HasOriginInInterior L) (hL_sm : L.IsSmoothStrictlyConvex)
    {α : ℝ} (hα : 0 < α)
    (hK_eq : ∀ u : Sphere (m + 1), L.gaussCurvature u = (L.innerSupportFun u.1) ^ α⁻¹)
    {r : Fin m → ℝ} (hr : ∀ i, 0 < r i)
    (hdiag : ∀ i : Fin m,
      fderiv ℝ (∇ (gnomonicSupportFn L (LinearIsometryEquiv.refl ℝ (E (m + 1))))) 0
        (EuclideanSpace.single i 1) = r i • EuclideanSpace.single i 1) :
    let u := gnomonicSupportFn L (LinearIsometryEquiv.refl ℝ (E (m + 1)))
    let Z_c : E m → ℝ := fun y => bcdZ m α L.innerSupportFun (gnomonicLift y)
    let e : Fin m → E m := fun i => EuclideanSpace.single i 1
    let u1 : Fin m → ℝ := fun i => fderiv ℝ u 0 (e i)
    let u3 : Fin m → Fin m → Fin m → ℝ := fun i j k =>
      fderiv ℝ (fun y => fderiv ℝ (fderiv ℝ u) y (e i) (e j)) 0 (e k)
    let T : ℝ := ∑ k : Fin m, r k
    -- Symmetry of `u3` & Equation (I)
    (∀ i j k, u3 i j k = u3 j i k ∧ u3 i j k = u3 i k j) ∧
    (∀ k : Fin m, ∑ i : Fin m, (r i)⁻¹ * u3 i i k = -α⁻¹ * (u1 k / u 0)) ∧
    -- Derivative of `Z_c` at `0`
    (∀ i : Fin m, fderiv ℝ Z_c 0 (e i) =
      u 0 * ∑ k : Fin m, u3 k k i + T * u1 i - ((m : ℝ) * α - 1) / α * (r i * u1 i)) ∧
    -- `bcdOp α (-2 * α) h Z`
    (bcdOp α (-2 * α) L.innerSupportFun (bcdZ m α L.innerSupportFun) (northPoleVec m) =
      α * (u 0) ^ 2 * ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, (r i)⁻¹ * (r j)⁻¹ * (u3 i j k) ^ 2 -
        2 * α * T * ∑ k : Fin m, (r k)⁻¹ * (u1 k) ^ 2 +
        (2 * (m : ℝ) * α + (m : ℝ) - 1 - α⁻¹) * ∑ k : Fin m, (u1 k) ^ 2) ∧
    -- `bcdOp α (2 * α) h Z`
    (bcdOp α (2 * α) L.innerSupportFun (bcdZ m α L.innerSupportFun) (northPoleVec m) =
      4 * α * ∑ k : Fin m, (r k)⁻¹ * u1 k * fderiv ℝ Z_c 0 (e k) +
        α * (u 0) ^ 2 * ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, (r i)⁻¹ * (r j)⁻¹ * (u3 i j k) ^ 2 -
        2 * α * T * ∑ k : Fin m, (r k)⁻¹ * (u1 k) ^ 2 +
        (2 * (m : ℝ) * α + (m : ℝ) - 1 - α⁻¹) * ∑ k : Fin m, (u1 k) ^ 2) := by
  intro u Z_c e u1 u3 T
  have hu_eq : u = fun y => L.innerSupportFun (gnomonicLift y) := funext fun y => by
    dsimp only [u, gnomonicSupportFn]; exact supportFn_eq_innerSupportFun L _
  have hu_cd : ContDiff ℝ ∞ u := by
    rw [hu_eq, ← contDiffOn_univ]
    exact hL_sm.contDiffOn.comp (contDiff_gnomonicLift m).contDiffOn fun y _ => gnomonicLift_ne_zero y
  have hu_pos : ∀ y : E m, 0 < u y := fun y =>
    gnomonicSupportFn_pos_of_hasOriginInInterior hL_int _ y
  have hdet : ∀ y : E m, (fderiv ℝ (∇ u) y).det =
      (1 + ‖y‖ ^ 2) ^ (-(((m : ℝ) + 2 - α⁻¹) / 2)) * (u y) ^ (-α⁻¹) := fun y => by
    rw [(det_fderiv_grad_gnomonicSupportFn_of_isC2Plus hL_sm.isC2Plus y).2,
      hK_eq (gnomonicSphere y)]
    have hhs : L.innerSupportFun (gnomonicSphere y).1 = (1 + ‖y‖ ^ 2) ^ (-(1 / 2 : ℝ)) * u y := by
      rw [← supportFn_eq_innerSupportFun]
      have h1 := gnomonicSupportFn_eq_mul_supportOnSphere L (LinearIsometryEquiv.refl ℝ (E (m + 1))) y
      change u y = Real.sqrt (1 + ‖y‖ ^ 2) * supportFn L (gnomonicSphere y).1 at h1
      have hpos : 0 < 1 + ‖y‖ ^ 2 := by positivity
      have hsq : Real.sqrt (1 + ‖y‖ ^ 2) = (1 + ‖y‖ ^ 2) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
      rw [hsq] at h1
      have hinv : (1 + ‖y‖ ^ 2) ^ (-(1 / 2 : ℝ)) * (1 + ‖y‖ ^ 2) ^ (1 / 2 : ℝ) = 1 := by
        rw [← Real.rpow_add hpos, neg_add_cancel, Real.rpow_zero]
      calc supportFn L (gnomonicSphere y).1
          = ((1 + ‖y‖ ^ 2) ^ (-(1 / 2 : ℝ)) * (1 + ‖y‖ ^ 2) ^ (1 / 2 : ℝ)) *
              supportFn L (gnomonicSphere y).1 := by rw [hinv, one_mul]
        _ = (1 + ‖y‖ ^ 2) ^ (-(1 / 2 : ℝ)) *
              ((1 + ‖y‖ ^ 2) ^ (1 / 2 : ℝ) * supportFn L (gnomonicSphere y).1) := by ring
        _ = (1 + ‖y‖ ^ 2) ^ (-(1 / 2 : ℝ)) * u y := by rw [← h1]
    have hpos : 0 < 1 + ‖y‖ ^ 2 := by positivity
    rw [hhs, Real.mul_rpow (Real.rpow_nonneg hpos.le _) (hu_pos y).le,
      ← Real.rpow_mul hpos.le, mul_inv,
      ← Real.rpow_neg hpos.le, ← Real.rpow_neg (hu_pos y).le, ← mul_assoc, ← Real.rpow_add hpos]
    congr 2; ring
  obtain ⟨hu3_symm, hu4_symm, hEq1, hEq2⟩ :=
    log_det_hessian_derivs_at_zero hα hu_cd hu_pos hr hdiag hdet
  obtain ⟨hdZ1_raw, hdZ2_raw⟩ := bcdZ_derivs_at_zero hL_sm α hdiag
  have hdZ1 : ∀ i : Fin m, fderiv ℝ Z_c 0 (e i) =
      u 0 * ∑ k : Fin m, u3 k k i + T * u1 i - ((m : ℝ) * α - 1) / α * (r i * u1 i) := hdZ1_raw
  have hdZ2 : ∀ i : Fin m, fderiv ℝ (fderiv ℝ Z_c) 0 (e i) (e i) =
      r i * T + 2 * r i * u 0 + 2 * u1 i * ∑ k : Fin m, u3 k k i +
        u 0 * ∑ k : Fin m, fderiv ℝ (fun y => fderiv ℝ (fun z => fderiv ℝ (fderiv ℝ u) z (e k) (e k)) y (e i)) 0 (e i) -
        ((m : ℝ) * α - 1) / α * (r i ^ 2 + ∑ k : Fin m, u1 k * u3 k i i - u 0 * r i) := hdZ2_raw
  -- Compute the principal second-order part `L_Z = α * u 0 * ∑ i, (r i)⁻¹ * ∂_ii Z_c(0)`.
  have hLZ : α * u 0 * ∑ i : Fin m, (r i)⁻¹ * fderiv ℝ (fderiv ℝ Z_c) 0 (e i) (e i) =
      α * (u 0) ^ 2 * ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, (r i)⁻¹ * (r j)⁻¹ * (u3 i j k) ^ 2 +
        2 * α * u 0 * ∑ i : Fin m, (r i)⁻¹ * u1 i * ∑ k : Fin m, u3 k k i +
        (1 + ((m : ℝ) * α - 1) / α) * ∑ k : Fin m, (u1 k) ^ 2 := by
    simp_rw [hdZ2]
    -- Split the sum `∑ i, (r i)⁻¹ * (...)` into clean pieces!
    have hsplit : ∀ i : Fin m, (r i)⁻¹ *
        (r i * T + 2 * r i * u 0 + 2 * u1 i * ∑ k : Fin m, u3 k k i +
          u 0 * ∑ k : Fin m, fderiv ℝ (fun y => fderiv ℝ (fun z => fderiv ℝ (fderiv ℝ u) z (e k) (e k)) y (e i)) 0 (e i) -
          ((m : ℝ) * α - 1) / α * (r i ^ 2 + ∑ k : Fin m, u1 k * u3 k i i - u 0 * r i)) =
        (T + 2 * u 0 + ((m : ℝ) * α - 1) / α * u 0 - ((m : ℝ) * α - 1) / α * r i) +
        2 * ((r i)⁻¹ * u1 i * ∑ k : Fin m, u3 k k i) +
        u 0 * ∑ k : Fin m, (r i)⁻¹ * fderiv ℝ (fun y => fderiv ℝ (fun z => fderiv ℝ (fderiv ℝ u) z (e k) (e k)) y (e i)) 0 (e i) -
        ((m : ℝ) * α - 1) / α * ∑ k : Fin m, u1 k * ((r i)⁻¹ * u3 k i i) := fun i => by
      have hri : r i ≠ 0 := (hr i).ne'
      have h1 : (r i)⁻¹ * (u 0 * ∑ k : Fin m, fderiv ℝ (fun y => fderiv ℝ (fun z => fderiv ℝ (fderiv ℝ u) z (e k) (e k)) y (e i)) 0 (e i)) =
          u 0 * ∑ k : Fin m, (r i)⁻¹ * fderiv ℝ (fun y => fderiv ℝ (fun z => fderiv ℝ (fderiv ℝ u) z (e k) (e k)) y (e i)) 0 (e i) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      have h2 : (r i)⁻¹ * (((m : ℝ) * α - 1) / α * ∑ k : Fin m, u1 k * u3 k i i) =
          ((m : ℝ) * α - 1) / α * ∑ k : Fin m, u1 k * ((r i)⁻¹ * u3 k i i) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      have hexp : (r i)⁻¹ * (r i * T + 2 * r i * u 0 + 2 * u1 i * ∑ k : Fin m, u3 k k i +
            u 0 * ∑ k : Fin m, fderiv ℝ (fun y => fderiv ℝ (fun z => fderiv ℝ (fderiv ℝ u) z (e k) (e k)) y (e i)) 0 (e i) -
            ((m : ℝ) * α - 1) / α * (r i ^ 2 + ∑ k : Fin m, u1 k * u3 k i i - u 0 * r i)) =
          (T + 2 * u 0 + ((m : ℝ) * α - 1) / α * u 0 - ((m : ℝ) * α - 1) / α * r i) +
          2 * ((r i)⁻¹ * u1 i * ∑ k : Fin m, u3 k k i) +
          (r i)⁻¹ * (u 0 * ∑ k : Fin m, fderiv ℝ (fun y => fderiv ℝ (fun z => fderiv ℝ (fderiv ℝ u) z (e k) (e k)) y (e i)) 0 (e i)) -
          (r i)⁻¹ * (((m : ℝ) * α - 1) / α * ∑ k : Fin m, u1 k * u3 k i i) := by
        field_simp [hri]; ring
      rw [hexp, h1, h2]
    simp_rw [hsplit]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
    -- Piece 1: constant/linear terms in `r i`.
    have hp1 : ∑ i : Fin m, (T + 2 * u 0 + ((m : ℝ) * α - 1) / α * u 0 - ((m : ℝ) * α - 1) / α * r i) =
        (m : ℝ) * T + (m : ℝ) * (2 * u 0 + ((m : ℝ) * α - 1) / α * u 0) - ((m : ℝ) * α - 1) / α * T := by
      have hlast : ∑ i : Fin m, ((m : ℝ) * α - 1) / α * r i = ((m : ℝ) * α - 1) / α * T :=
        (Finset.mul_sum Finset.univ r (((m : ℝ) * α - 1) / α)).symm
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, hlast,
        Finset.sum_const, Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul]
      ring
    -- Piece 2: `2 * ∑ i, (r i)⁻¹ * u1 i * ∑ k, u3 k k i`.
    have hp2 : ∑ i : Fin m, 2 * ((r i)⁻¹ * u1 i * ∑ k : Fin m, u3 k k i) =
        2 * ∑ i : Fin m, (r i)⁻¹ * u1 i * ∑ k : Fin m, u3 k k i := by rw [← Finset.mul_sum]
    -- Piece 3: fourth-derivative sum via Equation (II)!
    have hp3 : ∑ i : Fin m, u 0 * ∑ k : Fin m, (r i)⁻¹ *
          fderiv ℝ (fun y => fderiv ℝ (fun z => fderiv ℝ (fderiv ℝ u) z (e k) (e k)) y (e i)) 0 (e i) =
        u 0 * (∑ k : Fin m, ∑ i : Fin m, ∑ j : Fin m, (r i)⁻¹ * (r j)⁻¹ * (u3 i j k) ^ 2 -
          ((m : ℝ) * ((m : ℝ) + 2 - α⁻¹) + α⁻¹ * (T / u 0)) +
          α⁻¹ * (∑ k : Fin m, (u1 k) ^ 2) / (u 0) ^ 2) := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      have hinner : ∀ k : Fin m, ∑ i : Fin m, (r i)⁻¹ *
            fderiv ℝ (fun y => fderiv ℝ (fun z => fderiv ℝ (fderiv ℝ u) z (e k) (e k)) y (e i)) 0 (e i) =
          ∑ i : Fin m, ∑ j : Fin m, (r i)⁻¹ * (r j)⁻¹ * (u3 i j k) ^ 2 -
            ((m : ℝ) + 2 - α⁻¹ + α⁻¹ * (r k / u 0)) + α⁻¹ * ((u1 k) ^ 2 / (u 0) ^ 2) := fun k => by
        have hswap : ∀ i : Fin m,
            fderiv ℝ (fun y => fderiv ℝ (fun z => fderiv ℝ (fderiv ℝ u) z (e k) (e k)) y (e i)) 0 (e i) =
            fderiv ℝ (fun y => fderiv ℝ (fun z => fderiv ℝ (fderiv ℝ u) z (e i) (e i)) y (e k)) 0 (e k) :=
          fun i => (hu4_symm k k i i).1
        simp_rw [hswap]
        have h2 := hEq2 k k
        simp only [↓reduceIte] at h2
        rw [h2]
        congr 1; congr 1
        · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        · ring
      simp_rw [hinner]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hlin : ∑ k : Fin m, α⁻¹ * (r k / u 0) = α⁻¹ * (T / u 0) := by
        rw [← Finset.mul_sum, ← Finset.sum_div]
      have hsq : ∑ k : Fin m, α⁻¹ * ((u1 k) ^ 2 / (u 0) ^ 2) =
          α⁻¹ * (∑ k : Fin m, (u1 k) ^ 2) / (u 0) ^ 2 := by
        rw [← Finset.mul_sum, ← Finset.sum_div, mul_div_assoc]
      simp [hlin, hsq]; ring
    -- Piece 4: third-derivative drift sum via Equation (I)!
    have hp4 : ∑ i : Fin m, ((m : ℝ) * α - 1) / α * ∑ k : Fin m, u1 k * ((r i)⁻¹ * u3 k i i) =
        -(((m : ℝ) * α - 1) / α ^ 2) * (∑ k : Fin m, (u1 k) ^ 2) / u 0 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      have hEq1' : ∀ k : Fin m, ∑ i : Fin m, (r i)⁻¹ * u3 i i k = -α⁻¹ * (u1 k / u 0) := hEq1
      have hinner : ∀ k : Fin m, ∑ i : Fin m, u1 k * ((r i)⁻¹ * u3 k i i) =
          -α⁻¹ * ((u1 k) ^ 2 / u 0) := fun k => by
        rw [← Finset.mul_sum]
        have hsym : ∀ i : Fin m, u3 k i i = u3 i i k := fun i =>
          ((hu3_symm k i i).1).trans (hu3_symm i k i).2
        simp_rw [hsym]
        rw [hEq1' k]; ring
      simp_rw [hinner, ← Finset.mul_sum, ← Finset.sum_div]
      field_simp [hα.ne', (hu_pos 0).ne']
    rw [hp1, hp2, hp3, hp4]
    have htriple : ∑ k : Fin m, ∑ i : Fin m, ∑ j : Fin m, (r i)⁻¹ * (r j)⁻¹ * (u3 i j k) ^ 2 =
        ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, (r i)⁻¹ * (r j)⁻¹ * (u3 i j k) ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
    rw [htriple]
    field_simp [hα.ne', (hu_pos 0).ne']; ring
  -- Evaluate `bcdOp α (-2*α)` and `bcdOp α (2*α)` via `bcdOp_eq_diag_sum`!
  have hZ_cd2 : ContDiffOn ℝ 2 (bcdZ m α L.innerSupportFun) ({0}ᶜ : Set (E (m + 1))) :=
    (contDiffOn_bcdZ hL_sm α).of_le (by simp)
  have hZ_hom : ∀ z (t : ℝ), 0 < t → bcdZ m α L.innerSupportFun (t • z) = bcdZ m α L.innerSupportFun z :=
    fun z t ht => by
      by_cases hz : z = 0
      · subst hz; simp
      · exact bcdZ_smul_pos hL_sm.isC2Plus α hz ht
  have hop_neg := bcdOp_eq_diag_sum hL_sm.isC2Plus (α := α) (β := -2 * α) hZ_cd2 hZ_hom hr hdiag
  have hop_pos := bcdOp_eq_diag_sum hL_sm.isC2Plus (α := α) (β := 2 * α) hZ_cd2 hZ_hom hr hdiag
  have hdrift_exp : ∑ i : Fin m, (r i)⁻¹ * u1 i * fderiv ℝ Z_c 0 (e i) =
      u 0 * ∑ i : Fin m, (r i)⁻¹ * u1 i * ∑ k : Fin m, u3 k k i +
        T * ∑ k : Fin m, (r k)⁻¹ * (u1 k) ^ 2 -
        ((m : ℝ) * α - 1) / α * ∑ k : Fin m, (u1 k) ^ 2 := by
    simp_rw [hdZ1]
    have hterm : ∀ i : Fin m, (r i)⁻¹ * u1 i *
        (u 0 * ∑ k : Fin m, u3 k k i + T * u1 i - ((m : ℝ) * α - 1) / α * (r i * u1 i)) =
        u 0 * ((r i)⁻¹ * u1 i * ∑ k : Fin m, u3 k k i) + T * ((r i)⁻¹ * (u1 i) ^ 2) -
        ((m : ℝ) * α - 1) / α * (u1 i) ^ 2 := fun i => by
      have hri : r i ≠ 0 := (hr i).ne'
      field_simp [hri]
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  have heval_neg : bcdOp α (-2 * α) L.innerSupportFun (bcdZ m α L.innerSupportFun) (northPoleVec m) =
      α * (u 0) ^ 2 * ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, (r i)⁻¹ * (r j)⁻¹ * (u3 i j k) ^ 2 -
        2 * α * T * ∑ k : Fin m, (r k)⁻¹ * (u1 k) ^ 2 +
        (2 * (m : ℝ) * α + (m : ℝ) - 1 - α⁻¹) * ∑ k : Fin m, (u1 k) ^ 2 := by
    rw [hop_neg, hLZ, hdrift_exp]
    field_simp [hα.ne']; ring
  have heval_pos : bcdOp α (2 * α) L.innerSupportFun (bcdZ m α L.innerSupportFun) (northPoleVec m) =
      4 * α * ∑ k : Fin m, (r k)⁻¹ * u1 k * fderiv ℝ Z_c 0 (e k) +
        α * (u 0) ^ 2 * ∑ i : Fin m, ∑ j : Fin m, ∑ k : Fin m, (r i)⁻¹ * (r j)⁻¹ * (u3 i j k) ^ 2 -
        2 * α * T * ∑ k : Fin m, (r k)⁻¹ * (u1 k) ^ 2 +
        (2 * (m : ℝ) * α + (m : ℝ) - 1 - α⁻¹) * ∑ k : Fin m, (u1 k) ^ 2 := by
    rw [hop_pos, hLZ]
    have hdiff : 2 * α * ∑ i : Fin m, (r i)⁻¹ * u1 i * fderiv ℝ Z_c 0 (e i) =
        4 * α * ∑ k : Fin m, (r k)⁻¹ * u1 k * fderiv ℝ Z_c 0 (e k) -
        2 * α * ∑ i : Fin m, (r i)⁻¹ * u1 i * fderiv ℝ Z_c 0 (e i) := by ring
    rw [hdiff, hdrift_exp]
    field_simp [hα.ne']; ring
  exact ⟨hu3_symm, hEq1, hdZ1, heval_neg, heval_pos⟩

end OpEval

end UnifiedFlow.Rigidity.BCD

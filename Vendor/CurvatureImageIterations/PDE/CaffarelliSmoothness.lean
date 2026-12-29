module

public import CurvatureImageIterations.PDE.GnomonicC11
public import ExtraPaperLib.Analysis.PDE.MongeAmpere.InteriorHolderRegularity
public import UnifiedFlow.Vendor.PaperLib.Geometry.Convex.CentroaffineSupport.PolarDuality
public import TauCeti.Analysis.Calculus.Morse.Linearization
public import ExtraTauCeti.Analysis.Convex.MongeAmpere.Linearization
public import TauCeti.Analysis.Holder.Jet.Basic
public import TauCeti.Analysis.Holder.Jet.Bounds

@[expose] public section

/-!
# Caffarelli `C^{1,1} → C^{2,α} → C^∞` Bootstrap & Global Smoothness of `L_p` Minkowski Solutions

Combining the global `C^{1,1}` regularity of gnomonic support functions proved in
`GnomonicC11.lean` (`exists_global_lipschitz_grad_gnomonicSupportFn`), the interior `C^{2,1/4}`
regularity theorem (`PaperLib.MongeAmpere.contDiffOn_two_holder_of_c11_mongeAmpere`), and the
higher-order Schauder bootstrap (`TauCeti.diffQuot_boost_from_schauder`,
`TauCeti.isLocHolderContDiff_of_sum_smul_fderiv_fderiv_eq`), this module proves unconditionally:

1. **Higher-order Monge–Ampère bootstrap** (`contDiffOn_infty_of_mongeAmpere_rpow`):
   for every `1 ≤ n`, every positive locally `C^{2,α}` strictly convex solution `u` of
   `det (D² u x) = A x * (u x) ^ r` (`A ∈ C^∞`, `A > 0`) on an open set `Ω ⊆ ℝⁿ` is `C^∞` on `Ω`.
2. **Smoothness of gnomonic support functions** (`contDiff_infty_gnomonicSupportFn_lp`):
   for every `1 ≤ m`, `p : ℝ`, `c > 0`, `L ∈ 𝒦_o` solving `h_L^{1-p} f_L = c`, and every orthogonal
   map `Q`, `gnomonicSupportFn L Q` is `C^∞` on `E m` with strictly positive-definite Hessian and
   `det (D² u_{L,Q} y) = c * (1 + ‖y‖²)^{-(m+1+p)/2} * u_{L,Q}(y)^{p-1}`.
3. **Global spherical patching** (`isSmoothStrictlyConvex_and_gaussCurvature_of_lp_minkowski`):
   for every `2 ≤ n`, `p : ℝ`, `c > 0`, and `L ∈ 𝒦_o` solving `h_L^{1-p} f_L = c`, `L` is smooth
   and strictly convex (`L.IsSmoothStrictlyConvex`, i.e., `C^∞_+`), and its Gauss curvature
   satisfies `L.gaussCurvature x = c⁻¹ * L.innerSupportFun x.1 ^ (1 - p)` for all `x ∈ 𝕊^{n-1}`.
-/

open scoped RealInnerProductSpace Pointwise Topology ENNReal NNReal ContDiff Gradient Matrix
  Matrix.Norms.Operator Classical
open Set Metric Filter MeasureTheory InnerProductSpace TauCeti

namespace CurvatureImageIterations

noncomputable section

/-! ### Section 1: Local `C^{k,α}` Closure for Real Powers & Monge–Ampère Schauder Bootstrap -/

section SmoothBootstrap

variable {d : ℕ}

local notation "Ed" => EuclideanSpace ℝ (Fin (d + 1))

/-- Local `C^{k,α}` regularity is preserved by real powers `u ↦ u ^ r` whenever `u > 0` on `Ω`. -/
private lemma isLocHolderContDiff_rpow_pos {α : ℝ≥0} (hα1 : α ≤ 1)
    {Ω : Set Ed} (hΩ : IsOpen Ω) {u : Ed → ℝ} (hu_pos : ∀ x ∈ Ω, 0 < u x) :
    ∀ (k : ℕ) (r : ℝ), IsLocHolderContDiff α k u Ω →
      IsLocHolderContDiff α k (fun x => (u x) ^ r) Ω := by
  intro k
  induction k with
  | zero =>
    intro r hu
    have hu0 := isLocHolderContDiff_iff.mp hu
    have hcont : ContinuousOn (fun x => (u x) ^ r) Ω :=
      hu0.1.continuousOn.rpow_const fun x hx => Or.inl (hu_pos x hx).ne'
    refine isLocHolderContDiff_iff.mpr ⟨contDiffOn_zero.mpr hcont, fun x hx => ?_⟩
    obtain ⟨ρ, hρ, hρΩ, K, hK⟩ := hu0.2 x hx
    have hKu : HolderOnWith K α u (closedBall x ρ) :=
      holderOnWith_iteratedFDeriv_zero_iff.mp hK
    have hcomp : IsCompact (closedBall x ρ) := isCompact_closedBall x ρ
    have hne : (closedBall x ρ).Nonempty := ⟨x, mem_closedBall_self hρ.le⟩
    obtain ⟨x_min, hx_min, hmin⟩ := hcomp.exists_isMinOn hne (hu0.1.continuousOn.mono hρΩ)
    obtain ⟨x_max, hx_max, hmax⟩ := hcomp.exists_isMaxOn hne (hu0.1.continuousOn.mono hρΩ)
    set a := u x_min
    set b := u x_max
    have ha_pos : 0 < a := hu_pos x_min (hρΩ hx_min)
    have hab : a ≤ b := hmin hx_max
    have hcd_pow : ContDiffOn ℝ 1 (fun t : ℝ => t ^ r) (Icc a b) :=
      fun t ht => (Real.contDiffAt_rpow_const (Or.inl (ha_pos.trans_le ht.1).ne')).contDiffWithinAt
    have hderiv_pow : ∀ t ∈ Icc a b, HasDerivAt (fun s : ℝ => s ^ r) (r * t ^ (r - 1)) t :=
      fun t ht => Real.hasDerivAt_rpow_const (Or.inl (ha_pos.trans_le ht.1).ne')
    have hderiv_cont : ContinuousOn (fun t : ℝ => r * t ^ (r - 1)) (Icc a b) :=
      continuousOn_const.mul (continuousOn_id.rpow_const fun t ht => Or.inl (ha_pos.trans_le ht.1).ne')
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hderiv_cont
    set L : ℝ := max 0 M
    have hL_nn : 0 ≤ L := le_max_left _ _
    have hpow_lip : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, |s ^ r - t ^ r| ≤ L * |s - t| := by
      have hlt_bound : ∀ {s t : ℝ}, s ∈ Icc a b → t ∈ Icc a b → s < t →
          |t ^ r - s ^ r| ≤ L * (t - s) := fun {s t} hs ht hst => by
        obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (fun y : ℝ => y ^ r) hst
          (fun y hy => (hderiv_pow y ⟨hs.1.trans hy.1, hy.2.trans ht.2⟩).continuousAt.continuousWithinAt)
          (fun y hy => (hderiv_pow y ⟨hs.1.trans hy.1.le, hy.2.le.trans ht.2⟩).differentiableAt.differentiableWithinAt)
        have hcI : c ∈ Icc a b := ⟨hs.1.trans hc.1.le, hc.2.le.trans ht.2⟩
        have hd_eq : deriv (fun y : ℝ => y ^ r) c = r * c ^ (r - 1) := (hderiv_pow c hcI).deriv
        rw [hd_eq, eq_div_iff (sub_pos.mpr hst).ne'] at hslope
        rw [← hslope, abs_mul, abs_of_pos (sub_pos.mpr hst)]
        have hMc : |r * c ^ (r - 1)| ≤ L :=
          (Real.norm_eq_abs _ ▸ hM c hcI).trans (le_max_right 0 M)
        exact mul_le_mul_of_nonneg_right hMc (sub_pos.mpr hst).le
      intro s hs t ht
      rcases lt_trichotomy s t with hlt | rfl | hgt
      · rw [abs_sub_comm (s ^ r), abs_sub_comm s, abs_of_pos (sub_pos.mpr hlt)]
        exact hlt_bound hs ht hlt
      · simp
      · rw [abs_of_pos (sub_pos.mpr hgt)]
        exact hlt_bound ht hs hgt
    refine ⟨ρ, hρ, hρΩ, L.toNNReal * K, holderOnWith_iteratedFDeriv_zero_iff.mpr ?_⟩
    refine HolderOnWith.of_dist_le fun y hy z hz => ?_
    rw [Real.dist_eq, NNReal.coe_mul, Real.coe_toNNReal _ hL_nn, mul_assoc]
    have h1 := hpow_lip (u y) ⟨hmin hy, hmax hy⟩ (u z) ⟨hmin hz, hmax hz⟩
    have h2 : |u y - u z| ≤ (K : ℝ) * dist y z ^ (α : ℝ) := by
      simpa [Real.dist_eq] using hKu.dist_le hy hz
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hL_nn)
  | succ k ih =>
    intro r hu
    have hu1 : ContDiffOn ℝ 1 u Ω :=
      (isLocHolderContDiff_iff.mp hu).1.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k))
    have hpow1 : ContDiffOn ℝ 1 (fun x => (u x) ^ r) Ω :=
      hu1.rpow_const_of_ne fun x hx => (hu_pos x hx).ne'
    refine isLocHolderContDiff_succ_of_forall_single hα1 hΩ hpow1 fun j => ?_
    have hprod : IsLocHolderContDiff α k
        (fun x => (r * (u x) ^ (r - 1)) * fderiv ℝ u x (EuclideanSpace.single j 1)) Ω :=
      isLocHolderContDiff_mul hα1 hΩ
        (isLocHolderContDiff_mul hα1 hΩ
          (isLocHolderContDiff_of_contDiffOn_infty hα1 k hΩ contDiffOn_const)
          (ih (r - 1) (isLocHolderContDiff_of_le hα1 (Nat.le_succ k) hΩ hu)))
        (isLocHolderContDiff_fderiv_apply hΩ hu (EuclideanSpace.single j 1))
    refine isLocHolderContDiff_congr hΩ (fun x hx => ?_) hprod
    have hux_diff : DifferentiableAt ℝ u x :=
      (hu1.contDiffAt (hΩ.mem_nhds hx)).differentiableAt one_ne_zero
    have hfd : HasFDerivAt (fun z => (u z) ^ r)
        ((r * (u x) ^ (r - 1)) • fderiv ℝ u x) x := by
      have hrp := Real.hasDerivAt_rpow_const (p := r) (Or.inl (hu_pos x hx).ne')
      exact hrp.comp_hasFDerivAt x hux_diff.hasFDerivAt
    rw [hfd.fderiv]; simp [smul_eq_mul]

private lemma hessian_quad_bounds_on_compact {Ω S : Set Ed} (hΩ : IsOpen Ω)
    {u : Ed → ℝ} (hu : ContDiffOn ℝ 2 u Ω)
    (hpd : ∀ x ∈ Ω, ∀ v : Ed, v ≠ 0 → 0 < ⟪fderiv ℝ (∇ u) x v, v⟫)
    (hS : IsCompact S) (hSne : S.Nonempty) (hSΩ : S ⊆ Ω) :
    ∃ lam₀ Lam₀ : ℝ, 0 < lam₀ ∧ lam₀ ≤ Lam₀ ∧
      ∀ x ∈ S, ∀ ξ : Ed,
        lam₀ * ‖ξ‖ ^ 2 ≤ ⟪fderiv ℝ (∇ u) x ξ, ξ⟫ ∧
          ⟪fderiv ℝ (∇ u) x ξ, ξ⟫ ≤ Lam₀ * ‖ξ‖ ^ 2 := by
  have hH_cont : ContinuousOn (fderiv ℝ (∇ u)) S := by
    have h1 : ContDiffOn ℝ 1 (∇ u) Ω :=
      (toDual ℝ Ed).symm.contDiff.comp_contDiffOn (hu.fderiv_of_isOpen hΩ (by norm_num))
    exact (h1.continuousOn_fderiv_of_isOpen hΩ le_rfl).mono hSΩ
  have hq_cont : ContinuousOn (fun p : Ed × Ed => ⟪fderiv ℝ (∇ u) p.1 p.2, p.2⟫)
      (S ×ˢ sphere (0 : Ed) 1) :=
    ((hH_cont.comp continuousOn_fst mapsTo_fst_prod).clm_apply
      continuousOn_snd).inner continuousOn_snd
  obtain ⟨x₁, hx₁⟩ := hSne
  have hK_ne : (S ×ˢ sphere (0 : Ed) 1).Nonempty :=
    ⟨(x₁, EuclideanSpace.single 0 1), hx₁, by simp⟩
  have hK_comp : IsCompact (S ×ˢ sphere (0 : Ed) 1) := hS.prod (isCompact_sphere 0 1)
  obtain ⟨p_min, hp_min, hmin⟩ := hK_comp.exists_isMinOn hK_ne hq_cont
  obtain ⟨p_max, hp_max, hmax⟩ := hK_comp.exists_isMaxOn hK_ne hq_cont
  set lam₀ : ℝ := ⟪fderiv ℝ (∇ u) p_min.1 p_min.2, p_min.2⟫
  set Lam₀ : ℝ := ⟪fderiv ℝ (∇ u) p_max.1 p_max.2, p_max.2⟫
  have hlam₀ : 0 < lam₀ := hpd p_min.1 (hSΩ hp_min.1) p_min.2 fun h0 => by
    have := mem_sphere_zero_iff_norm.mp hp_min.2; simp [h0] at this
  refine ⟨lam₀, Lam₀, hlam₀, hmin hp_max, fun x hx ξ => ?_⟩
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp
  · set e := ‖ξ‖⁻¹ • ξ
    have he : e ∈ sphere (0 : Ed) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hξ)]
    have hlo : lam₀ ≤ ⟪fderiv ℝ (∇ u) x e, e⟫ := hmin (a := (x, e)) ⟨hx, he⟩
    have hhi : ⟪fderiv ℝ (∇ u) x e, e⟫ ≤ Lam₀ := hmax (a := (x, e)) ⟨hx, he⟩
    have hsc : ⟪fderiv ℝ (∇ u) x e, e⟫ = ‖ξ‖⁻¹ ^ 2 * ⟪fderiv ℝ (∇ u) x ξ, ξ⟫ := by
      dsimp only [e]; rw [map_smul, real_inner_smul_left, real_inner_smul_right]; ring
    rw [hsc] at hlo hhi
    have hsq : 0 < ‖ξ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hξ)
    constructor
    · have h := mul_le_mul_of_nonneg_right hlo hsq.le; field_simp at h; linarith
    · have h := mul_le_mul_of_nonneg_right hhi hsq.le; field_simp at h; linarith

private lemma mongeAmpere_boost_two_to_three
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) {Ω : Set Ed} (hΩ : IsOpen Ω)
    {u G : Ed → ℝ} (hu : IsLocHolderContDiff α 2 u Ω) (hG : IsLocHolderContDiff α 1 G Ω)
    (hpd : ∀ x ∈ Ω, ∀ v : Ed, v ≠ 0 → 0 < ⟪fderiv ℝ (∇ u) x v, v⟫)
    (hpde : ∀ x ∈ Ω, (fderiv ℝ (∇ u) x).det = G x) :
    IsLocHolderContDiff α 3 u Ω := by
  let Hmat : Ed → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
    fun x => Matrix.of fun i j =>
      fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  have hu2 : ContDiffOn ℝ 2 u Ω := (isLocHolderContDiff_iff.mp hu).1
  have hG1 : ContDiffOn ℝ 1 G Ω := (isLocHolderContDiff_iff.mp hG).1
  have hH_symm : ∀ x ∈ Ω, (Hmat x).IsHermitian := fun x hx => by
    ext i j
    simp only [Hmat, Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
    exact (hu2.contDiffAt (hΩ.mem_nhds hx)).isSymmSndFDerivAt (by norm_num) _ _
  have hH_quad :
      ∀ x ∈ Ω, ∀ ξ : Ed, (Hmat x).toQuadraticForm' ξ = ⟪fderiv ℝ (∇ u) x ξ, ξ⟫ :=
    fun x hx ξ => by
      rw [Matrix.toQuadraticForm'_apply, fderiv_gradient, inner_hessianOperator_left]
      conv_rhs => rw [eq_sum_smul_single ξ]
      simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
        smul_eq_mul, dotProduct, Matrix.mulVec, Hmat,
        Matrix.of_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      change ξ i * (fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) * ξ j) =
        ξ i * (ξ j * fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single j 1) (EuclideanSpace.single i 1))
      rw [(hu2.contDiffAt (hΩ.mem_nhds hx)).isSymmSndFDerivAt (by norm_num) _ _]
      ring
  have hH_det : ∀ x ∈ Ω, (Hmat x).det = G x := fun x hx => by
    rw [← hpde x hx, fderiv_gradient,
      (EuclideanSpace.basisFun (Fin (d + 1)) ℝ).det_hessianOperator u x]
    congr 1; ext i j
    simp only [Hmat, Matrix.of_apply, EuclideanSpace.basisFun_apply]
    exact ((hu2.contDiffAt (hΩ.mem_nhds hx)).isSymmSndFDerivAt (by norm_num) _ _).symm
  refine isLocHolderContDiff_succ_of_forall_single hα1.le hΩ
    (hu2.of_le (by norm_num)) fun k => ?_
  have hloc : ∀ x₀ ∈ Ω, ∃ r > 0, ball x₀ (r / 2) ⊆ Ω ∧
      ContDiffOn ℝ 2 (fun x => fderiv ℝ u x (EuclideanSpace.single k 1))
        (ball x₀ (r / 2)) ∧
      ∃ H : ℝ≥0, HolderOnWith H α
        (iteratedFDeriv ℝ 2 (fun x => fderiv ℝ u x (EuclideanSpace.single k 1)))
        (closedBall x₀ (r / 4)) := by
    intro x₀ hx₀
    obtain ⟨ε, hε, hεΩ⟩ := Metric.isOpen_iff.mp hΩ x₀ hx₀
    set r := ε / 8
    have hr : 0 < r := by positivity
    have h4r_sub : closedBall x₀ (4 * r) ⊆ Ω :=
      (closedBall_subset_ball (by simp only [r]; linarith)).trans hεΩ
    have hc4 : IsCompact (closedBall x₀ (4 * r)) := isCompact_closedBall x₀ (4 * r)
    obtain ⟨lam₀, Lam₀, hlam₀, hlam₀_le, hH_qbounds⟩ :=
      hessian_quad_bounds_on_compact hΩ hu2 hpd hc4
        (nonempty_closedBall.mpr (by positivity)) h4r_sub
    have hH_bounds : ∀ x ∈ closedBall x₀ (4 * r), ∀ ξ : Ed,
        lam₀ * ‖ξ‖ ^ 2 ≤ (Hmat x).toQuadraticForm' ξ ∧
          (Hmat x).toQuadraticForm' ξ ≤ Lam₀ * ‖ξ‖ ^ 2 := fun x hx ξ => by
      rw [hH_quad x (h4r_sub hx) ξ]; exact hH_qbounds x hx ξ
    obtain ⟨Mu2, hMu2⟩ := hc4.exists_bound_of_continuousOn
      ((continuousOn_iteratedFDeriv_of_isOpen hΩ hu2 le_rfl).mono h4r_sub)
    obtain ⟨Ku2, hKu2⟩ := isLocHolderContDiff_holderOnWith_of_isCompact hΩ hu hc4 h4r_sub
    obtain ⟨KdG, hKdG⟩ := isLocHolderContDiff_holderOnWith_of_isCompact hΩ
      (isLocHolderContDiff_fderiv_apply hΩ hG (EuclideanSpace.single k 1)) hc4 h4r_sub
    set B : ℝ := ((d : ℝ) + 1) * max Mu2 0
    have hHmat_norm :
        ∀ x ∈ closedBall x₀ (4 * r), ‖Hmat x‖ ≤ B := fun x hx => by
      refine linfty_opNorm_le_of_entry_le (le_max_right _ _) fun i j => ?_
      simp only [Hmat, Matrix.of_apply]
      exact (ContinuousLinearMap.le_opNorm₂ _ _ _).trans <| by
        rw [PiLp.norm_single, PiLp.norm_single, norm_one, mul_one, mul_one,
          ← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
        exact (hMu2 x hx).trans (le_max_left _ _)
    set KH : ℝ≥0 := ((d + 1 : ℕ) : ℝ≥0) * Ku2
    have hHmat_hol : HolderOnWith KH α Hmat (closedBall x₀ (4 * r)) := by
      have hf2 := (holderOnWith_fderiv_fderiv_iff_iteratedFDeriv_two u).mpr hKu2
      refine HolderOnWith.of_dist_le fun x hx y hy => ?_
      rw [dist_eq_norm]
      have hentry : ∀ i j, ‖(Hmat x - Hmat y) i j‖ ≤ (Ku2 : ℝ) * dist x y ^ (α : ℝ) := by
        intro i j
        simp only [Matrix.sub_apply, Hmat, Matrix.of_apply]
        let ei : Ed := EuclideanSpace.single i 1
        let ej : Ed := EuclideanSpace.single j 1
        calc ‖fderiv ℝ (fderiv ℝ u) x ei ej - fderiv ℝ (fderiv ℝ u) y ei ej‖
            = ‖(fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y) ei ej‖ := by simp
          _ ≤ ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ * ‖ei‖ * ‖ej‖ :=
              ContinuousLinearMap.le_opNorm₂ _ _ _
          _ ≤ (Ku2 : ℝ) * dist x y ^ (α : ℝ) := by
              simp only [ei, ej, PiLp.norm_single, norm_one, mul_one]
              rw [← dist_eq_norm]
              exact hf2.dist_le hx hy
      have hbd := linfty_opNorm_le_of_entry_le (by positivity) hentry
      have hKH_coe : (KH : ℝ) = ((d : ℝ) + 1) * (Ku2 : ℝ) := by
        simp only [KH]; push_cast; rfl
      rw [hKH_coe, mul_assoc]
      exact hbd
    choose Ladj hLadj using fun i j =>
      exists_lipschitzOnWith_adjugate_entry (d := d) B i j
    set Ka : ℝ≥0 := (∑ i, ∑ j, Ladj i j) * KH
    let hseq : ℕ → ℝ := fun p => r / ((p : ℝ) + 2)
    have hh_pos : ∀ p, 0 < hseq p := fun p => by positivity
    have hh_lt : ∀ p, hseq p < r := fun p => div_lt_self hr (by linarith)
    let M_seg : ℕ → ℝ → Ed → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
      fun p t x => (1 - t) • Hmat x + t • Hmat (x + hseq p • EuclideanSpace.single k 1)
    let a_seq : ℕ → Ed → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
      fun p x => Matrix.of fun i j => ∫ t in (0 : ℝ)..1, (M_seg p t x).adjugate i j
    set lam_a : ℝ := lam₀ ^ (d + 1) / Lam₀
    set Lam_a : ℝ := Lam₀ ^ (d + 1) / lam₀
    have ha_ell_seq : ∀ p, PDE.UniformlyEllipticOn (ball x₀ (2 * r)) (a_seq p) lam_a Lam_a := by
      intro p
      rw [PDE.uniformlyEllipticOn_iff]
      refine ⟨div_pos (pow_pos hlam₀ _) (hlam₀.trans_le hlam₀_le),
        div_le_div₀ (pow_nonneg (hlam₀.trans_le hlam₀_le).le _)
          (pow_le_pow_left₀ hlam₀.le hlam₀_le _) hlam₀ hlam₀_le, fun {x} hx => ?_⟩
      have hx4 : x ∈ closedBall x₀ (4 * r) :=
        ball_subset_closedBall (ball_subset_ball (by linarith) hx)
      have hxh4 : x + hseq p • EuclideanSpace.single k 1 ∈ closedBall x₀ (4 * r) :=
        mem_closedBall_shift k hx (hh_pos p) (hh_lt p)
      exact adjugate_segment_elliptic hlam₀ hlam₀_le (hH_symm x (h4r_sub hx4))
        (hH_symm _ (h4r_sub hxh4)) (hH_bounds x hx4) (hH_bounds _ hxh4)
    have ha_hol_seq :
        ∀ p i j, HolderOnWith Ka α (fun x => a_seq p x i j) (ball x₀ (2 * r)) := by
      intro p i j
      refine holderOnWith_intervalIntegral_on (s := ball x₀ (2 * r))
        (q := fun t x => (M_seg p t x).adjugate i j)
        (fun x _ => (continuous_adjugate_segment_entry _ _ i j).intervalIntegrable 0 1)
        fun t ht => ?_
      have hM_in :
          ∀ x ∈ ball x₀ (2 * r), M_seg p t x ∈ closedBall 0 B := fun x hx => by
        rw [mem_closedBall_zero_iff]
        have h1 := hHmat_norm x (ball_subset_closedBall (ball_subset_ball (by linarith) hx))
        have h2 := hHmat_norm _ (mem_closedBall_shift k hx (hh_pos p) (hh_lt p))
        let xh := x + hseq p • EuclideanSpace.single k 1
        calc ‖M_seg p t x‖
            ≤ ‖(1 - t) • Hmat x‖ + ‖t • Hmat xh‖ := norm_add_le _ _
          _ = (1 - t) * ‖Hmat x‖ + t * ‖Hmat xh‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2),
                Real.norm_of_nonneg ht.1]
          _ ≤ (1 - t) * B + t * B := by
              have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2; nlinarith [ht.1]
          _ = B := by ring
      have hM_hol : HolderOnWith KH α (M_seg p t) (ball x₀ (2 * r)) := by
        refine HolderOnWith.of_dist_le fun x hx y hy => ?_
        have hx4 : x ∈ closedBall x₀ (4 * r) :=
          ball_subset_closedBall (ball_subset_ball (by linarith) hx)
        have hy4 : y ∈ closedBall x₀ (4 * r) :=
          ball_subset_closedBall (ball_subset_ball (by linarith) hy)
        rw [dist_eq_norm, show M_seg p t x - M_seg p t y =
          (1 - t) • (Hmat x - Hmat y) + t • (Hmat (x + hseq p • EuclideanSpace.single k 1) -
            Hmat (y + hseq p • EuclideanSpace.single k 1)) by simp only [M_seg]; module]
        have hd1 := hHmat_hol.dist_le hx4 hy4
        have hd2 := hHmat_hol.dist_le (mem_closedBall_shift k hx (hh_pos p) (hh_lt p))
          (mem_closedBall_shift k hy (hh_pos p) (hh_lt p))
        rw [dist_add_right] at hd2
        rw [dist_eq_norm] at hd1 hd2
        calc _ ≤ (1 - t) * ‖Hmat x - Hmat y‖ +
                t * ‖Hmat (x + hseq p • EuclideanSpace.single k 1) -
                  Hmat (y + hseq p • EuclideanSpace.single k 1)‖ :=
              (norm_add_le _ _).trans_eq (by
                rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2),
                  Real.norm_of_nonneg ht.1])
          _ ≤ (1 - t) * ((KH : ℝ) * dist x y ^ (α : ℝ)) +
                t * ((KH : ℝ) * dist x y ^ (α : ℝ)) := by
              have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2; nlinarith [ht.1]
          _ = (KH : ℝ) * dist x y ^ (α : ℝ) := by ring
      refine HolderOnWith.of_dist_le fun x hx y hy => ?_
      have hLle : (Ladj i j : ℝ) ≤ (∑ a, ∑ b, Ladj a b : ℝ≥0) := by
        exact_mod_cast (Finset.single_le_sum (f := fun b => Ladj i b) (fun _ _ => zero_le)
          (Finset.mem_univ j)).trans
          (Finset.single_le_sum (f := fun a => ∑ b, Ladj a b) (fun _ _ => zero_le)
            (Finset.mem_univ i))
      have hlip : dist ((M_seg p t x).adjugate i j) ((M_seg p t y).adjugate i j) ≤
          (Ladj i j : ℝ) * dist (M_seg p t x) (M_seg p t y) := by
        simpa using (hLadj i j).holderOnWith.dist_le (hM_in x hx) (hM_in y hy)
      calc dist ((M_seg p t x).adjugate i j) ((M_seg p t y).adjugate i j)
          ≤ (Ladj i j : ℝ) * dist (M_seg p t x) (M_seg p t y) := hlip
        _ ≤ (Ladj i j : ℝ) * ((KH : ℝ) * dist x y ^ (α : ℝ)) :=
            mul_le_mul_of_nonneg_left (hM_hol.dist_le hx hy) (NNReal.coe_nonneg _)
        _ ≤ (Ka : ℝ) * dist x y ^ (α : ℝ) := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hLle (NNReal.coe_nonneg _)) (by positivity)
    have hrhs_hol : ∀ p, HolderOnWith KdG α (fun x =>
        ∑ i, ∑ j, a_seq p x i j •
          fderiv ℝ (fderiv ℝ (diffQuot u k (r / ((p : ℝ) + 2)))) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) (ball x₀ (2 * r)) := by
      intro p
      have heq : EqOn (diffQuot G k (hseq p))
          (fun x => ∑ i, ∑ j, a_seq p x i j •
            fderiv ℝ (fderiv ℝ (diffQuot u k (hseq p))) x
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) (ball x₀ (2 * r)) := by
        intro x hx
        have hx4 : x ∈ closedBall x₀ (4 * r) :=
          ball_subset_closedBall (ball_subset_ball (by linarith) hx)
        have hxh4 : x + hseq p • EuclideanSpace.single k 1 ∈ closedBall x₀ (4 * r) :=
          mem_closedBall_shift k hx (hh_pos p) (hh_lt p)
        rw [diffQuot_apply, ← hH_det _ (h4r_sub hxh4), ← hH_det x (h4r_sub hx4),
          adjugate_segment_det_sub (hH_symm x (h4r_sub hx4)) (hH_symm _ (h4r_sub hxh4)),
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hfd2 := PaperLib.Geometry.AffineDifferentialGeometry.fderiv_fderiv_diffQuot
          hΩ hu2 (h4r_sub hx4) (h4r_sub hxh4)
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
        simp only [smul_eq_mul, a_seq, M_seg, Matrix.of_apply, hfd2, Hmat]
        ring
      have hsub_ball : closedBall x₀ (2 * r + |hseq p|) ⊆ closedBall x₀ (4 * r) :=
        closedBall_subset_closedBall (by rw [abs_of_pos (hh_pos p)]; linarith [hh_lt p])
      exact holderOnWith_congr (holderOnWith_diffQuot hΩ (hh_pos p).ne' hG1
        (hsub_ball.trans h4r_sub)
        ((holderOnWith_iteratedFDeriv_zero_iff.mp hKdG).mono hsub_ball)) heq
    obtain ⟨hcd2, H_lim, hH_lim⟩ := diffQuot_boost_from_schauder hα hα1 hΩ hr hu h4r_sub
      ha_ell_seq ha_hol_seq hrhs_hol
    have hsub_half : ball x₀ (r / 2) ⊆ Ω :=
      (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))).trans h4r_sub
    exact ⟨r, hr, hsub_half, hcd2, H_lim, hH_lim⟩
  refine isLocHolderContDiff_iff.mpr ⟨fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨r, hr, -, hcd2, -⟩ := hloc x hx
    exact (hcd2.contDiffAt (ball_mem_nhds x (half_pos hr))).contDiffWithinAt
  · obtain ⟨r, hr, hsub, -, H, hH⟩ := hloc x hx
    exact ⟨r / 4, by positivity, (closedBall_subset_ball (by linarith)).trans hsub, H, hH⟩

private lemma mongeAmpere_boost_succ
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) {Ω : Set Ed} (hΩ : IsOpen Ω)
    {u G : Ed → ℝ} {k : ℕ}
    (hu : IsLocHolderContDiff α (k + 3) u Ω) (hG : IsLocHolderContDiff α (k + 2) G Ω)
    (hpd : ∀ x ∈ Ω, ∀ v : Ed, v ≠ 0 → 0 < ⟪fderiv ℝ (∇ u) x v, v⟫)
    (hpde : ∀ x ∈ Ω, (fderiv ℝ (∇ u) x).det = G x) :
    IsLocHolderContDiff α (k + 4) u Ω := by
  let b := EuclideanSpace.basisFun (Fin (d + 1)) ℝ
  let A : Ed → Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
    fun x => LinearMap.toMatrix b.toBasis b.toBasis (fderiv ℝ (∇ u) x).toLinearMap
  have huk3 : ContDiffOn ℝ (k + 3 : ℕ) u Ω := (isLocHolderContDiff_iff.mp hu).1
  have hu2 : ContDiffOn ℝ 2 u Ω := huk3.of_le (by exact_mod_cast (by omega : 2 ≤ k + 3))
  have hu3 : ContDiffOn ℝ 3 u Ω := huk3.of_le (by exact_mod_cast (by omega : 3 ≤ k + 3))
  have hA_entry : ∀ x ∈ Ω, ∀ i j,
      A x i j =
        fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) :=
    fun x hx i j => by
      have hux : ContDiffAt ℝ 2 u x := hu2.contDiffAt (hΩ.mem_nhds hx)
      have hMat : A x i j =
          LinearMap.toMatrix b.toBasis b.toBasis (hessianOperator u x).toLinearMap i j := by
        simp only [A, fderiv_gradient]
      rw [hMat, b.toMatrix_hessianOperator_apply]
      simpa [b, EuclideanSpace.basisFun_apply] using (hux.isSymmSndFDerivAt (by norm_num) _ _).symm
  have hA_herm : ∀ x ∈ Ω, (A x).IsHermitian := fun x hx => by
    ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, hA_entry x hx]
    exact (hu2.contDiffAt (hΩ.mem_nhds hx)).isSymmSndFDerivAt (by norm_num) _ _
  have hA_quad :
      ∀ x ∈ Ω, ∀ ξ : Ed, (A x).toQuadraticForm' ξ = ⟪fderiv ℝ (∇ u) x ξ, ξ⟫ :=
    fun x hx ξ => by
      rw [Matrix.toQuadraticForm'_apply, fderiv_gradient, inner_hessianOperator_left]
      conv_rhs => rw [eq_sum_smul_single ξ]
      simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
        smul_eq_mul, dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        change ξ i * (A x i j * ξ j) =
          ξ i * (ξ j * fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single j 1) (EuclideanSpace.single i 1))
        rw [hA_entry x hx i j,
          (hu2.contDiffAt (hΩ.mem_nhds hx)).isSymmSndFDerivAt (by norm_num) _ _]
        ring
  have hA_det_pos : ∀ x ∈ Ω, 0 < (A x).det := fun x hx => by
    have hAh := hA_herm x hx
    rw [hAh.det_eq_prod_eigenvalues]
    refine Finset.prod_pos fun i _ => ?_
    have hvi : hAh.eigenvectorBasis i ≠ 0 := fun h0 => by
      have h1 := hAh.eigenvectorBasis.orthonormal.1 i; simp [h0] at h1
    have hpos := hpd x hx (hAh.eigenvectorBasis i) hvi
    rw [← hA_quad x hx, Matrix.toQuadraticForm'_apply, hAh.mulVec_eigenvectorBasis i,
      dotProduct_smul, smul_eq_mul] at hpos
    have hdot : (hAh.eigenvectorBasis i : Fin (d + 1) → ℝ) ⬝ᵥ
        (hAh.eigenvectorBasis i : Fin (d + 1) → ℝ) = 1 := by
      have h1 : ⟪hAh.eigenvectorBasis i, hAh.eigenvectorBasis i⟫ = 1 := by
        rw [real_inner_self_eq_norm_sq, hAh.eigenvectorBasis.orthonormal.1 i, one_pow]
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h1
      exact h1
    simpa [hdot] using hpos
  have hG_pos : ∀ x ∈ Ω, 0 < G x := fun x hx => by
    rw [← hpde x hx, ContinuousLinearMap.det, ← LinearMap.det_toMatrix b.toBasis]
    exact hA_det_pos x hx
  have hA_reg : ∀ i j, IsLocHolderContDiff α (k + 1) (fun x => A x i j) Ω := fun i j =>
    isLocHolderContDiff_congr hΩ (fun x hx => (hA_entry x hx i j).symm)
      (isLocHolderContDiff_comp_clm
        (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)) hΩ
        (isLocHolderContDiff_fderiv_apply hΩ (isLocHolderContDiff_fderiv hΩ hu) _))
  have ha_reg : ∀ i j, IsLocHolderContDiff α (k + 1) (fun x => (A x)⁻¹ i j) Ω := fun i j =>
    isLocHolderContDiff_matrix_inv hα1.le hΩ hA_reg (fun x hx => (hA_det_pos x hx).ne') i j
  have ha_ell : ∀ x ∈ Ω, ∃ lam > 0, ∀ ξ : Ed,
      lam * ‖ξ‖ ^ 2 ≤ ((A x)⁻¹).toQuadraticForm' ξ := by
    intro x hx
    obtain ⟨lam₀, Lam₀, hlam₀, hlam₀_le, hqb⟩ := hessian_quad_bounds_on_compact hΩ
      hu2 hpd isCompact_singleton (singleton_nonempty x) (singleton_subset_iff.mpr hx)
    have hadj := (adjugate_elliptic_of_isHermitian hlam₀ hlam₀_le (hA_herm x hx)
      (fun ξ => by rw [hA_quad x hx ξ]; exact (hqb x rfl ξ).1)
      (fun ξ => by rw [hA_quad x hx ξ]; exact (hqb x rfl ξ).2)).1
    refine ⟨(A x).det⁻¹ * (lam₀ ^ (d + 1) / Lam₀),
      mul_pos (inv_pos.mpr (hA_det_pos x hx))
        (div_pos (pow_pos hlam₀ _) (hlam₀.trans_le hlam₀_le)), fun ξ => ?_⟩
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.toQuadraticForm'_apply, Matrix.smul_mulVec,
      dotProduct_smul, smul_eq_mul, ← Matrix.toQuadraticForm'_apply, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hadj ξ) (inv_pos.mpr (hA_det_pos x hx)).le
  refine isLocHolderContDiff_succ_of_forall_single hα1.le hΩ
    (hu2.of_le (by norm_num)) fun l => ?_
  have hw_pde : ∀ x ∈ Ω, ∑ i, ∑ j, (A x)⁻¹ i j •
      fderiv ℝ (fderiv ℝ (fun y => fderiv ℝ u y (EuclideanSpace.single l 1))) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      fderiv ℝ G x (EuclideanSpace.single l 1) * (G x)⁻¹ := fun x hx => by
    simpa only [A, b, EuclideanSpace.basisFun_apply, div_eq_mul_inv] using
      b.sum_inv_hessian_directional_eq (hu3.contDiffAt (hΩ.mem_nhds hx))
        (Filter.eventually_of_mem (hΩ.mem_nhds hx) hpde) (EuclideanSpace.single l 1)
  exact isLocHolderContDiff_of_sum_smul_fderiv_fderiv_eq hα hα1 hΩ ha_ell (k + 1) ha_reg
    (isLocHolderContDiff_mul hα1.le hΩ (isLocHolderContDiff_fderiv_apply hΩ hG _)
      (isLocHolderContDiff_inv hα1.le hΩ
        (isLocHolderContDiff_of_le hα1.le (Nat.le_succ (k + 1)) hΩ hG)
        fun x hx => (hG_pos x hx).ne'))
    (isLocHolderContDiff_fderiv_apply hΩ
      (isLocHolderContDiff_of_le hα1.le (by omega : 3 ≤ k + 3) hΩ hu) _)
    hw_pde

/-- **Interior `C^∞` bootstrap for power-type Monge–Ampère equations**
`det (D² u x) = A x * (u x) ^ r` with smooth `A` and positive `u`. -/
theorem contDiffOn_infty_of_mongeAmpere_rpow {n : ℕ} (hn : 1 ≤ n)
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {u A : EuclideanSpace ℝ (Fin n) → ℝ} {r : ℝ}
    (hu : ContDiffOn ℝ 2 u Ω)
    (hu_hol : ∀ x ∈ Ω, ∃ ρ > 0, Metric.closedBall x ρ ⊆ Ω ∧
      ∃ K : ℝ≥0, HolderOnWith K α (iteratedFDeriv ℝ 2 u) (Metric.closedBall x ρ))
    (hu_pos : ∀ x ∈ Ω, 0 < u x)
    (hpd : ∀ x ∈ Ω, ∀ v : EuclideanSpace ℝ (Fin n), v ≠ 0 → 0 < ⟪fderiv ℝ (∇ u) x v, v⟫)
    (hA : ContDiff ℝ ∞ A)
    (hpde : ∀ x ∈ Ω, (fderiv ℝ (∇ u) x).det = A x * (u x) ^ r) :
    ContDiffOn ℝ ∞ u Ω := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  let G : EuclideanSpace ℝ (Fin (d + 1)) → ℝ := fun x => A x * (u x) ^ r
  have hG_of_u : ∀ k : ℕ, IsLocHolderContDiff α (k + 2) u Ω →
      IsLocHolderContDiff α (k + 1) G Ω := fun k huk =>
    isLocHolderContDiff_mul hα1.le hΩ
      (isLocHolderContDiff_of_contDiffOn_infty hα1.le (k + 1) hΩ hA.contDiffOn)
      (isLocHolderContDiff_rpow_pos hα1.le hΩ hu_pos (k + 1) r
        (isLocHolderContDiff_of_le hα1.le (Nat.le_succ (k + 1)) hΩ huk))
  have hall : ∀ k : ℕ, IsLocHolderContDiff α (k + 2) u Ω := by
    intro k
    induction k with
    | zero => exact isLocHolderContDiff_iff.mpr ⟨hu, hu_hol⟩
    | succ k ih =>
      cases k with
      | zero => exact mongeAmpere_boost_two_to_three hα hα1 hΩ ih (hG_of_u 0 ih) hpd hpde
      | succ k => exact mongeAmpere_boost_succ hα hα1 hΩ ih (hG_of_u (k + 1) ih) hpd hpde
  rw [contDiffOn_infty]
  exact fun k => (isLocHolderContDiff_iff.mp (hall k)).1.of_le
    (by exact_mod_cast Nat.le_add_right k 2)

end SmoothBootstrap

/-! ### Section 2: Smoothness of Gnomonic Support Functions & Global Spherical Patching -/

section GlobalSmoothness

/-- **Gnomonic `C^∞` regularity for isotropic `L_p` Minkowski solutions** (uniform for all `1 ≤ m`):
for every orthogonal map `Q`, `u_{L,Q} = gnomonicSupportFn L Q` is `C^∞` on `E m`, has strictly
positive-definite Hessian everywhere, and solves
`det (D² u_{L,Q} y) = c * (1 + ‖y‖²)^{-(m+1+p)/2} * u_{L,Q}(y)^{p-1}`. -/
theorem contDiff_infty_gnomonicSupportFn_lp {m : ℕ} (hm : 1 ≤ m)
    {L : ConvexBody (E (m + 1))} (hL : HasOriginInInterior L)
    {f_L : PosContSphere (m + 1)} {p c : ℝ} (hc : 0 < c)
    (hfL : (mixedVolumeContext (by omega : 2 ≤ m + 1)).HasCurvatureFn L f_L)
    (hsol : ∀ u : Sphere (m + 1), (supportOnSphere L u) ^ (1 - p) * f_L u = c)
    (Q : E (m + 1) ≃ₗᵢ[ℝ] E (m + 1)) :
    let u := gnomonicSupportFn L Q
    ContDiff ℝ ∞ u ∧
    (∀ y : E m, ∀ v : E m, v ≠ 0 → 0 < ⟪fderiv ℝ (∇ u) y v, v⟫) ∧
    (∀ y : E m, (fderiv ℝ (∇ u) y).det =
      c * (1 + ‖y‖ ^ 2) ^ (-(((m : ℝ) + 1 + p) / 2)) * (u y) ^ (p - 1)) := by
  intro u
  have hu_conv : ConvexOn ℝ Set.univ u := convexOn_gnomonicSupportFn L Q
  have hu_cd1 : ContDiff ℝ 1 u := contDiff_one_gnomonicSupportFn hm hL hfL Q
  have hu_pos : ∀ y : E m, 0 < u y := gnomonicSupportFn_pos_of_hasOriginInInterior hL Q
  obtain ⟨L_g, hLg_pos, hu_lip⟩ := exists_global_lipschitz_grad_gnomonicSupportFn hm hL hc hfL hsol Q
  let A : E m → ℝ := fun y => c * (1 + ‖y‖ ^ 2) ^ (-(((m : ℝ) + 1 + p) / 2))
  let g : E m → ℝ := fun y => A y * (u y) ^ (p - 1)
  have hA_cd : ContDiff ℝ ∞ A :=
    contDiff_const.mul (ContDiff.rpow_const_of_ne (contDiff_const.add (contDiff_norm_sq ℝ))
      fun y => (by positivity : (0 : ℝ) < 1 + ‖y‖ ^ 2).ne')
  have hg_pos : ∀ y ∈ (Set.univ : Set (E m)), 0 < g y := fun y _ =>
    mul_pos (mul_pos hc (Real.rpow_pos_of_pos (by positivity) _))
      (Real.rpow_pos_of_pos (hu_pos y) _)
  have hg_cd1 : ContDiff ℝ 1 g :=
    (hA_cd.of_le (by simp)).mul (hu_cd1.rpow_const_of_ne fun y => (hu_pos y).ne')
  have hg_locLip : ∀ x ∈ (Set.univ : Set (E m)), ∃ r > 0, Metric.closedBall x r ⊆ Set.univ ∧
      ∃ Kf : ℝ≥0, LipschitzOnWith Kf g (Metric.closedBall x r) := fun x _ => by
    obtain ⟨M, hM⟩ := (isCompact_closedBall x 1).exists_bound_of_continuousOn
      (hg_cd1.continuous_fderiv one_ne_zero).continuousOn
    refine ⟨1, one_pos, subset_univ _, (max 0 M).toNNReal,
      (convex_closedBall x 1).lipschitzOnWith_of_nnNorm_fderiv_le (𝕜 := ℝ)
        (fun y _ => hg_cd1.differentiable one_ne_zero y) fun y hy => ?_⟩
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (le_max_left _ _)]
    exact (hM y hy).trans (le_max_right _ _)
  have hMA : TauCeti.mongeAmpereMeasure (volume : Measure (E m)) (fun y => (u y : EReal)) =
      (volume : Measure (E m)).withDensity (fun y => ENNReal.ofReal (g y)) := by
    simpa [u, g, A] using mongeAmpereMeasure_gnomonicSupportFn_lp hm hL hfL hsol Q
  obtain ⟨α, hα0, hα1, hu_cd2, hu_hol, hpd, hdet⟩ :=
    PaperLib.MongeAmpere.contDiffOn_two_holder_of_c11_mongeAmpere hm isOpen_univ hLg_pos
      hu_conv hu_cd1 hu_lip hg_pos hg_locLip hMA
  have hu_cd_inf : ContDiffOn ℝ ∞ u Set.univ :=
    contDiffOn_infty_of_mongeAmpere_rpow hm hα0 hα1 isOpen_univ hu_cd2 hu_hol
      (fun y _ => hu_pos y) hpd hA_cd hdet
  exact ⟨contDiffOn_univ.mp hu_cd_inf, fun y => hpd y (mem_univ y), fun y => hdet y (mem_univ y)⟩

/-- **Global `C^∞_+` smoothness and Gauss curvature formula for isotropic `L_p` Minkowski solutions**:
for every `2 ≤ n`, `p : ℝ`, `0 < c`, and `L ∈ 𝒦_o` solving `h_L^{1-p} f_L = c` in the Aleksandrov
sense, `L` is smooth and strictly convex (`L.IsSmoothStrictlyConvex`), and its classical Gauss
curvature satisfies `L.gaussCurvature x = c⁻¹ * L.innerSupportFun x.1 ^ (1 - p)` at every
`x ∈ 𝕊^{n-1}`. -/
theorem isSmoothStrictlyConvex_and_gaussCurvature_of_lp_minkowski {n : ℕ} (hn2 : 2 ≤ n)
    {L : ConvexBody (E n)} (hL : HasOriginInInterior L)
    {f_L : PosContSphere n} {p c : ℝ} (hc : 0 < c)
    (hfL : (mixedVolumeContext hn2).HasCurvatureFn L f_L)
    (hsol : ∀ u : Sphere n, (supportOnSphere L u) ^ (1 - p) * f_L u = c) :
    L.IsSmoothStrictlyConvex ∧
    ∀ x : Sphere n, L.gaussCurvature x = c⁻¹ * (L.innerSupportFun x.1) ^ (1 - p) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  -- Helper: on the open half-space `U_Q = {w | 0 < (Q⁻¹ w)_last}`, `h_L` is a smooth expression
  -- of `gnomonicSupportFn L Q`.
  have hchart_formula : ∀ (Q : E (m + 1) ≃ₗᵢ[ℝ] E (m + 1)) (w : E (m + 1)),
      0 < (Q.symm w) (Fin.last m) →
      L.innerSupportFun w =
        (Q.symm w) (Fin.last m) *
          gnomonicSupportFn L Q (((Q.symm w) (Fin.last m))⁻¹ • gnomonicProj m (Q.symm w)) := by
    intro Q w hw
    set t : ℝ := (Q.symm w) (Fin.last m)
    set y : E m := t⁻¹ • gnomonicProj m (Q.symm w)
    have hlift : t • Q (gnomonicLift y) = w := by
      rw [← map_smul]
      apply Q.symm.injective
      rw [Q.symm_apply_apply]
      ext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [gnomonicLift, t]
      · simp [gnomonicLift, y, gnomonicProj, Fin.init, mul_inv_cancel_left₀ hw.ne']
    conv_lhs => rw [← hlift]
    rw [L.innerSupportFun_smul_of_nonneg _ hw.le, gnomonicSupportFn, supportFn_eq_innerSupportFun]
  -- 1. `ContDiffOn ℝ ∞ L.innerSupportFun {0}ᶜ`.
  have hh_cd_inf : ContDiffOn ℝ ∞ L.innerSupportFun ({0}ᶜ : Set (E (m + 1))) := by
    intro z hz
    have hz_ne : z ≠ 0 := hz
    have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
    set e : E (m + 1) := ‖z‖⁻¹ • z
    have he_norm : ‖e‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hzn.le), inv_mul_cancel₀ hzn.ne']
    obtain ⟨Q, hQ⟩ := exists_orth_map_northPole he_norm
    obtain ⟨hu_cd, _, _⟩ := contDiff_infty_gnomonicSupportFn_lp hm hL hc hfL hsol Q
    let UQ : Set (E (m + 1)) := {w | 0 < (Q.symm w) (Fin.last m)}
    have hUQ_open : IsOpen UQ :=
      isOpen_lt continuous_const ((PiLp.continuous_apply 2 _ (Fin.last m)).comp Q.symm.continuous)
    have hz_UQ : z ∈ UQ := by
      change 0 < (Q.symm z) (Fin.last m)
      have hQz : Q.symm z = ‖z‖ • northPoleVec m := by
        apply Q.injective; rw [Q.apply_symm_apply, map_smul, hQ]
        dsimp only [e]; rw [smul_smul, mul_inv_cancel₀ hzn.ne', one_smul]
      rw [hQz]; simp [hzn]
    let coord : E (m + 1) →L[ℝ] ℝ := EuclideanSpace.proj (Fin.last m) |>.comp Q.symm.toContinuousLinearMap
    let proj : E (m + 1) →L[ℝ] E m := (gnomonicProj m).toContinuousLinearMap.comp Q.symm.toContinuousLinearMap
    have hcoord_ne : ∀ w ∈ UQ, coord w ≠ 0 := fun w hw => ne_of_gt hw
    have hF_cd : ContDiffOn ℝ ∞
        (fun w => coord w * gnomonicSupportFn L Q ((coord w)⁻¹ • proj w)) UQ := by
      have hinv : ContDiffOn ℝ ∞ (fun w => (coord w)⁻¹) UQ :=
        coord.contDiff.contDiffOn.inv hcoord_ne
      have harg : ContDiffOn ℝ ∞ (fun w => (coord w)⁻¹ • proj w) UQ :=
        hinv.smul proj.contDiff.contDiffOn
      exact coord.contDiff.contDiffOn.mul (hu_cd.comp_contDiffOn harg)
    have hcongr : L.innerSupportFun =ᶠ[𝓝 z]
        fun w => coord w * gnomonicSupportFn L Q ((coord w)⁻¹ • proj w) := by
      filter_upwards [hUQ_open.mem_nhds hz_UQ] with w hw
      exact hchart_formula Q w hw
    exact ((hF_cd.contDiffAt (hUQ_open.mem_nhds hz_UQ)).congr_of_eventuallyEq hcongr).contDiffWithinAt
  have hh_cd2 : ContDiffOn ℝ 2 L.innerSupportFun ({0}ᶜ : Set (E (m + 1))) :=
    hh_cd_inf.of_le (by simp)
  -- 2. For every `x ∈ Sphere (m + 1)`, relate `D² u_{L,Q}(0)` to `D² h_L(x)` on `(ℝ ∙ x)ᗮ`.
  have hpoint : ∀ x : Sphere (m + 1),
      (∀ v : (ℝ ∙ x.1)ᗮ, v ≠ 0 → 0 < ⟪fderiv ℝ (∇ L.innerSupportFun) x.1 v.1, v.1⟫) ∧
      L.gaussCurvature x = c⁻¹ * (L.innerSupportFun x.1) ^ (1 - p) := by
    intro x
    obtain ⟨Q, hQ⟩ := exists_orth_map_northPole (mem_sphere_zero_iff_norm.mp x.2)
    obtain ⟨hu_cd, hu_pd, hu_det⟩ := contDiff_infty_gnomonicSupportFn_lp hm hL hc hfL hsol Q
    let u := gnomonicSupportFn L Q
    have hu_eq : u = fun y => L.innerSupportFun (Q (gnomonicLift y)) := funext fun y => by
      dsimp only [u, gnomonicSupportFn]; exact supportFn_eq_innerSupportFun L _
    have hQlift0 : Q (gnomonicLift (0 : E m)) = x.1 := by
      rw [gnomonicLift, map_zero, zero_add, hQ]
    have hQlift_ne : ∀ y : E m, Q (gnomonicLift y) ≠ 0 := fun y => by
      intro h0; exact gnomonicLift_ne_zero y (by simpa using congrArg Q.symm h0)
    -- `∇ u y = gnomonicProj m (Q.symm (∇ h_L (Q (gnomonicLift y))))`.
    have hgrad_u : ∇ u = fun y => gnomonicProj m (Q.symm (∇ L.innerSupportFun (Q (gnomonicLift y)))) := by
      funext y
      have hdiff_h : DifferentiableAt ℝ L.innerSupportFun (Q (gnomonicLift y)) :=
        (hh_cd2.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds (hQlift_ne y))).differentiableAt (by norm_num)
      have hfd_u : HasFDerivAt u
          ((fderiv ℝ L.innerSupportFun (Q (gnomonicLift y))).comp
            (Q.toContinuousLinearMap.comp (gnomonicEmbed m).toContinuousLinearMap)) y := by
        rw [hu_eq]
        exact hdiff_h.hasFDerivAt.comp y
          (Q.toContinuousLinearMap.hasFDerivAt.comp y (hasFDerivAt_gnomonicLift y))
      have hgr_at : HasGradientAt u
          (gnomonicProj m (Q.symm (∇ L.innerSupportFun (Q (gnomonicLift y))))) y := by
        rw [hasGradientAt_iff_hasFDerivAt]
        convert hfd_u using 1
        ext v
        simp only [toDual_apply_apply, ContinuousLinearMap.comp_apply,
          LinearIsometry.coe_toContinuousLinearMap,
          ← inner_gnomonicEmbed_right]
        rw [← Q.inner_map_map, Q.apply_symm_apply]
        have hgh := hdiff_h.hasGradientAt.hasFDerivAt.fderiv
        rw [hgh]; rfl
      exact hgr_at.gradient
    -- Differentiate `∇ u` at `y = 0`.
    have hgrad_h_diff : DifferentiableAt ℝ (∇ L.innerSupportFun) x.1 := by
      have h1 : ContDiffOn ℝ 1 (∇ L.innerSupportFun) ({0}ᶜ : Set (E (m + 1))) :=
        (toDual ℝ (E (m + 1))).symm.contDiff.comp_contDiffOn
          (hh_cd2.fderiv_of_isOpen isClosed_singleton.isOpen_compl le_rfl)
      have hx_ne : x.1 ≠ 0 := fun h0 => by
        have := mem_sphere_zero_iff_norm.mp x.2; rw [h0, norm_zero] at this; norm_num at this
      exact (h1.contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hx_ne)).differentiableAt one_ne_zero
    have hfd_grad_u : fderiv ℝ (∇ u) 0 =
        (gnomonicProj m).toContinuousLinearMap.comp
          (Q.symm.toContinuousLinearMap.comp
            ((fderiv ℝ (∇ L.innerSupportFun) x.1).comp
              (Q.toContinuousLinearMap.comp (gnomonicEmbed m).toContinuousLinearMap))) := by
      rw [hgrad_u]
      have hgr0 : HasFDerivAt (∇ L.innerSupportFun) (fderiv ℝ (∇ L.innerSupportFun) x.1)
          (Q (gnomonicLift (0 : E m))) := by
        rw [hQlift0]; exact hgrad_h_diff.hasFDerivAt
      have h1 := ((gnomonicProj m).toContinuousLinearMap.hasFDerivAt.comp (0 : E m)
        (Q.symm.toContinuousLinearMap.hasFDerivAt.comp (0 : E m)
          (hgr0.comp (0 : E m)
            (Q.toContinuousLinearMap.hasFDerivAt.comp (0 : E m) (hasFDerivAt_gnomonicLift 0))))).fderiv
      exact h1
    -- Isometric equivalence `Φ : E m ≃ₗ[ℝ] (ℝ ∙ x.1)ᗮ` sending `y ↦ Q (gnomonicEmbed m y)`.
    have hmem_orth : ∀ y : E m, Q (gnomonicEmbed m y) ∈ (ℝ ∙ x.1)ᗮ := fun y => by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, ← hQ, Q.inner_map_map,
        real_inner_comm, inner_gnomonicEmbed_northPoleVec]
    have hproj_inv : ∀ v : (ℝ ∙ x.1)ᗮ, Q (gnomonicEmbed m (gnomonicProj m (Q.symm v.1))) = v.1 := fun v => by
      have hlast : (Q.symm v.1) (Fin.last m) = 0 := by
        set v0 : E (m + 1) := v.1
        have h1 : ⟪x.1, v0⟫ = 0 :=
          Submodule.mem_orthogonal_singleton_iff_inner_right.mp v.2
        rw [← hQ, ← Q.symm.inner_map_map, Q.symm_apply_apply, northPoleVec,
          EuclideanSpace.inner_single_left] at h1
        simpa using h1
      apply Q.symm.injective
      rw [Q.symm_apply_apply]
      ext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [hlast]
      · simp [gnomonicProj, Fin.init]
    let Φ : E m ≃ₗ[ℝ] (ℝ ∙ x.1)ᗮ :=
      { toFun := fun y => ⟨Q (gnomonicEmbed m y), hmem_orth y⟩
        invFun := fun v => gnomonicProj m (Q.symm v.1)
        map_add' := fun a b => by ext; simp
        map_smul' := fun r a => by ext; simp
        left_inv := fun y => by simp
        right_inv := fun v => Subtype.ext (hproj_inv v) }
    have hinner_eq : ∀ y₁ y₂ : E m,
        ⟪fderiv ℝ (∇ u) 0 y₁, y₂⟫ = ⟪fderiv ℝ (∇ L.innerSupportFun) x.1 (Φ y₁).1, (Φ y₂).1⟫ := by
      intro y₁ y₂
      rw [hfd_grad_u]
      simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
        LinearIsometry.coe_toContinuousLinearMap, ← inner_gnomonicEmbed_right]
      rw [← Q.inner_map_map]
      change ⟪Q (Q.symm (fderiv ℝ (∇ L.innerSupportFun) x.1 (Q (gnomonicEmbed m y₁)))),
        Q (gnomonicEmbed m y₂)⟫ = _
      rw [Q.apply_symm_apply]; rfl
    constructor
    · -- Positivity of tangential Hessian at `x`.
      intro v hv
      set y := Φ.symm v
      have hy_ne : y ≠ 0 := fun h0 => hv (by simpa [y] using congrArg Φ h0)
      have hΦy : (Φ y).1 = v.1 := congrArg Subtype.val (Φ.apply_symm_apply v)
      rw [← hΦy, ← hinner_eq y y]
      exact hu_pd 0 y hy_ne
    · -- Determinant equality `det (tangentialHessian h_L x) = det (fderiv (∇ u) 0)`.
      have hconj : (fderiv ℝ (∇ u) 0).toLinearMap =
          Φ.symm.toLinearMap.comp
            ((ConvexBody.tangentialHessian L.innerSupportFun x.1).comp Φ.toLinearMap) := by
        refine LinearMap.ext fun y => ?_
        apply ext_inner_right ℝ
        intro z
        rw [ContinuousLinearMap.coe_coe, hinner_eq y z]
        have htang := ConvexBody.inner_tangentialHessian_eq L.innerSupportFun x.1 (Φ y) (Φ z)
        rw [← htang]
        have hΦ_inner : ∀ a b : (ℝ ∙ x.1)ᗮ, ⟪a, b⟫ = ⟪Φ.symm a, Φ.symm b⟫ := fun a b => by
          have ha := hproj_inv a; have hb := hproj_inv b
          change ⟪a.1, b.1⟫ = ⟪gnomonicProj m (Q.symm a.1), gnomonicProj m (Q.symm b.1)⟫
          conv_lhs => rw [← ha, ← hb]
          rw [Q.inner_map_map, (gnomonicEmbed m).inner_map_map]
        rw [hΦ_inner, Φ.symm_apply_apply]
        rfl
      have hdet_eq : (fderiv ℝ (∇ u) 0).det =
          LinearMap.det (ConvexBody.tangentialHessian L.innerSupportFun x.1) := by
        change LinearMap.det (fderiv ℝ (∇ u) 0).toLinearMap = _
        rw [hconj]
        exact LinearMap.det_conj (ConvexBody.tangentialHessian L.innerSupportFun x.1) Φ.symm
      have hdet0 := hu_det 0
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
        Real.one_rpow, mul_one] at hdet0
      change (fderiv ℝ (∇ u) 0).det = c * (u 0) ^ (p - 1) at hdet0
      have hu0 : u 0 = L.innerSupportFun x.1 := by
        rw [hu_eq]; exact congrArg L.innerSupportFun hQlift0
      rw [hu0, hdet_eq] at hdet0
      rw [ConvexBody.gaussCurvature_def, hdet0, mul_inv]
      have hx_pos : 0 < L.innerSupportFun x.1 := by
        rw [← supportFn_eq_innerSupportFun]
        exact supportOnSphere_pos_of_hasOriginInInterior hL x
      rw [← Real.rpow_neg hx_pos.le, show -(p - 1) = 1 - p by ring]
  rw [ConvexBody.isSmoothStrictlyConvex_def, ConvexBody.isC2Plus_def]
  exact ⟨⟨hh_cd_inf, ⟨hh_cd2, fun x => (hpoint x).1⟩⟩, fun x => (hpoint x).2⟩

end GlobalSmoothness

end

end CurvatureImageIterations

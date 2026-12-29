module

public import CurvatureImageIterations.PDE.CaffarelliC11

@[expose] public section

/-!
# Global `C^{1,1}` Regularity of Gnomonic Support Functions for `L_p` Minkowski Solutions

Using Caffarelli's unit-ball affine renormalization theorem
(`exists_quad_upper_of_near_quadratic_mongeAmpere`) and the smooth uniformly convex inner
approximation (`exists_uniformlyConvex_inner_approx`) from `CaffarelliC11.lean`, this module
completes the `C^{1,1}` step of Caffarelli's regularity theory for solutions of the isotropic
`L_p` Minkowski equation `h_L^{1-p} f_L = c > 0` (`1 ≤ m`, `L ∈ 𝒦_o` in `ℝ^{m+1}`):

1. **Smooth zero-boundary unit-determinant Dirichlet solver**
   (`exists_smooth_unit_det_zero_bdry`): for any `IsUniformlyConvexDomainOfClass 5 D`, solves
   `det D² h = 1` in `D` with `h = 0` on `frontier D` and `h ∈ C^∞(D)`.
2. **Uniform interior `C²`/`C³` bounds for zero-boundary solutions**
   (`exists_unit_det_zero_bdry_interior_bounds`): universal Pogorelov + Calabi bounds near any
   deep point `z₀ ∈ D` with `h z₀ ≤ -(3/4) c_m`.
3. **Step 0 section normalization and quadratic upper bound**
   (`exists_quad_upper_of_small_section`): rescales a small section `ball 0 r_low ⊆ S ⊆ ball 0 δ_s`
   into the unit ball so `exists_quad_upper_of_near_quadratic_mongeAmpere` applies, producing a
   uniform quadratic upper bound `u y ≤ C_unif ‖y‖²` near `0`.
4. **Global `C^{1,1}` regularity** (`exists_global_lipschitz_grad_gnomonicSupportFn`):
   uniform local quadratic upper bounds on `closedBall 0 (1/2)` give local Lipschitz continuity of
   `∇ u_{L, Q}`, hence local Lipschitz continuity of the reverse Gauss map on `𝕊^m`, hence global
   Lipschitz continuity of `∇ u_{L, Q}` on all of `E m` by compactness of `𝕊^m`.
-/

open scoped RealInnerProductSpace Pointwise Topology ENNReal NNReal ContDiff Gradient Matrix
  Classical
open Set Metric Filter MeasureTheory InnerProductSpace

namespace CurvatureImageIterations

noncomputable section

/-! ### Section 1: Smooth Zero-Boundary Unit-Determinant Dirichlet Solver -/

section UnitDetSolver

variable {d : ℕ}

local notation "Ed" => EuclideanSpace ℝ (Fin (d + 1))

/-- For any bounded uniformly convex `C⁵` domain `D ⊆ ℝ^{d+1}`, there exists a smooth convex
function `h` on `D`, continuous on `closure D`, vanishing on `frontier D`, with strictly
positive-definite Hessian, `det (D² h) = 1` on `D`, `MA_{h|D} = volume.restrict D`, and
`h ≤ 0` on `D`. -/
private lemma exists_smooth_unit_det_zero_bdry {D : Set Ed}
    (hD : PaperLib.PDE.IsUniformlyConvexDomainOfClass 5 D) :
    ∃ h : Ed → ℝ,
      ContDiffOn ℝ ∞ h D ∧
      ContinuousOn h (closure D) ∧
      ConvexOn ℝ D h ∧
      (∀ z ∈ frontier D, h z = 0) ∧
      (∀ z ∈ D, ∀ v : Ed, v ≠ 0 → 0 < ⟪fderiv ℝ (∇ h) z v, v⟫) ∧
      (∀ z ∈ D, (fderiv ℝ (∇ h) z).det = 1) ∧
      TauCeti.mongeAmpereMeasure (volume : Measure Ed)
          (fun y => if y ∈ D then (h y : EReal) else ⊤) =
        (volume : Measure Ed).restrict D ∧
      (∀ z ∈ D, h z ≤ 0) := by
  let U : TopologicalSpace.Opens Ed := ⟨D, hD.isOpen⟩
  have hα0 : (0 : ℝ≥0) < 1 / 2 := by norm_num
  have hα1 : (1 / 2 : ℝ≥0) < 1 := by norm_num
  have hφ_bdd : ∀ j ≤ 5, ∀ x ∈ D, ‖iteratedFDeriv ℝ j (fun _ : Ed => (0 : ℝ)) x‖ ≤ (0 : ℝ) := by
    intro j _ x _
    cases j with
    | zero => simp
    | succ k => simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]
  have hg_bdd : ∀ i ≤ 2, ∃ C, ∀ x ∈ (U : Set Ed), ‖iteratedFDeriv ℝ i (fun _ : Ed => (1 : ℝ)) x‖ ≤ C := by
    intro i _
    cases i with
    | zero => exact ⟨1, fun _ _ => by simp⟩
    | succ j => exact ⟨0, fun _ _ => by simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j)]⟩
  have hg_hol : HolderOnWith 0 (1 / 2) (iteratedFDeriv ℝ 2 (fun _ : Ed => (1 : ℝ))) (U : Set Ed) := by
    intro x _ y _; simp [iteratedFDeriv_const_of_ne (by norm_num : (2 : ℕ) ≠ 0)]
  let g₁ : PaperLib.PDE.DomainCkHolderSpace 2 (1 / 2) U ℝ :=
    PaperLib.PDE.DomainCkHolderSpace.ofContDiffOn (k := 2) (U := U) hD.convex
      (fun _ : Ed => (1 : ℝ)) contDiffOn_const hg_bdd hα0 hg_hol
  have hg₁_apply : ∀ y : closure D, g₁ y = 1 := fun y =>
    PaperLib.PDE.DomainCkHolderSpace.ofContDiffOn_apply_closure (k := 2) (U := U)
      hD.convex (fun _ : Ed => (1 : ℝ)) continuousOn_const contDiffOn_const hg_bdd hα0 hg_hol y
  obtain ⟨W, ⟨hW_conv, hW_bdry, hW_det⟩, _⟩ :=
    TauCeti.PDE.existsUnique_mongeAmpere_dirichlet_c4alpha hD hα0 hα1 le_rfl
      continuousOn_const contDiffOn_const hφ_bdd g₁ one_pos
      (fun x hx => (hg₁_apply ⟨x, subset_closure hx⟩).ge)
  set h : Ed → ℝ := W.toAmbientFun
  have hh_cont : ContinuousOn h (closure D) := W.continuousOn_closure
  have hh_cd4 : ContDiffOn ℝ 4 h D := W.contDiffOn
  have hh_cd2 : ContDiffOn ℝ 2 h D := hh_cd4.of_le (by norm_num)
  have hh_det : ∀ z ∈ D, (fderiv ℝ (∇ h) z).det = 1 := fun z hz => by
    have h1 := hW_det z hz
    rwa [PaperLib.PDE.mongeAmpereDet_apply, hg₁_apply ⟨z, subset_closure hz⟩] at h1
  have hh_pd : ∀ z ∈ D, ∀ v : Ed, v ≠ 0 → 0 < ⟪fderiv ℝ (∇ h) z v, v⟫ := fun z hz v hv => by
    have hpsd := PaperLib.PDE.mongeAmpereHessian_posSemidef_of_convexOn hD.isOpen hW_conv hh_cd2 hz
    have hdet_ne : (PaperLib.PDE.mongeAmpereHessian h z).det ≠ 0 := by
      rw [PaperLib.PDE.det_mongeAmpereHessian, PaperLib.PDE.mongeAmpereDet_apply, hh_det z hz]
      exact one_ne_zero
    have hpd_mat := hpsd.posDef_iff_det_ne_zero.2 hdet_ne
    have hv' : (WithLp.ofLp v : Fin (d + 1) → ℝ) ≠ 0 := fun h0 => hv (by ext i; exact congrFun h0 i)
    have hq : 0 < star (WithLp.ofLp v) ⬝ᵥ (PaperLib.PDE.mongeAmpereHessian h z).mulVec (WithLp.ofLp v) :=
      (Matrix.posDef_iff_dotProduct_mulVec.mp hpd_mat).2 hv'
    have hquad_eq :
        star (WithLp.ofLp v) ⬝ᵥ (PaperLib.PDE.mongeAmpereHessian h z).mulVec (WithLp.ofLp v) =
          ⟪fderiv ℝ (∇ h) z v, v⟫ := by
      have hv_sum : v = ∑ i : Fin (d + 1), v i • EuclideanSpace.single i (1 : ℝ) := by
        ext j; simp [Pi.single_apply]
      rw [TauCeti.fderiv_gradient, TauCeti.inner_hessianOperator_left]
      conv_rhs => rw [hv_sum]
      simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
        smul_eq_mul, dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum,
        PaperLib.PDE.mongeAmpereHessian_apply]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      change v i * (fderiv ℝ (fderiv ℝ h) z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) * v j) =
        v i * (v j * fderiv ℝ (fderiv ℝ h) z (EuclideanSpace.single j 1) (EuclideanSpace.single i 1))
      rw [(hh_cd2.contDiffAt (hD.isOpen.mem_nhds hz)).isSymmSndFDerivAt (by norm_num) _ _]
      ring
    linarith
  have hh_hol2 : ∀ z ∈ D, ∃ ρ > 0, Metric.closedBall z ρ ⊆ D ∧
      ∃ K : ℝ≥0, HolderOnWith K (1 / 2) (iteratedFDeriv ℝ 2 h) (Metric.closedBall z ρ) := by
    intro z hz
    obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.1 hD.isOpen z hz
    refine ⟨ρ / 2, half_pos hρ, (Metric.closedBall_subset_ball (half_lt_self hρ)).trans hsub, ?_⟩
    have hlip : LipschitzOnWith ‖W‖₊ (iteratedFDeriv ℝ 2 h) (Metric.closedBall z (ρ / 2)) := by
      refine (convex_closedBall z (ρ / 2)).lipschitzOnWith_of_nnNorm_fderiv_le (𝕜 := ℝ)
        (fun y hy => ((hh_cd4.contDiffAt (hD.isOpen.mem_nhds
          (hsub (Metric.closedBall_subset_ball (half_lt_self hρ) hy)))).iteratedFDeriv_right
          (m := 1) (by norm_num)).differentiableAt one_ne_zero)
        (fun y hy => by
          rw [fderiv_iteratedFDeriv, Function.comp_apply, ← NNReal.coe_le_coe, coe_nnNorm,
            coe_nnNorm, (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 3 => Ed) ℝ).norm_map]
          exact W.norm_iteratedFDeriv_apply_le (i := 3) (by norm_num)
            (hsub (Metric.closedBall_subset_ball (half_lt_self hρ) hy)))
    refine ⟨‖W‖₊ * (Real.sqrt ρ).toNNReal, fun x hx y hy => ?_⟩
    have hdiam : edist x y ≤ ENNReal.ofReal ρ := by
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal <| (dist_triangle x z y).trans (by
        rw [dist_comm z y]; linarith [Metric.mem_closedBall.1 hx, Metric.mem_closedBall.1 hy])
    have hhalf_coe : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
    have h2 : edist x y = edist x y ^ (1 / 2 : ℝ) * edist x y ^ (1 / 2 : ℝ) := by
      rw [← ENNReal.rpow_add_of_nonneg (x := edist x y) (y := (1 / 2 : ℝ)) (z := (1 / 2 : ℝ))
        (by norm_num) (by norm_num)]
      norm_num
    have h3 : edist x y ^ (1 / 2 : ℝ) ≤ ((Real.sqrt ρ).toNNReal : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (Real.sqrt_nonneg _),
        Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg hρ.le (by norm_num)]
      exact ENNReal.rpow_le_rpow hdiam (by norm_num)
    calc edist (iteratedFDeriv ℝ 2 h x) (iteratedFDeriv ℝ 2 h y)
        ≤ ‖W‖₊ * edist x y := hlip hx hy
      _ = ‖W‖₊ * (edist x y ^ (1 / 2 : ℝ) * edist x y ^ (1 / 2 : ℝ)) := by rw [← h2]
      _ ≤ ‖W‖₊ * (edist x y ^ (1 / 2 : ℝ) * ((Real.sqrt ρ).toNNReal : ℝ≥0∞)) := by gcongr
      _ = (↑(‖W‖₊ * (Real.sqrt ρ).toNNReal) : ℝ≥0∞) * edist x y ^ ((1 / 2 : ℝ≥0) : ℝ) := by
          rw [hhalf_coe, ENNReal.coe_mul]; ring
  have hh_cd_inf : ContDiffOn ℝ ∞ h D :=
    PaperLib.MongeAmpere.contDiffOn_infty_of_mongeAmpere_exp_grad (Nat.succ_pos d) hα0 hα1
      hD.isOpen hh_cd2 hh_hol2 hh_pd (V := fun _ => 0) (W := fun _ => 0) contDiff_const contDiff_const
      (fun z hz => by rw [hh_det z hz]; simp)
  have hh_bdry : ∀ z ∈ frontier D, h z = 0 := fun z hz => by
    dsimp only [h]; rw [W.toAmbientFun_of_mem (frontier_subset_closure hz)]; exact hW_bdry z hz
  have hMA_h : TauCeti.mongeAmpereMeasure (volume : Measure Ed)
      (fun y => if y ∈ D then (h y : EReal) else ⊤) =
      (volume : Measure Ed).restrict D := by
    have hd1 : DifferentiableOn ℝ h D := hh_cd2.differentiableOn (by norm_num)
    have hd2 : DifferentiableOn ℝ (∇ h) D := fun z hz =>
      ((toDual ℝ Ed).symm.differentiableAt.comp z
        (((hh_cd2.contDiffAt (hD.isOpen.mem_nhds hz)).fderiv_right (m := 1)
          (by norm_num)).differentiableAt one_ne_zero)).differentiableWithinAt
    rw [TauCeti.mongeAmpereMeasure_ite_eq_withDensity_det volume hD.isOpen hW_conv hd1 hd2]
    have h1 : ((volume : Measure Ed).restrict D).withDensity
        (fun x => ENNReal.ofReal (fderiv ℝ (∇ h) x).det) =
        ((volume : Measure Ed).restrict D).withDensity (1 : Ed → ℝ≥0∞) :=
      withDensity_congr_ae <| (ae_restrict_mem hD.isOpen.measurableSet).mono fun z hz => by
        dsimp only; rw [hh_det z hz, ENNReal.ofReal_one]; rfl
    rw [h1, withDensity_one]
  have hh_nonpos : ∀ z ∈ D, h z ≤ 0 := fun z hz => by
    have hcomp := TauCeti.le_of_mongeAmpereMeasure_le_of_le_frontier (volume : Measure Ed)
      hD.isOpen hD.isBounded (convexOn_const 0 hD.convex) hW_conv continuousOn_const hh_cont
      (by
        rw [TauCeti.mongeAmpereMeasure_ite_const volume (0 : ℝ)]
        exact bot_le)
      (fun y hy => (hh_bdry y hy).le) hz
    exact hcomp
  exact ⟨h, hh_cd_inf, hh_cont, hW_conv, hh_bdry, hh_pd, hh_det, hMA_h, hh_nonpos⟩

end UnitDetSolver

/-! ### Section 2: Uniform Interior `C²`/`C³` Bounds for Zero-Boundary `det D² h = 1` -/

section ZeroBdryInteriorBounds

/-- Universal depth, boundary-distance, gradient, Pogorelov `C²`, and Calabi `C³` bounds for smooth
convex solutions `h` of `det D² h = 1` on any bounded open convex `D ⊆ ball 0 1` vanishing on
`frontier D`, near any point `z₀ ∈ D` with `h z₀ ≤ -(3/4) * c_m`. -/
private lemma exists_unit_det_zero_bdry_interior_bounds (d : ℕ) {c_m : ℝ} (hcm : 0 < c_m) :
    ∃ (C_h r_h lam_h Lam_h C₃_h : ℝ),
      0 < C_h ∧ 0 < r_h ∧ 0 < lam_h ∧ lam_h ≤ 1 ∧ 1 ≤ Lam_h ∧ 0 ≤ C₃_h ∧
      ∀ {D : Set (EuclideanSpace ℝ (Fin (d + 1)))} {h : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
        {z₀ : EuclideanSpace ℝ (Fin (d + 1))},
        IsOpen D → Convex ℝ D → D ⊆ Metric.ball 0 1 →
        ContDiffOn ℝ ∞ h D → ContinuousOn h (closure D) → ConvexOn ℝ D h →
        (∀ z ∈ frontier D, h z = 0) →
        (∀ z ∈ D, ∀ v : EuclideanSpace ℝ (Fin (d + 1)), v ≠ 0 → 0 < ⟪fderiv ℝ (∇ h) z v, v⟫) →
        (∀ z ∈ D, (fderiv ℝ (∇ h) z).det = 1) →
        TauCeti.mongeAmpereMeasure (volume : Measure (EuclideanSpace ℝ (Fin (d + 1))))
          (fun y => if y ∈ D then (h y : EReal) else ⊤) =
          (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).restrict D →
        (∀ z ∈ D, h z ≤ 0) →
        (∀ z ∈ D, -C_h ≤ h z) ∧
        (z₀ ∈ D → h z₀ ≤ -(3 / 4 : ℝ) * c_m →
          Metric.closedBall z₀ r_h ⊆ D ∧
          (∀ z ∈ Metric.ball z₀ r_h, ∀ ξ : EuclideanSpace ℝ (Fin (d + 1)),
            lam_h * ‖ξ‖ ^ 2 ≤ ⟪fderiv ℝ (∇ h) z ξ, ξ⟫ ∧
            ⟪fderiv ℝ (∇ h) z ξ, ξ⟫ ≤ Lam_h * ‖ξ‖ ^ 2) ∧
          (∀ z ∈ Metric.ball z₀ (r_h / 2), ‖iteratedFDeriv ℝ 3 h z‖ ≤ C₃_h)) := by
  let Bvol : ℝ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)).toReal
  have hBvol_pos : 0 < Bvol :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin (d + 1))) one_pos).ne'
      measure_ball_lt_top.ne
  -- Universal upper bound `C_h` on `-h` from Aleksandrov maximum principle on `D ⊆ ball 0 1`.
  let C_h : ℝ := (2 ^ (d + 2) * 2 ^ (d + 1) : ℝ) ^ (((d + 1 : ℕ) : ℝ)⁻¹)
  have hCh_pos : 0 < C_h := by dsimp only [C_h]; positivity
  -- Universal boundary distance `d_h` for `U_p = {z ∈ D | h z < -c_m / 2}`.
  let d_h : ℝ := (c_m / 2) ^ (d + 1) / (2 ^ (d + 2) * 2 ^ d)
  have hdh_pos : 0 < d_h := by dsimp only [d_h]; positivity
  let M₁ : ℝ := 4 * C_h / d_h
  have hM₁_pos : 0 < M₁ := by dsimp only [M₁]; positivity
  let r_h : ℝ := min (d_h / 4) (c_m / (8 * M₁))
  have hrh_pos : 0 < r_h := lt_min (by positivity) (by positivity)
  let Λ_raw : ℝ := (8 / c_m) * Real.exp ((1 / 2 : ℝ) * M₁ ^ 2) * (((d + 1 : ℕ) : ℝ) + 3 * M₁ ^ 2)
  let Lam_h : ℝ := max 1 Λ_raw
  let lam_h : ℝ := min 1 (1 / Lam_h ^ d)
  have hLam_ge1 : 1 ≤ Lam_h := le_max_left 1 Λ_raw
  have hLam_pos : 0 < Lam_h := lt_of_lt_of_le zero_lt_one hLam_ge1
  have hlam_pos : 0 < lam_h := lt_min zero_lt_one (by positivity)
  let C_cal : ℝ := TauCeti.calabiConst (d + 1) lam_h (r_h ^ 2) (2 * r_h) 2 0 0 0
  let C₃_h : ℝ := Lam_h * Real.sqrt Lam_h * Real.sqrt ((16 / (9 * r_h ^ 4)) * C_cal)
  refine ⟨C_h, r_h, lam_h, Lam_h, C₃_h, hCh_pos, hrh_pos, hlam_pos, min_le_left _ _, hLam_ge1,
    by dsimp only [C₃_h]; positivity, ?_⟩
  intro D h z₀ hDo hDc hD1 hh_cd hh_cont hh_conv hh_fr hh_pd hh_det hMA_h hh_nonpos
  have hDb : Bornology.IsBounded D := isBounded_ball.subset hD1
  have hdiam_D : Metric.diam D ≤ 2 :=
    (Metric.diam_mono hD1 isBounded_ball).trans ((Metric.diam_ball zero_le_one).trans_eq (mul_one 2))
  have hvol_D : volume D ≤ volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :=
    measure_mono hD1
  -- Aleksandrov estimate for any `z ∈ D`: `(-h z)^(d+1) ≤ 2^(d+2) * 2^d * infDist z Dᶜ`.
  have halek : ∀ z ∈ D, (-h z) ^ (d + 1) ≤ (2 ^ (d + 2) * 2 ^ d : ℝ) * Metric.infDist z Dᶜ := by
    intro z hz
    have hmax := TauCeti.ofReal_neg_pow_mul_addHaar_ball_le_mul_mongeAmpereMeasure
      (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))) hDo hDb hh_conv hh_cont
      (fun y hy => (hh_fr y hy).ge) hz
    rw [hMA_h, Measure.restrict_apply_self, finrank_euclideanSpace_fin] at hmax
    have hle1 : ENNReal.ofReal (-h z) ^ (d + 1) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) ≤
        ENNReal.ofReal ((2 ^ (d + 2) * 2 ^ d : ℝ) * Metric.infDist z Dᶜ) *
          volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) := by
      have hdiam_pow : Metric.diam D ^ d * Metric.infDist z Dᶜ ≤ 2 ^ d * Metric.infDist z Dᶜ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ Metric.diam_nonneg hdiam_D d) Metric.infDist_nonneg
      have h2pow : (2 : ℝ≥0∞) ^ (d + 1 + 1) = ENNReal.ofReal (2 ^ (d + 2) : ℝ) := by
        rw [show d + 1 + 1 = d + 2 by omega, ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2),
          ENNReal.ofReal_ofNat]
      calc ENNReal.ofReal (-h z) ^ (d + 1) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
          ≤ 2 ^ (d + 1 + 1) * ENNReal.ofReal (Metric.diam D ^ d * Metric.infDist z Dᶜ) * volume D := by
            simpa [Nat.add_sub_cancel] using hmax
        _ ≤ ENNReal.ofReal (2 ^ (d + 2) : ℝ) * ENNReal.ofReal (2 ^ d * Metric.infDist z Dᶜ) *
              volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) := by
            rw [h2pow]
            exact mul_le_mul' (mul_le_mul_right (ENNReal.ofReal_le_ofReal hdiam_pow) _) hvol_D
        _ = ENNReal.ofReal ((2 ^ (d + 2) * 2 ^ d : ℝ) * Metric.infDist z Dᶜ) *
              volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) := by
            rw [← ENNReal.ofReal_mul (by positivity), mul_assoc]
    have hle2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne) hle1
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (by linarith [hh_nonpos z hz]),
      ENNReal.toReal_ofReal (mul_nonneg (by positivity) Metric.infDist_nonneg)] at hle2
    exact le_of_mul_le_mul_right hle2 hBvol_pos
  have hh_lower : ∀ z ∈ D, -C_h ≤ h z := fun z hz => by
    have hdist_le : Metric.infDist z Dᶜ ≤ 2 := by
      let e₀ : EuclideanSpace ℝ (Fin (d + 1)) := EuclideanSpace.single ⟨0, Nat.succ_pos d⟩ 1
      have he₀_c : e₀ ∈ Dᶜ := fun hm => by
        have := mem_ball_zero_iff.mp (hD1 hm)
        simp [e₀] at this
      calc Metric.infDist z Dᶜ ≤ dist z e₀ := Metric.infDist_le_dist_of_mem he₀_c
        _ ≤ ‖z‖ + ‖e₀‖ := by rw [dist_eq_norm]; exact norm_sub_le z e₀
        _ ≤ 2 := by
            have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp (hD1 hz)
            have he1 : ‖e₀‖ = 1 := by simp [e₀]
            linarith
    have hpow : (-h z) ^ (d + 1) ≤ C_h ^ (d + 1) := by
      have h1 := halek z hz
      have hCh_pow : C_h ^ (d + 1) = (2 ^ (d + 2) * 2 ^ (d + 1) : ℝ) := by
        dsimp only [C_h]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), inv_mul_cancel₀ (by positivity),
          Real.rpow_one]
      rw [hCh_pow, pow_succ]
      calc (-h z) ^ (d + 1) ≤ (2 ^ (d + 2) * 2 ^ d : ℝ) * Metric.infDist z Dᶜ := h1
        _ ≤ (2 ^ (d + 2) * 2 ^ d : ℝ) * 2 := mul_le_mul_of_nonneg_left hdist_le (by positivity)
        _ = 2 ^ (d + 2) * (2 ^ d * 2) := by ring
    have hle := le_of_pow_le_pow_left₀ (Nat.succ_ne_zero d) hCh_pos.le hpow
    linarith
  refine ⟨hh_lower, fun hz₀D hz₀_le => ?_⟩
  -- Sublevel set `U_p = {z ∈ D | h z < -c_m / 2}` stays at distance `≥ d_h` from `Dᶜ`.
  let U_p : Set (EuclideanSpace ℝ (Fin (d + 1))) := {z ∈ D | h z < -c_m / 2}
  have hUp_open : IsOpen U_p := hh_cd.continuousOn.isOpen_inter_preimage hDo isOpen_Iio
  have hUp_dist : ∀ z ∈ U_p, d_h ≤ Metric.infDist z Dᶜ := fun z hz => by
    have h1 := halek z hz.1
    have hpow : (c_m / 2) ^ (d + 1) ≤ (-h z) ^ (d + 1) :=
      pow_le_pow_left₀ (by positivity) (by linarith [hz.2]) (d + 1)
    dsimp only [d_h]
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hUp_ball : ∀ z ∈ U_p, Metric.ball z d_h ⊆ D := fun z hz y hy => by
    by_contra hyD
    have h1 : Metric.infDist z Dᶜ ≤ dist z y := Metric.infDist_le_dist_of_mem hyD
    have h2 : dist z y < d_h := by rwa [Metric.mem_ball, dist_comm] at hy
    linarith [hUp_dist z hz]
  have hz₀Up : z₀ ∈ U_p := ⟨hz₀D, by linarith⟩
  have hUp_cl : closure U_p ⊆ D := by
    intro x hx
    have hball_x : Metric.ball x (d_h / 2) ∩ U_p |>.Nonempty :=
      Metric.mem_closure_iff.mp hx (d_h / 2) (half_pos hdh_pos) |> fun ⟨y, hyU, hxy⟩ =>
        ⟨y, Metric.mem_ball.mpr (by rwa [dist_comm]), hyU⟩
    obtain ⟨y, hyB, hyU⟩ := hball_x
    exact hUp_ball y hyU (Metric.mem_ball.mpr (by
      have := Metric.mem_ball.mp hyB; rw [dist_comm] at this; linarith))
  have hUp_fr : ∀ z ∈ frontier U_p, h z = -c_m / 2 := fun z hz => by
    have hzD : z ∈ D := hUp_cl hz.1
    have hle : h z ≤ -c_m / 2 := by
      obtain ⟨seq, hseq_m, hseq_l⟩ := mem_closure_iff_seq_limit.mp hz.1
      have hc := hh_cd.continuousOn.continuousAt (hDo.mem_nhds hzD)
      exact le_of_tendsto (hc.tendsto.comp hseq_l) (Eventually.of_forall fun k => (hseq_m k).2.le)
    have hge : -c_m / 2 ≤ h z := by
      by_contra hlt; push Not at hlt
      exact hz.2 (hUp_open.interior_eq.symm ▸ ⟨hzD, hlt⟩)
    linarith
  -- Convexity gradient bound: for any `z` with `ball z (d_h / 2) ⊆ D`, `‖∇ h z‖ ≤ M₁`.
  have hgrad_of_ball : ∀ z : EuclideanSpace ℝ (Fin (d + 1)),
      Metric.ball z (d_h / 2) ⊆ D → ‖∇ h z‖ ≤ M₁ := fun z hball => by
    have hzD : z ∈ D := hball (mem_ball_self (half_pos hdh_pos))
    by_cases hg0 : ∇ h z = 0
    · rw [hg0, norm_zero]; positivity
    · have hgn : 0 < ‖∇ h z‖ := norm_pos_iff.mpr hg0
      set w : EuclideanSpace ℝ (Fin (d + 1)) := z + ((d_h / 4) / ‖∇ h z‖) • ∇ h z
      have hwD : w ∈ D := hball (by
        rw [Metric.mem_ball, dist_eq_norm]
        dsimp only [w]
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
          div_mul_cancel₀ _ hgn.ne']
        linarith)
      have hseg : ∀ t ∈ Icc (0 : ℝ) 1, z + t • (w - z) ∈ D := fun t ht => by
        rw [show z + t • (w - z) = (1 - t) • z + t • w by module]
        exact hDc hzD hwD (sub_nonneg.mpr ht.2) ht.1 (by ring)
      have hline_conv : ConvexOn ℝ (Icc (0 : ℝ) 1) (fun t : ℝ => h (z + t • (w - z))) := by
        refine ⟨convex_Icc 0 1, fun s hs t ht a b ha hb hab => ?_⟩
        have heq : z + (a * s + b * t) • (w - z) =
            a • (z + s • (w - z)) + b • (z + t • (w - z)) := by
          calc z + (a * s + b * t) • (w - z)
              = (a + b) • z + (a * s + b * t) • (w - z) := by rw [hab, one_smul]
            _ = a • (z + s • (w - z)) + b • (z + t • (w - z)) := by module
        simpa [smul_eq_mul, heq] using hh_conv.2 (hseg s hs) (hseg t ht) ha hb hab
      have hderiv0 : HasDerivAt (fun t : ℝ => h (z + t • (w - z))) ⟪∇ h z, w - z⟫ 0 := by
        have h1 : HasDerivAt (fun t : ℝ => z + t • (w - z)) (w - z) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (w - z)).const_add z
        have hh' : HasFDerivAt h (toDual ℝ (EuclideanSpace ℝ (Fin (d + 1))) (∇ h z))
            (z + (0 : ℝ) • (w - z)) := by
          simpa using ((hh_cd.contDiffAt (hDo.mem_nhds hzD)).differentiableAt
            (by simp)).hasGradientAt.hasFDerivAt
        have hval : (toDual ℝ (EuclideanSpace ℝ (Fin (d + 1))) (∇ h z)) (w - z) = ⟪∇ h z, w - z⟫ := by
          simp
        rw [← hval]
        exact hh'.comp_hasDerivAt 0 h1
      have hslope : Tendsto (fun t : ℝ => (h (z + t • (w - z)) - h z) / t) (𝓝[>] 0)
          (𝓝 ⟪∇ h z, w - z⟫) := by
        simpa [smul_eq_mul, div_eq_inv_mul] using
          (hasDerivAt_iff_tendsto_slope_zero.1 hderiv0).mono_left
            (nhdsWithin_mono (0 : ℝ) (s := Ioi 0) fun _ ht => ne_of_gt ht)
      have hle_sec : ⟪∇ h z, w - z⟫ ≤ h w - h z := by
        refine le_of_tendsto hslope ?_
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
        have h1 := hline_conv.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
          (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)
        simp only [smul_eq_mul, mul_zero, zero_add, mul_one, zero_smul, add_zero, one_smul,
          add_sub_cancel] at h1
        rw [div_le_iff₀ ht.1]; linarith
      have hwy : ⟪∇ h z, w - z⟫ = (d_h / 4) * ‖∇ h z‖ := by
        dsimp only [w]
        rw [add_sub_cancel_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp [hgn.ne']
      have hhw : h w ≤ 0 := hh_nonpos w hwD
      have hhz : -C_h ≤ h z := hh_lower z hzD
      have hmul : (d_h / 4) * ‖∇ h z‖ ≤ C_h := by linarith
      dsimp only [M₁]
      rw [le_div_iff₀ hdh_pos]; linarith
  have hgrad_Up : ∀ z ∈ U_p, ‖∇ h z‖ ≤ M₁ := fun z hz =>
    hgrad_of_ball z ((Metric.ball_subset_ball (half_le_self hdh_pos.le)).trans (hUp_ball z hz))
  -- `closedBall z₀ r_h ⊆ D` and `h z ≤ -(5/8) * c_m` on `closedBall z₀ r_h`.
  have hball_rh_D : Metric.closedBall z₀ r_h ⊆ D := by
    refine (Metric.closedBall_subset_ball ?_).trans (hUp_ball z₀ hz₀Up)
    have : r_h ≤ d_h / 4 := min_le_left _ _
    linarith
  have hh_deep_rh : ∀ z ∈ Metric.closedBall z₀ r_h, h z ≤ -(5 / 8 : ℝ) * c_m := fun z hz => by
    have hnorm : ‖z - z₀‖ ≤ r_h := by rwa [Metric.mem_closedBall, dist_eq_norm] at hz
    have hseg : ∀ t ∈ Icc (0 : ℝ) 1, Metric.ball (z₀ + t • (z - z₀)) (d_h / 2) ⊆ D := fun t ht y hy => by
      have hy_dist : dist y z₀ < d_h := by
        have h1 : dist y (z₀ + t • (z - z₀)) < d_h / 2 := Metric.mem_ball.mp hy
        have h2 : dist (z₀ + t • (z - z₀)) z₀ ≤ d_h / 4 := by
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
          calc t * ‖z - z₀‖ ≤ 1 * r_h := mul_le_mul ht.2 hnorm (norm_nonneg _) zero_le_one
            _ ≤ d_h / 4 := by rw [one_mul]; exact min_le_left _ _
        linarith [dist_triangle y (z₀ + t • (z - z₀)) z₀]
      exact hUp_ball z₀ hz₀Up (Metric.mem_ball.mpr hy_dist)
    have hlip_seg : h z - h z₀ ≤ M₁ * ‖z - z₀‖ := by
      let φ : ℝ → ℝ := fun t => M₁ * ‖z - z₀‖ * t - (h (z₀ + t • (z - z₀)) - h z₀)
      have hφ_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ
          (M₁ * ‖z - z₀‖ - ⟪∇ h (z₀ + t • (z - z₀)), z - z₀⟫) t := fun t ht => by
        have hptD : z₀ + t • (z - z₀) ∈ D := hseg t ht (mem_ball_self (half_pos hdh_pos))
        have h1 : HasDerivAt (fun s : ℝ => z₀ + s • (z - z₀)) (z - z₀) t := by
          simpa using ((hasDerivAt_id t).smul_const (z - z₀)).const_add z₀
        have hh' := ((hh_cd.contDiffAt (hDo.mem_nhds hptD)).differentiableAt
          (by simp)).hasGradientAt.hasFDerivAt
        have h2 : HasDerivAt (fun s : ℝ => h (z₀ + s • (z - z₀)))
            ⟪∇ h (z₀ + t • (z - z₀)), z - z₀⟫ t := by
          have hval : (toDual ℝ (EuclideanSpace ℝ (Fin (d + 1))) (∇ h (z₀ + t • (z - z₀)))) (z - z₀) =
              ⟪∇ h (z₀ + t • (z - z₀)), z - z₀⟫ := by simp
          rw [← hval]
          exact hh'.comp_hasDerivAt t h1
        have hlin : HasDerivAt (fun s : ℝ => M₁ * ‖z - z₀‖ * s) (M₁ * ‖z - z₀‖) t := by
          simpa using (hasDerivAt_id t).const_mul (M₁ * ‖z - z₀‖)
        exact hlin.sub (h2.sub_const (h z₀))
      have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        (fun t ht => (hφ_d t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hφ_d t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        fun t ht => by
          have htI := interior_subset ht
          rw [(hφ_d t htI).deriv]
          have hgb := hgrad_of_ball _ (hseg t htI)
          have hcs := (abs_real_inner_le_norm (∇ h (z₀ + t • (z - z₀))) (z - z₀)).trans
            (mul_le_mul_of_nonneg_right hgb (norm_nonneg _))
          linarith [(abs_le.mp hcs).2]
      have h01 := hmono (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
      simp only [φ, mul_zero, zero_smul, add_zero, sub_self, mul_one, one_smul, add_sub_cancel] at h01
      linarith
    have hM1r : M₁ * ‖z - z₀‖ ≤ c_m / 8 := by
      have hr2 : r_h ≤ c_m / (8 * M₁) := min_le_right _ _
      calc M₁ * ‖z - z₀‖ ≤ M₁ * r_h := mul_le_mul_of_nonneg_left hnorm hM₁_pos.le
        _ ≤ M₁ * (c_m / (8 * M₁)) := mul_le_mul_of_nonneg_left hr2 hM₁_pos.le
        _ = c_m / 8 := by field_simp [hM₁_pos.ne']
    linarith
  -- Pogorelov interior `C²` bound on `U_p ⊂ D`.
  let v : EuclideanSpace ℝ (Fin (d + 1)) → ℝ := fun y => h y + c_m / 2
  have hgrad_v : ∇ v = ∇ h := funext fun y => by
    have hfv : fderiv ℝ v y = fderiv ℝ h y := fderiv_add_const (c_m / 2)
    simp [gradient, hfv]
  have hpog := PaperLib.MongeAmpere.pogorelov_hessian_bound_of_const_det (Nat.succ_pos d)
    hDo hUp_open (hDb.subset fun _ hy => hy.1) hUp_cl (v := v) (c := 1) (M₁ := M₁)
    (hh_cd.add contDiffOn_const) one_pos hM₁_pos.le
    (fun y hy => by simp only [v]; linarith [hy.2])
    (fun y hy => by simp only [v]; linarith [hUp_fr y hy])
    (fun y hy ξ hξ => by rw [hgrad_v]; exact hh_pd y hy.1 ξ hξ)
    (fun y hy => by rw [hgrad_v]; exact hh_det y hy.1)
    (fun y hy => by rw [hgrad_v]; exact hgrad_Up y hy)
  have hHess_bounds : ∀ z ∈ Metric.ball z₀ r_h, ∀ ξ : EuclideanSpace ℝ (Fin (d + 1)),
      lam_h * ‖ξ‖ ^ 2 ≤ ⟪fderiv ℝ (∇ h) z ξ, ξ⟫ ∧
      ⟪fderiv ℝ (∇ h) z ξ, ξ⟫ ≤ Lam_h * ‖ξ‖ ^ 2 := by
    intro z hz ξ
    have hzD : z ∈ D := hball_rh_D (Metric.ball_subset_closedBall hz)
    have hz_deep : h z ≤ -(5 / 8 : ℝ) * c_m := hh_deep_rh z (Metric.ball_subset_closedBall hz)
    have hzUp : z ∈ U_p := ⟨hzD, by linarith⟩
    have hup : ∀ ζ : EuclideanSpace ℝ (Fin (d + 1)), ⟪fderiv ℝ (∇ h) z ζ, ζ⟫ ≤ Lam_h * ‖ζ‖ ^ 2 := fun ζ => by
      have hp := hpog z hzUp ζ; rw [hgrad_v] at hp
      have hgap : c_m / 8 ≤ -v z := by simp only [v]; linarith
      have hnn : 0 ≤ ⟪fderiv ℝ (∇ h) z ζ, ζ⟫ := by
        by_cases hζ : ζ = 0
        · subst hζ; simp
        · exact (hh_pd z hzD ζ hζ).le
      have h2 := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hgap hnn).trans hp)
        (show (0 : ℝ) ≤ 8 / c_m by positivity)
      have hlhs : (8 / c_m) * ((c_m / 8) * ⟪fderiv ℝ (∇ h) z ζ, ζ⟫) = ⟪fderiv ℝ (∇ h) z ζ, ζ⟫ := by
        field_simp [hcm.ne']
      rw [hlhs] at h2
      have hraw : ⟪fderiv ℝ (∇ h) z ζ, ζ⟫ ≤ Λ_raw * ‖ζ‖ ^ 2 := by
        dsimp only [Λ_raw]; linarith
      exact hraw.trans (mul_le_mul_of_nonneg_right (le_max_right 1 Λ_raw) (sq_nonneg _))
    have hsymm : ∀ a b, ⟪fderiv ℝ (∇ h) z a, b⟫ = ⟪a, fderiv ℝ (∇ h) z b⟫ := by
      have hcd2 : ContDiffAt ℝ 2 h z := (hh_cd.of_le (by simp)).contDiffAt (hDo.mem_nhds hzD)
      have hgrad1 : ContDiffAt ℝ 1 (∇ h) z :=
        (toDual ℝ (EuclideanSpace ℝ (Fin (d + 1)))).symm.contDiff.contDiffAt.comp z
          (hcd2.fderiv_right (m := 1) (by norm_num))
      exact TauCeti.isSymmetric_of_hasFDerivAt_gradient
        ((hcd2.eventually (by norm_num)).mono fun y hy => hy.differentiableAt (by norm_num))
        (hgrad1.differentiableAt one_ne_zero).hasFDerivAt
    have hlo_raw := TauCeti.hessian_lower_bound_of_upper_and_det (Nat.succ_pos d)
      hsymm (fun ζ hζ => hh_pd z hzD ζ hζ) hLam_pos hup one_pos (hh_det z hzD).ge ξ
    exact ⟨(mul_le_mul_of_nonneg_right (min_le_right 1 _) (sq_nonneg _)).trans hlo_raw, hup ξ⟩
  -- Calabi interior `C³` bound on `ball z₀ (r_h / 2)`.
  have hC3 : ∀ z ∈ Metric.ball z₀ (r_h / 2), ‖iteratedFDeriv ℝ 3 h z‖ ≤ C₃_h := fun z hz => by
    have hcal := TauCeti.calabi_ball_bound_of_mongeAmpere (Nat.succ_pos d) hDo hrh_pos
      hball_rh_D (u := h) (f := fun _ => (0 : ℝ)) (hh_cd.of_le (by simp)) contDiffOn_const
      hh_pd (fun y hy => by rw [hh_det y (hball_rh_D (Metric.ball_subset_closedBall hy)), Real.log_one])
      (lam := lam_h) (Lam := Lam_h) (M_f2 := 0) (M_f3 := 0) hlam_pos
      ((min_le_left 1 _).trans hLam_ge1) le_rfl le_rfl hHess_bounds
      (fun _ _ => by rw [iteratedFDeriv_const_of_ne (by norm_num)]; simp)
      (fun _ _ => by rw [iteratedFDeriv_const_of_ne (by norm_num)]; simp)
      z hz
    simpa only [C₃_h, C_cal, mul_zero] using hcal.2
  exact ⟨hball_rh_D, hHess_bounds, hC3⟩

end ZeroBdryInteriorBounds

/-! ### Section 3: Step 0 Section Normalization & Quadratic Upper Bound -/

section StepZeroInit

private lemma convexOn_const_mul {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {s : Set E} {f : E → ℝ} {c : ℝ} (hc : 0 ≤ c) (hf : ConvexOn ℝ s f) :
    ConvexOn ℝ s (fun x => c * f x) :=
  ⟨hf.1, fun x hx y hy a b ha hb hab => by
    have h := mul_le_mul_of_nonneg_left (hf.2 hx hy ha hb hab) hc
    simp only [smul_eq_mul] at h ⊢; linarith⟩

private lemma convexOn_comp_affineEquiv {d : ℕ}
    {u : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (T : EuclideanSpace ℝ (Fin (d + 1)) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin (d + 1)))
    (hu : ConvexOn ℝ Set.univ u) :
    ConvexOn ℝ Set.univ (fun z => u (T z)) :=
  ⟨convex_univ, fun x _ y _ a b ha hb hab => by
    have hlin : ∀ w, T w = T 0 + (T.linear : _ →ₗ[ℝ] _) w := fun w => by
      have h := T.toAffineMap.linear_apply_vsub w 0
      simp only [vsub_eq_sub, sub_zero] at h
      change (T.linear : _ →ₗ[ℝ] _) w = T w - T 0 at h
      rw [h]; abel
    have hT : T (a • x + b • y) = a • T x + b • T y := by
      rw [hlin, hlin x, hlin y, map_add, map_smul, map_smul]
      calc T 0 + (a • T.linear x + b • T.linear y)
          = (a + b) • T 0 + (a • T.linear x + b • T.linear y) := by rw [hab, one_smul]
        _ = a • (T 0 + T.linear x) + b • (T 0 + T.linear y) := by module
    dsimp only; rw [hT]; exact hu.2 (mem_univ _) (mem_univ _) ha hb hab⟩

set_option maxHeartbeats 600000 in
/-- Steps E–F of `exists_quad_upper_of_small_section`: once the normalized potential `w₀` is within
`E_star` of the smooth unit-determinant solution `h` on `D`, rescale via `M₀ = (D² h(z₀))⁻¹/²`
into `exists_quad_upper_of_near_quadratic_mongeAmpere` and undo the affine map. -/
private lemma quad_upper_from_compare_unit_det (d : ℕ)
    {K_g δ_star η_star s_star C_q r_m r_h lam_h Lam_h C₃_h ρ E_star δ_s r_low : ℝ}
    (hKg : 0 ≤ K_g) (hδ_star : 0 < δ_star) (hη_star : 0 < η_star) (hs_star : 0 < s_star)
    (hCq_pos : 0 < C_q) (hr_m_pos : 0 < r_m) (hrh_pos : 0 < r_h)
    (hlam_pos : 0 < lam_h) (hlam_le1 : lam_h ≤ 1) (hLam_ge1 : 1 ≤ Lam_h) (hC3_nn : 0 ≤ C₃_h)
    (hρ_pos : 0 < ρ) (hρ_ball : ρ * (Real.sqrt lam_h)⁻¹ ≤ r_h / 4)
    (hρ_tay : C₃_h * ((Real.sqrt lam_h)⁻¹) ^ 3 * ρ ≤ δ_star / 3)
    (hE_pos : 0 < E_star)
    (hE_2 : E_star ≤ δ_star * ρ ^ 2 / 6)
    (hE_3 : E_star ≤ (δ_star * ρ * Real.sqrt lam_h) ^ 2 / (144 * Lam_h))
    (hE_4 : E_star ≤ Lam_h * (r_h / 4) ^ 2 / 16)
    (hδs_pos : 0 < δ_s) (hr_low : 0 < r_low)
    (hδ4 : δ_s ≤ η_star * r_m * Real.sqrt lam_h / (2 * (K_g + 1) * ρ))
    (hIter : ∀ {v g : EuclideanSpace ℝ (Fin (d + 1)) → ℝ},
      ConvexOn ℝ Set.univ v → ContDiff ℝ 1 v → v 0 = 0 → ∇ v 0 = 0 →
      TauCeti.mongeAmpereMeasure (volume : Measure (EuclideanSpace ℝ (Fin (d + 1))))
          (fun y => (v y : EReal)) =
        (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).withDensity
          (fun y => ENNReal.ofReal (g y)) →
      (∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        |v z - (1 / 2 : ℝ) * ‖z‖ ^ 2| ≤ δ_star) →
      (∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, |g z - 1| ≤ η_star * ‖z‖) →
      ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) (s_star / 2),
        v y ≤ C_q * ‖y‖ ^ 2)
    {u g h : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} {h₀ d₀ α₀ : ℝ}
    {T₀ : EuclideanSpace ℝ (Fin (d + 1)) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin (d + 1))}
    {D Ω₀ : Set (EuclideanSpace ℝ (Fin (d + 1)))}
    (hu_conv : ConvexOn ℝ Set.univ u) (hu_cd : ContDiff ℝ 1 u)
    (hu0 : u 0 = 0) (hu_nn : ∀ y, 0 ≤ u y)
    (hMA : TauCeti.mongeAmpereMeasure (volume : Measure (EuclideanSpace ℝ (Fin (d + 1))))
        (fun y => (u y : EReal)) =
      (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).withDensity
        (fun y => ENNReal.ofReal (g y)))
    (hg_lip : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, |g y - 1| ≤ K_g * ‖y‖)
    (hT₀symm_norm : ‖(T₀.symm.linear : EuclideanSpace ℝ (Fin (d + 1)) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin (d + 1))).toContinuousLinearMap‖ ≤ 2 * δ_s / r_m)
    (hT₀_norm : ‖(T₀.linear : EuclideanSpace ℝ (Fin (d + 1)) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin (d + 1))).toContinuousLinearMap‖ ≤ 2 / r_low)
    (hd₀_eq : d₀ = |LinearMap.det (T₀.symm.linear : EuclideanSpace ℝ (Fin (d + 1)) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin (d + 1)))|)
    (hd₀_pos : 0 < d₀) (hd₀_le : d₀ ≤ (δ_s / r_m) ^ (d + 1))
    (hα₀_eq : α₀ = d₀ ^ (-(2 : ℝ) / ((d + 1 : ℕ) : ℝ)))
    (hα₀_pos : 0 < α₀) (hα₀_pow : α₀ ^ (d + 1) = d₀⁻¹ ^ 2)
    (hΩ₀_sub : ∀ z ∈ Ω₀, T₀.symm z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    (hD_open : IsOpen D) (hD_sub_Ω₀ : D ⊆ Ω₀) (hz₀D : T₀ 0 ∈ D)
    (hh_cd : ContDiffOn ℝ ∞ h D) (hh_det : ∀ z ∈ D, (fderiv ℝ (∇ h) z).det = 1)
    (hball_rh_D : Metric.closedBall (T₀ 0) r_h ⊆ D)
    (hHess_h : ∀ z ∈ Metric.ball (T₀ 0) r_h, ∀ v : EuclideanSpace ℝ (Fin (d + 1)),
      lam_h * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ h) z v, v⟫ ∧ ⟪fderiv ℝ (∇ h) z v, v⟫ ≤ Lam_h * ‖v‖ ^ 2)
    (hC3_h : ∀ z ∈ Metric.ball (T₀ 0) (r_h / 2), ‖iteratedFDeriv ℝ 3 h z‖ ≤ C₃_h)
    (hw₀_h_close : ∀ z ∈ D, |α₀ * (u (T₀.symm z) - h₀) - h z| ≤ E_star)
    (hw₀_ge_z₀ : ∀ z, α₀ * (u (T₀.symm (T₀ 0)) - h₀) ≤ α₀ * (u (T₀.symm z) - h₀)) :
    ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1)))
        ((s_star / 2) * ρ * r_low / (2 * Real.sqrt Lam_h)),
      u y ≤ ((δ_s / r_m) ^ 2 * C_q * Lam_h * (2 / r_low) ^ 2) * ‖y‖ ^ 2 := by
  let Ed := EuclideanSpace ℝ (Fin (d + 1))
  let z₀ : Ed := T₀ 0
  let w₀ : Ed → ℝ := fun z => α₀ * (u (T₀.symm z) - h₀)
  have hLam_pos : 0 < Lam_h := lt_of_lt_of_le zero_lt_one hLam_ge1
  -- Bound `‖∇ h z₀‖ ≤ 4 * √(Lam_h * E_star)` using `h(w) - h(z₀) ≥ -2 E_star` and `D² h ≤ Lam_h I`.
  have hgrad_h_z₀ : ‖∇ h z₀‖ ≤ 4 * Real.sqrt (Lam_h * E_star) := by
    by_cases hg0 : ∇ h z₀ = 0
    · rw [hg0, norm_zero]; positivity
    · have hgn : 0 < ‖∇ h z₀‖ := norm_pos_iff.mpr hg0
      set t : ℝ := Real.sqrt (4 * E_star / Lam_h)
      have ht_pos : 0 < t := Real.sqrt_pos.mpr (by positivity)
      have ht_sq : t ^ 2 = 4 * E_star / Lam_h := Real.sq_sqrt (by positivity)
      have ht_lt : t < r_h := by
        have hsq : t ^ 2 < r_h ^ 2 := by rw [ht_sq, div_lt_iff₀ hLam_pos]; nlinarith
        nlinarith
      set w : Ed := (-(t / ‖∇ h z₀‖)) • ∇ h z₀
      have hw_norm : ‖w‖ = t := by
        dsimp only [w]
        rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity), div_mul_cancel₀ _ hgn.ne']
      have hseg_rh : ∀ s ∈ Icc (0 : ℝ) 1, z₀ + s • w ∈ Metric.ball z₀ r_h := fun s hs => by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1, hw_norm]
        exact (mul_le_of_le_one_left ht_pos.le hs.2).trans_lt ht_lt
      have hseg_D : ∀ s ∈ Icc (0 : ℝ) 1, z₀ + s • w ∈ D := fun s hs =>
        hball_rh_D (Metric.ball_subset_closedBall (hseg_rh s hs))
      have hh_cd2 : ContDiffOn ℝ 2 h D := hh_cd.of_le (by simp)
      have hh_up : h (z₀ + w) ≤ h z₀ + ⟪∇ h z₀, w⟫ + (Lam_h / 2) * t ^ 2 := by
        let φ : ℝ → ℝ := fun τ' =>
          (Lam_h / 2) * τ' ^ 2 * t ^ 2 - (h (z₀ + τ' • w) - h z₀ - τ' * ⟪∇ h z₀, w⟫)
        have hφ_d1 : ∀ τ' ∈ Icc (0 : ℝ) 1, HasDerivAt φ
            (Lam_h * τ' * t ^ 2 - (⟪∇ h (z₀ + τ' • w), w⟫ - ⟪∇ h z₀, w⟫)) τ' := fun τ' hτ' => by
          have hline : HasDerivAt (fun s : ℝ => z₀ + s • w) w τ' := by
            simpa using ((hasDerivAt_id τ').smul_const w).const_add z₀
          have hh_at := ((hh_cd.contDiffAt (hD_open.mem_nhds (hseg_D τ' hτ'))).differentiableAt
            (by simp)).hasGradientAt.hasFDerivAt.comp_hasDerivAt τ' hline
          rw [toDual_apply_apply] at hh_at
          have h1 : HasDerivAt (fun s : ℝ => (Lam_h / 2) * s ^ 2 * t ^ 2) (Lam_h * τ' * t ^ 2) τ' :=
            (((hasDerivAt_pow 2 τ').const_mul (Lam_h / 2)).mul_const (t ^ 2)).congr_deriv (by ring)
          have h2 : HasDerivAt (fun s : ℝ => s * ⟪∇ h z₀, w⟫) ⟪∇ h z₀, w⟫ τ' := by
            simpa using (hasDerivAt_id τ').mul_const ⟪∇ h z₀, w⟫
          exact h1.sub ((hh_at.sub_const (h z₀)).sub h2)
        have hφ_d1_nn : ∀ τ' ∈ Icc (0 : ℝ) 1,
            0 ≤ Lam_h * τ' * t ^ 2 - (⟪∇ h (z₀ + τ' • w), w⟫ - ⟪∇ h z₀, w⟫) := fun τ' hτ' => by
          let ψ : ℝ → ℝ := fun s => Lam_h * s * t ^ 2 - (⟪∇ h (z₀ + s • w), w⟫ - ⟪∇ h z₀, w⟫)
          have hψ_d : ∀ s ∈ Icc (0 : ℝ) τ', HasDerivAt ψ
              (Lam_h * t ^ 2 - ⟪fderiv ℝ (∇ h) (z₀ + s • w) w, w⟫) s := fun s hs => by
            have hsD := hseg_D s ⟨hs.1, hs.2.trans hτ'.2⟩
            have hline : HasDerivAt (fun r : ℝ => z₀ + r • w) w s := by
              simpa using ((hasDerivAt_id s).smul_const w).const_add z₀
            have hg_diff : DifferentiableAt ℝ (∇ h) (z₀ + s • w) :=
              ((toDual ℝ Ed).symm.contDiff.contDiffAt.comp (z₀ + s • w)
                ((hh_cd2.contDiffAt (hD_open.mem_nhds hsD)).fderiv_right
                  (m := 1) (by norm_num))).differentiableAt one_ne_zero
            have hinner_d : HasDerivAt (fun r : ℝ => ⟪∇ h (z₀ + r • w), w⟫)
                ⟪fderiv ℝ (∇ h) (z₀ + s • w) w, w⟫ s := by
              simpa using (hg_diff.hasFDerivAt.comp_hasDerivAt s hline).inner ℝ (hasDerivAt_const s w)
            have hlin_d : HasDerivAt (fun r : ℝ => Lam_h * r * t ^ 2) (Lam_h * t ^ 2) s := by
              simpa using ((hasDerivAt_id s).const_mul Lam_h).mul_const (t ^ 2)
            exact hlin_d.sub (hinner_d.sub_const _)
          have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 τ')
            (fun s hs => (hψ_d s hs).continuousAt.continuousWithinAt)
            (fun s hs => (hψ_d s (interior_subset hs)).differentiableAt.differentiableWithinAt)
            fun s hs => by
              have hsI := interior_subset hs
              rw [(hψ_d s hsI).deriv]
              have := (hHess_h (z₀ + s • w) (hseg_rh s ⟨hsI.1, hsI.2.trans hτ'.2⟩) w).2
              rw [hw_norm] at this; linarith
          have h0τ := hmono (left_mem_Icc.mpr hτ'.1) (right_mem_Icc.mpr hτ'.1) hτ'.1
          simpa [ψ] using h0τ
        have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
          (fun τ' hτ' => (hφ_d1 τ' hτ').continuousAt.continuousWithinAt)
          (fun τ' hτ' => (hφ_d1 τ' (interior_subset hτ')).differentiableAt.differentiableWithinAt)
          fun τ' hτ' => by rw [(hφ_d1 τ' (interior_subset hτ')).deriv]; exact hφ_d1_nn τ' (interior_subset hτ')
        have h01 := hmono (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
        simp only [φ, zero_pow two_ne_zero, mul_zero, zero_mul, zero_smul, add_zero, sub_self,
          one_pow, mul_one, one_smul] at h01
        linarith
      have hzw_D : z₀ + w ∈ D := by simpa using hseg_D 1 (right_mem_Icc.mpr zero_le_one)
      have hh_diff_low : -2 * E_star ≤ h (z₀ + w) - h z₀ := by
        have h1 := (abs_le.mp (hw₀_h_close (z₀ + w) hzw_D)).2
        have h2 := (abs_le.mp (hw₀_h_close z₀ hz₀D)).1
        linarith [hw₀_ge_z₀ (z₀ + w)]
      have hinner_w : ⟪∇ h z₀, w⟫ = -(t * ‖∇ h z₀‖) := by
        dsimp only [w]
        rw [real_inner_smul_right, real_inner_self_eq_norm_sq]; field_simp [hgn.ne']
      have hmul_le : t * ‖∇ h z₀‖ ≤ 4 * E_star := by
        rw [hinner_w, ht_sq] at hh_up
        have : (Lam_h / 2) * (4 * E_star / Lam_h) = 2 * E_star := by
          field_simp [hLam_pos.ne']; ring
        linarith
      have hsq_le : ‖∇ h z₀‖ ^ 2 ≤ (4 * Real.sqrt (Lam_h * E_star)) ^ 2 := by
        have h1 := pow_le_pow_left₀ (by positivity) hmul_le 2
        rw [mul_pow, ht_sq] at h1
        have h2 : (4 * E_star) * ‖∇ h z₀‖ ^ 2 ≤ (4 * E_star) * (4 * Lam_h * E_star) := by
          have := mul_le_mul_of_nonneg_left h1 hLam_pos.le
          have hl : Lam_h * (4 * E_star / Lam_h * ‖∇ h z₀‖ ^ 2) = (4 * E_star) * ‖∇ h z₀‖ ^ 2 := by
            field_simp [hLam_pos.ne']
          have hr : Lam_h * (4 * E_star) ^ 2 = (4 * E_star) * (4 * Lam_h * E_star) := by ring
          linarith
        have h3 : ‖∇ h z₀‖ ^ 2 ≤ 4 * Lam_h * E_star := le_of_mul_le_mul_left h2 (by positivity)
        rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith [mul_pos hLam_pos hE_pos]
      have hnn_rhs : 0 ≤ 4 * Real.sqrt (Lam_h * E_star) := by positivity
      nlinarith [norm_nonneg (∇ h z₀), hnn_rhs]
  -- Build `M₀ = (D² h(z₀))⁻¹/²` via `exists_invSqrt_of_symm_posDef`.
  let A_h : Ed →L[ℝ] Ed := fderiv ℝ (∇ h) z₀
  have hAh_symm : ∀ a b : Ed, ⟪A_h a, b⟫ = ⟪a, A_h b⟫ := by
    have hcd2 : ContDiffAt ℝ 2 h z₀ := (hh_cd.of_le (by simp)).contDiffAt (hD_open.mem_nhds hz₀D)
    have hgrad1 : ContDiffAt ℝ 1 (∇ h) z₀ :=
      (toDual ℝ Ed).symm.contDiff.contDiffAt.comp z₀ (hcd2.fderiv_right (m := 1) (by norm_num))
    exact TauCeti.isSymmetric_of_hasFDerivAt_gradient
      ((hcd2.eventually (by norm_num)).mono fun y hy => hy.differentiableAt (by norm_num))
      (hgrad1.differentiableAt one_ne_zero).hasFDerivAt
  obtain ⟨M₀, _, hAM₀, hdetM₀, hM₀_norm, hM₀i_norm, _⟩ :=
    exists_invSqrt_of_symm_posDef hlam_pos (hlam_le1.trans hLam_ge1)
      hAh_symm (hHess_h z₀ (mem_ball_self hrh_pos)) (hh_det z₀ hz₀D)
  -- Define `v₁(z) = (w₀ (z₀ + ρ • M₀ z) - w₀ z₀) / ρ²` and verify Section 4 hypotheses!
  let v₁ : Ed → ℝ := fun z => (w₀ (z₀ + ρ • M₀ z) - w₀ z₀) / ρ ^ 2
  let T₁ : Ed ≃ᵃ[ℝ] Ed :=
    ((LinearEquiv.smulOfNeZero ℝ Ed ρ hρ_pos.ne').trans M₀.toLinearEquiv).toAffineEquiv.trans
      ((AffineEquiv.constVAdd ℝ Ed z₀).trans T₀.symm)
  have hT₁_apply : ∀ z : Ed, T₁ z = T₀.symm (z₀ + ρ • M₀ z) := fun z => by
    simp only [T₁, AffineEquiv.trans_apply, LinearEquiv.coe_toAffineEquiv, LinearEquiv.trans_apply,
      LinearEquiv.smulOfNeZero_apply, ContinuousLinearEquiv.coe_toLinearEquiv, map_smul]
    rfl
  have hT₁_0 : T₁ 0 = 0 := by
    rw [hT₁_apply, map_zero, smul_zero, add_zero]; exact T₀.symm_apply_apply 0
  have hT₁_lin : ∀ z : Ed, T₁ z = (T₀.symm.linear : Ed →ₗ[ℝ] Ed) (ρ • M₀ z) := fun z => by
    have hsub := T₀.symm.toAffineMap.linear_apply_vsub (z₀ + ρ • M₀ z) z₀
    simp only [vsub_eq_sub, add_sub_cancel_left] at hsub
    change (T₀.symm.linear : Ed →ₗ[ℝ] Ed) (ρ • M₀ z) = T₀.symm (z₀ + ρ • M₀ z) - T₀.symm z₀ at hsub
    rw [hT₁_apply, hsub, show T₀.symm z₀ = 0 from T₀.symm_apply_apply 0, sub_zero]
  have hv₁_eq_u : ∀ z : Ed, v₁ z = (α₀ / ρ ^ 2) * u (T₁ z) := fun z => by
    dsimp only [v₁, w₀]
    rw [hT₁_apply, show T₀.symm z₀ = 0 from T₀.symm_apply_apply 0, hu0]
    ring
  have hv₁_conv : ConvexOn ℝ Set.univ v₁ := by
    have heq : v₁ = fun z => (α₀ / ρ ^ 2) * u (T₁ z) := funext hv₁_eq_u
    rw [heq]
    exact convexOn_const_mul (div_nonneg hα₀_pos.le (sq_nonneg ρ))
      (convexOn_comp_affineEquiv T₁ hu_conv)
  have hv₁_cd : ContDiff ℝ 1 v₁ := by
    have hT₁_cd : ContDiff ℝ 1 (T₁ : Ed → Ed) := by
      have : (T₁ : Ed → Ed) = fun z => (T₀.symm.linear : Ed →ₗ[ℝ] Ed).toContinuousLinearMap
          (ρ • M₀ z) := funext hT₁_lin
      rw [this]
      exact (T₀.symm.linear : Ed →ₗ[ℝ] Ed).toContinuousLinearMap.contDiff.comp
        (ContDiff.smul (f := fun _ : Ed => ρ) (g := fun z : Ed => M₀ z) contDiff_const
          M₀.toContinuousLinearMap.contDiff)
    have : v₁ = fun z => (α₀ / ρ ^ 2) * u (T₁ z) := funext hv₁_eq_u
    rw [this]; exact contDiff_const.mul (hu_cd.comp hT₁_cd)
  have hv₁_0 : v₁ 0 = 0 := by rw [hv₁_eq_u, hT₁_0, hu0, mul_zero]
  have hv₁_grad0 : ∇ v₁ 0 = 0 := by
    have hmin : IsLocalMin v₁ 0 := Filter.Eventually.of_forall fun z => by
      rw [hv₁_0, hv₁_eq_u]; exact mul_nonneg (by positivity) (hu_nn _)
    have hfd0 : fderiv ℝ v₁ 0 = 0 := hmin.fderiv_eq_zero
    simp [gradient, hfd0]
  have hT₁_abs_det : |LinearMap.det (T₁.linear : Ed →ₗ[ℝ] Ed)| = ρ ^ (d + 1) * d₀ := by
    have hlin : (T₁.linear : Ed →ₗ[ℝ] Ed) =
        (T₀.symm.linear : Ed →ₗ[ℝ] Ed).comp
          (M₀.toLinearEquiv.toLinearMap.comp (ρ • LinearMap.id)) := by
      refine LinearMap.ext fun z => ?_
      have hsub := T₁.toAffineMap.linear_apply_vsub z 0
      simp only [vsub_eq_sub, sub_zero] at hsub
      change (T₁.linear : Ed →ₗ[ℝ] Ed) z = T₁ z - T₁ 0 at hsub
      rw [hsub, hT₁_0, sub_zero, hT₁_lin z, LinearMap.comp_apply, LinearMap.comp_apply,
        LinearMap.smul_apply, LinearMap.id_apply, map_smul, map_smul, map_smul]; rfl
    rw [hlin, LinearMap.det_comp, LinearMap.det_comp, hdetM₀, one_mul, LinearMap.det_smul,
      LinearMap.det_id, mul_one, finrank_euclideanSpace_fin, abs_mul,
      abs_of_pos (pow_pos hρ_pos _), ← hd₀_eq, mul_comm]
  let g₁ : Ed → ℝ := fun z => g (T₁ z)
  have hMA_v₁ : TauCeti.mongeAmpereMeasure (volume : Measure Ed) (fun z => (v₁ z : EReal)) =
      (volume : Measure Ed).withDensity (fun z => ENNReal.ofReal (g₁ z)) := by
    ext s hs
    have hv₁_er : (fun z : Ed => (v₁ z : EReal)) =
        fun z => ((α₀ / ρ ^ 2 : ℝ) : EReal) * ((fun y => (u y : EReal)) ∘ T₁) z := funext fun z => by
      simp [hv₁_eq_u, EReal.coe_mul]
    rw [hv₁_er, TauCeti.mongeAmpereMeasure_mul_of_pos volume _ (by positivity), smul_apply,
      smul_eq_mul, TauCeti.mongeAmpereMeasure_comp_affineEquiv_apply volume _ T₁ hs,
      finrank_euclideanSpace_fin, hT₁_abs_det, hMA]
    have hTs_meas : MeasurableSet (T₁ '' s) := by
      rw [show T₁ '' s = T₁.symm ⁻¹' s from T₁.toEquiv.image_eq_preimage_symm s]
      exact hs.preimage T₁.symm.continuous_of_finiteDimensional.measurable
    rw [withDensity_apply _ hTs_meas, withDensity_apply _ hs, ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity)]
    have hpow_fac : (α₀ / ρ ^ 2) ^ (d + 1) * (ρ ^ (d + 1) * d₀) = (ρ ^ (d + 1) * d₀)⁻¹ := by
      rw [div_pow, hα₀_pow, ← pow_mul, show 2 * (d + 1) = (d + 1) + (d + 1) by omega, pow_add]
      field_simp [hd₀_pos.ne', hρ_pos.ne']
    rw [hpow_fac]
    have hchange : ∫⁻ y in T₁ '' s, ENNReal.ofReal (g y) ∂volume =
        ENNReal.ofReal (ρ ^ (d + 1) * d₀) * ∫⁻ z in s, ENNReal.ofReal (g₁ z) ∂volume := by
      have hmeas_emb : MeasurableEmbedding (T₁ : Ed → Ed) :=
        (AffineEquiv.toContinuousAffineEquiv T₁).toHomeomorph.measurableEmbedding
      have hdet_inv : |LinearMap.det (T₁.symm.linear : Ed →ₗ[ℝ] Ed)| = (ρ ^ (d + 1) * d₀)⁻¹ := by
        rw [← hT₁_abs_det, ← abs_inv]
        congr 1
        have h1 : LinearMap.det (T₁.symm.linear : Ed →ₗ[ℝ] Ed) *
            LinearMap.det (T₁.linear : Ed →ₗ[ℝ] Ed) = 1 := by
          rw [← LinearMap.det_comp]
          have : (T₁.symm.linear : Ed →ₗ[ℝ] Ed).comp (T₁.linear : Ed →ₗ[ℝ] Ed) = LinearMap.id := by
            ext x; simp
          rw [this, LinearMap.det_id]
        exact eq_inv_of_mul_eq_one_left h1
      have hmap_vol : Measure.map T₁ (ENNReal.ofReal (ρ ^ (d + 1) * d₀) • (volume : Measure Ed)) =
          (volume : Measure Ed) := by
        ext t ht
        rw [Measure.map_apply hmeas_emb.measurable ht, smul_apply, smul_eq_mul,
          show T₁ ⁻¹' t = T₁.symm '' t from (T₁.symm.toEquiv.image_eq_preimage_symm t).symm,
          Measure.addHaar_image_affineEquiv volume T₁.symm t, hdet_inv, ← mul_assoc,
          ← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (by positivity),
          ENNReal.ofReal_one, one_mul]
      conv_lhs => rw [← hmap_vol]
      rw [← lintegral_indicator hTs_meas, hmeas_emb.lintegral_map, lintegral_smul_measure, smul_eq_mul]
      congr 1
      rw [← lintegral_indicator hs]
      refine lintegral_congr fun z => ?_
      by_cases hz : z ∈ s
      · rw [Set.indicator_of_mem (mem_image_of_mem T₁ hz), Set.indicator_of_mem hz]
      · rw [Set.indicator_of_notMem (fun hm => hz ((T₁.injective.mem_set_image).mp hm)),
          Set.indicator_of_notMem hz]
    rw [hchange, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul]
  -- Verify `|g₁ z - 1| ≤ η_star * ‖z‖` on `ball 0 1`.
  have hg₁_lip : ∀ z ∈ Metric.ball (0 : Ed) 1, |g₁ z - 1| ≤ η_star * ‖z‖ := fun z hz => by
    have hT₁z_norm : ‖T₁ z‖ ≤ (2 * δ_s / r_m) * (ρ * (Real.sqrt lam_h)⁻¹ * ‖z‖) := by
      rw [hT₁_lin z]
      have h1 := ((T₀.symm.linear : Ed →ₗ[ℝ] Ed).toContinuousLinearMap.le_opNorm (ρ • M₀ z)).trans
        (mul_le_mul_of_nonneg_right hT₀symm_norm (norm_nonneg _))
      have h2 : ‖ρ • M₀ z‖ ≤ ρ * (Real.sqrt lam_h)⁻¹ * ‖z‖ := by
        rw [norm_smul, Real.norm_of_nonneg hρ_pos.le, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          ((M₀.toContinuousLinearMap.le_opNorm z).trans
            (mul_le_mul_of_nonneg_right hM₀_norm (norm_nonneg z))) hρ_pos.le
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    have hT₁z_in : T₁ z ∈ Metric.ball (0 : Ed) 1 := by
      have hzΩ : z₀ + ρ • M₀ z ∈ D := hball_rh_D (by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg hρ_pos.le]
        have h1 : ‖M₀ z‖ ≤ (Real.sqrt lam_h)⁻¹ := by
          have hzn : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
          calc ‖M₀ z‖ ≤ (Real.sqrt lam_h)⁻¹ * ‖z‖ :=
                (M₀.toContinuousLinearMap.le_opNorm z).trans
                  (mul_le_mul_of_nonneg_right hM₀_norm (norm_nonneg z))
            _ ≤ (Real.sqrt lam_h)⁻¹ * 1 := mul_le_mul_of_nonneg_left hzn.le (by positivity)
            _ = (Real.sqrt lam_h)⁻¹ := mul_one _
        calc ρ * ‖M₀ z‖ ≤ ρ * (Real.sqrt lam_h)⁻¹ := mul_le_mul_of_nonneg_left h1 hρ_pos.le
          _ ≤ r_h / 4 := hρ_ball
          _ ≤ r_h := by linarith)
      rw [hT₁_apply]; exact hΩ₀_sub _ (hD_sub_Ω₀ hzΩ)
    have hcoeff : K_g * ((2 * δ_s / r_m) * (ρ * (Real.sqrt lam_h)⁻¹)) ≤ η_star := by
      have hsq_ne : Real.sqrt lam_h ≠ 0 := (Real.sqrt_pos.mpr hlam_pos).ne'
      calc K_g * ((2 * δ_s / r_m) * (ρ * (Real.sqrt lam_h)⁻¹))
          ≤ (K_g + 1) * ((2 * (η_star * r_m * Real.sqrt lam_h / (2 * (K_g + 1) * ρ)) / r_m) *
              (ρ * (Real.sqrt lam_h)⁻¹)) := by
            have h1 : K_g ≤ K_g + 1 := by linarith
            have h2 : (2 * δ_s / r_m) * (ρ * (Real.sqrt lam_h)⁻¹) ≤
                (2 * (η_star * r_m * Real.sqrt lam_h / (2 * (K_g + 1) * ρ)) / r_m) *
                  (ρ * (Real.sqrt lam_h)⁻¹) := by gcongr
            exact mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = η_star := by field_simp [hr_m_pos.ne', hsq_ne, hρ_pos.ne', show K_g + 1 ≠ 0 by positivity]
    calc |g₁ z - 1| ≤ K_g * ‖T₁ z‖ := hg_lip (T₁ z) hT₁z_in
      _ ≤ K_g * ((2 * δ_s / r_m) * (ρ * (Real.sqrt lam_h)⁻¹ * ‖z‖)) :=
          mul_le_mul_of_nonneg_left hT₁z_norm hKg
      _ = (K_g * ((2 * δ_s / r_m) * (ρ * (Real.sqrt lam_h)⁻¹))) * ‖z‖ := by ring
      _ ≤ η_star * ‖z‖ := mul_le_mul_of_nonneg_right hcoeff (norm_nonneg z)
  -- Verify `|v₁ z - (1/2) ‖z‖²| ≤ δ_star` on `closedBall 0 1` via 3rd-order Taylor bound on `h`!
  have hv₁_close : ∀ z ∈ Metric.closedBall (0 : Ed) 1,
      |v₁ z - (1 / 2 : ℝ) * ‖z‖ ^ 2| ≤ δ_star := by
    have hh_cd2_sub : ContDiffOn ℝ 2 h (Metric.ball z₀ (r_h / 2)) :=
      (hh_cd.of_le (by simp)).mono ((Metric.ball_subset_ball (half_le_self hrh_pos.le)).trans
        (Metric.ball_subset_closedBall.trans hball_rh_D))
    have hfd2_lip : LipschitzOnWith C₃_h.toNNReal (fderiv ℝ (fderiv ℝ h))
        (Metric.closedBall z₀ (r_h / 4)) := by
      refine (convex_closedBall z₀ (r_h / 4)).lipschitzOnWith_of_nnNorm_fderiv_le (𝕜 := ℝ)
        (fun y hy => ?_) (fun y hy => ?_)
      · have hyD : y ∈ D := hball_rh_D (Metric.closedBall_subset_closedBall (by linarith) hy)
        exact ((hh_cd.contDiffAt (hD_open.mem_nhds hyD)).fderiv_right (m := 2) (by simp)
          |>.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
      · have hyB : y ∈ Metric.ball z₀ (r_h / 2) := Metric.closedBall_subset_ball (by linarith) hy
        rw [← NNReal.coe_le_coe, coe_nnNorm]
        have hnorm_eq : ‖fderiv ℝ (fderiv ℝ (fderiv ℝ h)) y‖ = ‖iteratedFDeriv ℝ 3 h y‖ := by
          rw [← norm_iteratedFDeriv_fderiv (f := h), ← norm_iteratedFDeriv_fderiv (f := fderiv ℝ h),
            norm_iteratedFDeriv_one]
        rw [hnorm_eq]; exact (hC3_h y hyB).trans (Real.le_coe_toNNReal C₃_h)
    obtain ⟨hd1, hd2⟩ := hh_cd2_sub.hasFDerivWithinAt_fderiv_and_fderiv_fderiv isOpen_ball
      (Metric.closedBall_subset_ball (by linarith : r_h / 4 < r_h / 2))
    intro z hz
    have hzn : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz
    set ξ : Ed := ρ • M₀ z
    have hξ_norm : ‖ξ‖ ≤ ρ * (Real.sqrt lam_h)⁻¹ := by
      dsimp only [ξ]; rw [norm_smul, Real.norm_of_nonneg hρ_pos.le]
      have h1 : ‖M₀ z‖ ≤ (Real.sqrt lam_h)⁻¹ := by
        calc ‖M₀ z‖ ≤ (Real.sqrt lam_h)⁻¹ * ‖z‖ :=
              (M₀.toContinuousLinearMap.le_opNorm z).trans
                (mul_le_mul_of_nonneg_right hM₀_norm (norm_nonneg z))
          _ ≤ (Real.sqrt lam_h)⁻¹ * 1 := mul_le_mul_of_nonneg_left hzn (by positivity)
          _ = (Real.sqrt lam_h)⁻¹ := mul_one _
      exact mul_le_mul_of_nonneg_left h1 hρ_pos.le
    have hξ_mem : z₀ + ξ ∈ Metric.closedBall z₀ (r_h / 4) := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]; exact hξ_norm.trans hρ_ball
    have hξ_D : z₀ + ξ ∈ D := hball_rh_D (Metric.closedBall_subset_closedBall (by linarith) hξ_mem)
    have htay := hfd2_lip.holderOnWith.norm_image_sub_sub_sub_le_of_hasFDerivWithinAt hd1 hd2
      (x := z₀) (w := ξ) ((convex_closedBall z₀ (r_h / 4)).segment_subset
        (mem_closedBall_self (by positivity)) hξ_mem)
    simp only [Real.norm_eq_abs, smul_eq_mul, NNReal.coe_one] at htay
    rw [Real.coe_toNNReal C₃_h hC3_nn, show (2 : ℝ) + 1 = (3 : ℕ) by norm_num, Real.rpow_natCast] at htay
    have hfd1_eq : fderiv ℝ h z₀ ξ = ⟪∇ h z₀, ξ⟫ := by
      have hd := (hh_cd.contDiffAt (hD_open.mem_nhds hz₀D)).differentiableAt (by simp)
      rw [hd.hasGradientAt.hasFDerivAt.fderiv, toDual_apply_apply]
    have hfd2_eq : fderiv ℝ (fderiv ℝ h) z₀ ξ ξ = ⟪A_h ξ, ξ⟫ := by
      dsimp only [A_h]; rw [TauCeti.fderiv_gradient, TauCeti.inner_hessianOperator_left]
    rw [hfd1_eq, hfd2_eq] at htay
    have hquad_ξ : (2 : ℝ)⁻¹ * ⟪A_h ξ, ξ⟫ = (1 / 2 : ℝ) * ρ ^ 2 * ‖z‖ ^ 2 := by
      dsimp only [ξ]; rw [map_smul, real_inner_smul_left, real_inner_smul_right, hAM₀ z]; ring
    have hsplit : v₁ z - (1 / 2 : ℝ) * ‖z‖ ^ 2 =
        ((w₀ (z₀ + ξ) - h (z₀ + ξ)) + (h z₀ - w₀ z₀) + ⟪∇ h z₀, ξ⟫ +
          (h (z₀ + ξ) - h z₀ - ⟪∇ h z₀, ξ⟫ - (2 : ℝ)⁻¹ * ⟪A_h ξ, ξ⟫)) / ρ ^ 2 := by
      dsimp only [v₁]; rw [hquad_ξ]; field_simp [hρ_pos.ne']; ring
    rw [hsplit, abs_div, abs_of_pos (sq_pos_of_pos hρ_pos), div_le_iff₀ (sq_pos_of_pos hρ_pos)]
    have he1 : |w₀ (z₀ + ξ) - h (z₀ + ξ)| ≤ E_star := hw₀_h_close (z₀ + ξ) hξ_D
    have he2 : |h z₀ - w₀ z₀| ≤ E_star := by rw [abs_sub_comm]; exact hw₀_h_close z₀ hz₀D
    have he12 : 2 * E_star ≤ (δ_star / 3) * ρ ^ 2 := by linarith
    have he3 : |⟪∇ h z₀, ξ⟫| ≤ (δ_star / 3) * ρ ^ 2 := by
      have hsq : (4 * Real.sqrt (Lam_h * E_star)) ^ 2 ≤
          ((δ_star / 3) * ρ * Real.sqrt lam_h) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        have hm := mul_le_mul_of_nonneg_left hE_3 (show (0 : ℝ) ≤ 16 * Lam_h by positivity)
        have hR : 16 * Lam_h * ((δ_star * ρ * Real.sqrt lam_h) ^ 2 / (144 * Lam_h)) =
            ((δ_star / 3) * ρ * Real.sqrt lam_h) ^ 2 := by field_simp [hLam_pos.ne']; ring
        linarith
      have hgrad_le : 4 * Real.sqrt (Lam_h * E_star) ≤ (δ_star / 3) * ρ * Real.sqrt lam_h := by
        have hnn1 : 0 ≤ 4 * Real.sqrt (Lam_h * E_star) := by positivity
        have hnn2 : 0 ≤ (δ_star / 3) * ρ * Real.sqrt lam_h := by positivity
        nlinarith
      calc |⟪∇ h z₀, ξ⟫| ≤ ‖∇ h z₀‖ * ‖ξ‖ := abs_real_inner_le_norm _ _
        _ ≤ ((δ_star / 3) * ρ * Real.sqrt lam_h) * (ρ * (Real.sqrt lam_h)⁻¹) :=
            mul_le_mul (hgrad_h_z₀.trans hgrad_le) hξ_norm (norm_nonneg _) (by positivity)
        _ = (δ_star / 3) * ρ ^ 2 := by field_simp [(Real.sqrt_pos.mpr hlam_pos).ne']
    have he4 : |h (z₀ + ξ) - h z₀ - ⟪∇ h z₀, ξ⟫ - (2 : ℝ)⁻¹ * ⟪A_h ξ, ξ⟫| ≤ (δ_star / 3) * ρ ^ 2 := by
      calc _ ≤ C₃_h * ‖ξ‖ ^ 3 := htay
        _ ≤ C₃_h * (ρ * (Real.sqrt lam_h)⁻¹) ^ 3 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hξ_norm 3) hC3_nn
        _ = (C₃_h * ((Real.sqrt lam_h)⁻¹) ^ 3 * ρ) * ρ ^ 2 := by ring
        _ ≤ (δ_star / 3) * ρ ^ 2 := mul_le_mul_of_nonneg_right hρ_tay (sq_nonneg ρ)
    have ht1 := abs_add_le ((w₀ (z₀ + ξ) - h (z₀ + ξ)) + (h z₀ - w₀ z₀) + ⟪∇ h z₀, ξ⟫)
      (h (z₀ + ξ) - h z₀ - ⟪∇ h z₀, ξ⟫ - (2 : ℝ)⁻¹ * ⟪A_h ξ, ξ⟫)
    have ht2 := abs_add_le ((w₀ (z₀ + ξ) - h (z₀ + ξ)) + (h z₀ - w₀ z₀)) ⟪∇ h z₀, ξ⟫
    have ht3 := abs_add_le (w₀ (z₀ + ξ) - h (z₀ + ξ)) (h z₀ - w₀ z₀)
    linarith
  -- Invoke Section 4 on `v₁` and undo `T₁` to obtain `u y ≤ C_unif * ‖y‖²`!
  have hv₁_quad := hIter hv₁_conv hv₁_cd hv₁_0 hv₁_grad0 hMA_v₁ hv₁_close hg₁_lip
  intro y hy
  set z : Ed := ρ⁻¹ • M₀.symm ((T₀.linear : Ed →ₗ[ℝ] Ed) y)
  have hT₁z : T₁ z = y := by
    rw [hT₁_lin z]
    dsimp only [z]
    rw [map_smul, map_smul, map_smul, smul_smul, mul_inv_cancel₀ hρ_pos.ne', one_smul,
      ContinuousLinearEquiv.apply_symm_apply]
    change (T₀.symm.linear : Ed →ₗ[ℝ] Ed) ((T₀.linear : Ed →ₗ[ℝ] Ed) y) = y
    exact T₀.linear.symm_apply_apply y
  have hz_norm : ‖z‖ ≤ ρ⁻¹ * Real.sqrt Lam_h * (2 / r_low) * ‖y‖ := by
    dsimp only [z]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ_pos.le)]
    have h1 : ‖M₀.symm ((T₀.linear : Ed →ₗ[ℝ] Ed) y)‖ ≤
        Real.sqrt Lam_h * ((2 / r_low) * ‖y‖) := by
      have ha : ‖M₀.symm ((T₀.linear : Ed →ₗ[ℝ] Ed) y)‖ ≤
          Real.sqrt Lam_h * ‖(T₀.linear : Ed →ₗ[ℝ] Ed) y‖ :=
        (M₀.symm.toContinuousLinearMap.le_opNorm ((T₀.linear : Ed →ₗ[ℝ] Ed) y)).trans
          (mul_le_mul_of_nonneg_right hM₀i_norm (norm_nonneg _))
      have hb : ‖(T₀.linear : Ed →ₗ[ℝ] Ed) y‖ ≤ (2 / r_low) * ‖y‖ :=
        ((T₀.linear : Ed →ₗ[ℝ] Ed).toContinuousLinearMap.le_opNorm y).trans
          (mul_le_mul_of_nonneg_right hT₀_norm (norm_nonneg y))
      exact ha.trans (mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg _))
    calc ρ⁻¹ * ‖M₀.symm ((T₀.linear : Ed →ₗ[ℝ] Ed) y)‖
        ≤ ρ⁻¹ * (Real.sqrt Lam_h * ((2 / r_low) * ‖y‖)) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hρ_pos.le)
      _ = ρ⁻¹ * Real.sqrt Lam_h * (2 / r_low) * ‖y‖ := by ring
  have hz_ball : z ∈ Metric.closedBall (0 : Ed) (s_star / 2) := by
    rw [mem_closedBall_zero_iff]
    have hyn : ‖y‖ ≤ (s_star / 2) * ρ * r_low / (2 * Real.sqrt Lam_h) := mem_closedBall_zero_iff.mp hy
    calc ‖z‖ ≤ ρ⁻¹ * Real.sqrt Lam_h * (2 / r_low) *
            ((s_star / 2) * ρ * r_low / (2 * Real.sqrt Lam_h)) :=
          hz_norm.trans (mul_le_mul_of_nonneg_left hyn (by positivity))
      _ = s_star / 2 := by
          field_simp [hρ_pos.ne', hr_low.ne', (Real.sqrt_pos.mpr hLam_pos).ne']
  have hv₁_le : v₁ z ≤ C_q * ‖z‖ ^ 2 := hv₁_quad z hz_ball
  rw [hv₁_eq_u z, hT₁z] at hv₁_le
  have hα₀_inv_le : α₀⁻¹ ≤ (δ_s / r_m) ^ 2 := by
    have h1 : α₀⁻¹ = d₀ ^ ((2 : ℝ) / ((d + 1 : ℕ) : ℝ)) := by
      rw [hα₀_eq, neg_div, Real.rpow_neg hd₀_pos.le, inv_inv]
    rw [h1]
    calc d₀ ^ ((2 : ℝ) / ((d + 1 : ℕ) : ℝ))
        ≤ ((δ_s / r_m) ^ (d + 1)) ^ ((2 : ℝ) / ((d + 1 : ℕ) : ℝ)) :=
          Real.rpow_le_rpow hd₀_pos.le hd₀_le (by positivity)
      _ = (δ_s / r_m) ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
            mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)), Real.rpow_two]
  have hu_le : u y ≤ (ρ ^ 2 * α₀⁻¹) * (C_q * ‖z‖ ^ 2) := by
    have hm := mul_le_mul_of_nonneg_left hv₁_le (show (0 : ℝ) ≤ ρ ^ 2 * α₀⁻¹ by positivity)
    have hL : (ρ ^ 2 * α₀⁻¹) * (α₀ / ρ ^ 2 * u y) = u y := by field_simp [hρ_pos.ne', hα₀_pos.ne']
    rwa [hL] at hm
  have hz_sq : ‖z‖ ^ 2 ≤ (ρ⁻¹) ^ 2 * Lam_h * (2 / r_low) ^ 2 * ‖y‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg z) hz_norm 2
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hLam_pos.le] at h1; exact h1
  calc u y ≤ (ρ ^ 2 * α₀⁻¹) * (C_q * ((ρ⁻¹) ^ 2 * Lam_h * (2 / r_low) ^ 2 * ‖y‖ ^ 2)) :=
        hu_le.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz_sq hCq_pos.le) (by positivity))
    _ = α₀⁻¹ * (C_q * Lam_h * (2 / r_low) ^ 2 * ‖y‖ ^ 2) := by field_simp [hρ_pos.ne']
    _ ≤ (δ_s / r_m) ^ 2 * (C_q * Lam_h * (2 / r_low) ^ 2 * ‖y‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hα₀_inv_le (by positivity)
    _ = ((δ_s / r_m) ^ 2 * C_q * Lam_h * (2 / r_low) ^ 2) * ‖y‖ ^ 2 := by ring

set_option maxHeartbeats 800000 in
/-- **Step 0 section normalization + Caffarelli quadratic upper bound**:
given dimension `d + 1` and a Lipschitz constant `K_g ≥ 0` for the Monge–Ampère density `g` around
`g(0) = 1`, there exists a universal small radius `δ_s ∈ (0, 1/2]`, and for every `r_low > 0`
there exist `r_unif > 0` and `C_unif > 0`, such that any globally convex `C¹` function `u` with
`u 0 = 0`, `∇ u 0 = 0`, `MA_u = g · vol`, `|g y - 1| ≤ K_g ‖y‖` on `ball 0 1`, and a section
`ball 0 r_low ⊆ {y ∈ ball 0 1 | u y < h₀} ⊆ ball 0 δ_s` (`h₀ > 0`) satisfies
`u y ≤ C_unif * ‖y‖²` for all `y ∈ closedBall 0 r_unif`. -/
theorem exists_quad_upper_of_small_section (d : ℕ) {K_g : ℝ} (hKg : 0 ≤ K_g) :
    ∃ δ_s : ℝ, 0 < δ_s ∧ δ_s ≤ 1 / 2 ∧
      ∀ {r_low : ℝ}, 0 < r_low →
        ∃ (r_unif C_unif : ℝ), 0 < r_unif ∧ 0 < C_unif ∧
          ∀ {u g : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} {h₀ : ℝ},
            0 < h₀ →
            ConvexOn ℝ Set.univ u →
            ContDiff ℝ 1 u →
            u 0 = 0 →
            ∇ u 0 = 0 →
            TauCeti.mongeAmpereMeasure (volume : Measure (EuclideanSpace ℝ (Fin (d + 1))))
                (fun y => (u y : EReal)) =
              (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).withDensity
                (fun y => ENNReal.ofReal (g y)) →
            (∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, |g y - 1| ≤ K_g * ‖y‖) →
            Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) r_low ⊆
              {y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 | u y < h₀} →
            {y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 | u y < h₀} ⊆
              Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) δ_s →
            ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) r_unif,
              u y ≤ C_unif * ‖y‖ ^ 2 := by
  let Ed := EuclideanSpace ℝ (Fin (d + 1))
  -- Step A: Gather all universal dimension-dependent constants BEFORE choosing `τ` and `δ_s`.
  obtain ⟨δ_star, η_star, s_star, C_q, hδ_star, hη_star, hs_star, _, hCq_pos, hIter⟩ :=
    exists_quad_upper_of_near_quadratic_mongeAmpere d
  obtain ⟨r_m_raw, hr_m_raw, hAffNorm⟩ :=
    TauCeti.exists_affineEquiv_ball_subset_image_subset_ball Ed
  set r_m : ℝ := min r_m_raw 1
  have hr_m_pos : 0 < r_m := lt_min hr_m_raw one_pos
  obtain ⟨C_vol_nn, hC_vol⟩ := TauCeti.exists_mul_measure_sq_le_mul_ofReal_pow
    (volume : Measure Ed) (E := Ed)
  let Bvol : ℝ := (volume (Metric.ball (0 : Ed) 1)).toReal
  have hBvol_pos : 0 < Bvol :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : Ed) one_pos).ne' measure_ball_lt_top.ne
  -- Universal lower bound `c_m > 0` on `-w₀ z₀` (via `hC_vol` with `lam = 1/2` and `vol(Ω₀) ≥ r_m^{d+1} Bvol`).
  let C_vol_pos : ℝ := max 1 (C_vol_nn : ℝ)
  have hC_vol_pos : 0 < C_vol_pos := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let c_m : ℝ := ((1 / 2 : ℝ) * (r_m ^ (d + 1) * Bvol) ^ 2 / C_vol_pos) ^ (((d + 1 : ℕ) : ℝ)⁻¹)
  have hcm_pos : 0 < c_m := by dsimp only [c_m]; positivity
  -- Universal boundary distance `d_m > 0` for `z₀` in `Ω₀` (with `MA_{w₀}(Ω₀) ≤ (3/2) Bvol`).
  let d_m : ℝ := c_m ^ (d + 1) / ((3 / 2 : ℝ) * 2 ^ (d + 2) * 2 ^ d)
  have hdm_pos : 0 < d_m := by dsimp only [d_m]; positivity
  -- Universal Aleksandrov boundary-collar constant `C_alg` for `w₀` on `frontier D`.
  let C_alg : ℝ := ((3 / 2 : ℝ) * 2 ^ (d + 2) * 2 ^ d * 2) ^ (((d + 1 : ℕ) : ℝ)⁻¹)
  have hCalg_pos : 0 < C_alg := by dsimp only [C_alg]; positivity
  -- Universal interior `C²`/`C³` bounds for `h` near `z₀` from Section 2.
  obtain ⟨C_h, r_h, lam_h, Lam_h, C₃_h, hCh_pos, hrh_pos, hlam_pos, hlam_le1, hLam_ge1, hC3_nn, hIntBnd⟩ :=
    exists_unit_det_zero_bdry_interior_bounds d hcm_pos
  have hLam_pos : 0 < Lam_h := lt_of_lt_of_le zero_lt_one hLam_ge1
  -- Choose universal rescaling radius `ρ > 0` so Taylor remainder `≤ δ_star / 3`.
  let ρ : ℝ := min ((r_h / 4) * Real.sqrt lam_h)
    (δ_star * lam_h * Real.sqrt lam_h / (3 * (C₃_h + 1)))
  have hρ_pos : 0 < ρ := lt_min (by positivity) (by positivity)
  have hρ_ball : ρ * (Real.sqrt lam_h)⁻¹ ≤ r_h / 4 := by
    have h1 : ρ ≤ (r_h / 4) * Real.sqrt lam_h := min_le_left _ _
    calc ρ * (Real.sqrt lam_h)⁻¹ ≤ ((r_h / 4) * Real.sqrt lam_h) * (Real.sqrt lam_h)⁻¹ :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = r_h / 4 := mul_inv_cancel_right₀ (Real.sqrt_pos.mpr hlam_pos).ne' _
  have hρ_tay : C₃_h * ((Real.sqrt lam_h)⁻¹) ^ 3 * ρ ≤ δ_star / 3 := by
    have h1 : ρ ≤ δ_star * lam_h * Real.sqrt lam_h / (3 * (C₃_h + 1)) := min_le_right _ _
    have hsq : Real.sqrt lam_h ^ 2 = lam_h := Real.sq_sqrt hlam_pos.le
    have hne : Real.sqrt lam_h ≠ 0 := (Real.sqrt_pos.mpr hlam_pos).ne'
    have hnum : δ_star * lam_h * Real.sqrt lam_h = δ_star * Real.sqrt lam_h ^ 3 := by
      rw [pow_succ, hsq]; ring
    calc C₃_h * ((Real.sqrt lam_h)⁻¹) ^ 3 * ρ
        ≤ (C₃_h + 1) * ((Real.sqrt lam_h)⁻¹) ^ 3 *
            (δ_star * lam_h * Real.sqrt lam_h / (3 * (C₃_h + 1))) := by
          have h2 : C₃_h * ((Real.sqrt lam_h)⁻¹) ^ 3 ≤ (C₃_h + 1) * ((Real.sqrt lam_h)⁻¹) ^ 3 :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          exact (mul_le_mul_of_nonneg_right h2 hρ_pos.le).trans
            (mul_le_mul_of_nonneg_left h1 (by positivity))
      _ = δ_star / 3 := by
          rw [hnum]; field_simp [hne, show C₃_h + 1 ≠ 0 by positivity]
  -- Choose universal comparison tolerance `E_star > 0`.
  let E_star : ℝ := min (c_m / 4) (min (δ_star * ρ ^ 2 / 6)
    (min ((δ_star * ρ * Real.sqrt lam_h) ^ 2 / (144 * Lam_h)) (Lam_h * (r_h / 4) ^ 2 / 16)))
  have hE_pos : 0 < E_star := lt_min (by positivity) (lt_min (by positivity)
    (lt_min (by positivity) (by positivity)))
  -- Choose universal inner approximation parameter `τ ∈ (0, 1/4)`.
  let τ : ℝ := min (1 / 8) (min (d_m / 4) ((E_star / (2 * C_alg)) ^ (d + 1)))
  have hτ_pos : 0 < τ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hτ_lt : τ < 1 / 4 := (min_le_left _ _).trans_lt (by norm_num)
  have hτ_dm : τ ≤ d_m / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hμτ_le : C_alg * τ ^ (((d + 1 : ℕ) : ℝ)⁻¹) ≤ E_star / 2 := by
    have h1 : τ ≤ (E_star / (2 * C_alg)) ^ (d + 1) := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : τ ^ (((d + 1 : ℕ) : ℝ)⁻¹) ≤ E_star / (2 * C_alg) := by
      calc τ ^ (((d + 1 : ℕ) : ℝ)⁻¹)
          ≤ ((E_star / (2 * C_alg)) ^ (d + 1)) ^ (((d + 1 : ℕ) : ℝ)⁻¹) :=
            Real.rpow_le_rpow hτ_pos.le h1 (by positivity)
        _ = E_star / (2 * C_alg) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
              mul_inv_cancel₀ (by positivity), Real.rpow_one]
    calc C_alg * τ ^ (((d + 1 : ℕ) : ℝ)⁻¹) ≤ C_alg * (E_star / (2 * C_alg)) :=
          mul_le_mul_of_nonneg_left h2 hCalg_pos.le
      _ = E_star / 2 := by field_simp [hCalg_pos.ne']
  -- Choose `δ_s ∈ (0, 1/2]` depending ONLY on `(d, K_g)`.
  let δ_s : ℝ := min (1 / 2) (min (1 / (2 * (K_g + 1)))
    (min (E_star / (4 * C_h * (K_g + 1)))
      (η_star * r_m * Real.sqrt lam_h / (2 * (K_g + 1) * ρ))))
  have hδs_pos : 0 < δ_s := lt_min (by norm_num) (lt_min (by positivity)
    (lt_min (by positivity) (by positivity)))
  have hδs_le : δ_s ≤ 1 / 2 := min_le_left _ _
  refine ⟨δ_s, hδs_pos, hδs_le, fun {r_low} hr_low => ?_⟩
  let r_unif : ℝ := (s_star / 2) * ρ * r_low / (2 * Real.sqrt Lam_h)
  let C_unif : ℝ := (δ_s / r_m) ^ 2 * C_q * Lam_h * (2 / r_low) ^ 2
  refine ⟨r_unif, C_unif, by positivity, by positivity, ?_⟩
  intro u g h₀ hh₀ hu_conv hu_cd hu0 hgrad0 hMA hg_lip hS_lo hS_hi
  -- Section `S = {y ∈ ball 0 1 | u y < h₀}` normalized to `ball 0 r_m ⊆ Ω₀ ⊆ ball 0 1`.
  let S : Set Ed := {y ∈ Metric.ball (0 : Ed) 1 | u y < h₀}
  have hS_open : IsOpen S := hu_cd.continuous.isOpen_preimage _ isOpen_Iio |> fun h1 =>
    isOpen_ball.inter h1
  have hS_conv : Convex ℝ S := by
    have hS_eq : S = Metric.ball (0 : Ed) 1 ∩ {y | y ∈ Set.univ ∧ u y < h₀} := by
      ext y; simp [S]
    rw [hS_eq]
    exact (convex_ball (0 : Ed) 1).inter (hu_conv.convex_lt h₀)
  have hS_bdd : Bornology.IsBounded S := isBounded_ball.subset (fun _ hy => hy.1)
  have h0S : (0 : Ed) ∈ S := ⟨mem_ball_self one_pos, by rw [hu0]; exact hh₀⟩
  have hu_nn : ∀ y : Ed, 0 ≤ u y := fun y => by
    have h1 := PaperLib.MongeAmpere.inner_grad_le_sub_of_convex hu_conv (hu_cd.differentiable one_ne_zero 0) (y := y)
    rw [hgrad0, inner_zero_left, hu0, sub_zero] at h1; exact h1
  obtain ⟨T₀, hT₀_in_raw, hT₀_out⟩ := hAffNorm S hS_conv hS_bdd ⟨0, hS_open.interior_eq.symm ▸ h0S⟩
  have hT₀_in : Metric.ball (0 : Ed) r_m ⊆ T₀ '' S :=
    (Metric.ball_subset_ball (min_le_left _ _)).trans hT₀_in_raw
  let Ω₀ : Set Ed := T₀.symm ⁻¹' S
  have hΩ₀_eq : Ω₀ = T₀ '' S := (T₀.toEquiv.image_eq_preimage_symm S).symm
  have hΩ₀_in : Metric.ball (0 : Ed) r_m ⊆ Ω₀ := hΩ₀_eq ▸ hT₀_in
  have hΩ₀_out : Ω₀ ⊆ Metric.ball (0 : Ed) 1 := hΩ₀_eq ▸ hT₀_out
  have hΩ₀_open : IsOpen Ω₀ := hS_open.preimage T₀.symm.continuous_of_finiteDimensional
  have hΩ₀_conv : Convex ℝ Ω₀ := hS_conv.affine_preimage (T₀.symm : Ed →ᵃ[ℝ] Ed)
  have hΩ₀_bdd : Bornology.IsBounded Ω₀ := isBounded_ball.subset hΩ₀_out
  -- Linear norm & determinant estimates for `T₀` and `T₀.symm`.
  have hT₀symm_norm : ‖(T₀.symm.linear : Ed →ₗ[ℝ] Ed).toContinuousLinearMap‖ ≤ 2 * δ_s / r_m := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    by_cases hv : v = 0
    · subst hv; simp
    · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hstep : ∀ t : ℝ, 0 < t → t < 1 →
          t * ‖(T₀.symm.linear : Ed →ₗ[ℝ] Ed) v‖ ≤ (2 * δ_s / r_m) * ‖v‖ := fun t ht0 ht1 => by
        set w : Ed := (t * r_m / ‖v‖) • v
        have hwΩ : w ∈ Ω₀ := hΩ₀_in (by
          rw [mem_ball_zero_iff]; dsimp only [w]
          rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hvn.ne']; nlinarith)
        have h0Ω : (0 : Ed) ∈ Ω₀ := hΩ₀_in (mem_ball_self hr_m_pos)
        have hdiff : (T₀.symm.linear : Ed →ₗ[ℝ] Ed) w = T₀.symm w - T₀.symm 0 := by
          simpa using (T₀.symm : Ed →ᵃ[ℝ] Ed).linear_apply_vsub w 0
        have h1 : ‖T₀.symm w‖ < δ_s := mem_ball_zero_iff.mp (hS_hi hwΩ)
        have h2 : ‖T₀.symm 0‖ < δ_s := mem_ball_zero_iff.mp (hS_hi h0Ω)
        have h3 : ‖(T₀.symm.linear : Ed →ₗ[ℝ] Ed) w‖ ≤ 2 * δ_s := by
          rw [hdiff]; exact (norm_sub_le _ _).trans (by linarith)
        have hw_eq : ‖(T₀.symm.linear : Ed →ₗ[ℝ] Ed) w‖ =
            (t * r_m / ‖v‖) * ‖(T₀.symm.linear : Ed →ₗ[ℝ] Ed) v‖ := by
          dsimp only [w]; rw [map_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
        rw [hw_eq] at h3
        have hm := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ ‖v‖ / r_m by positivity)
        have hl : (‖v‖ / r_m) * ((t * r_m / ‖v‖) * ‖(T₀.symm.linear : Ed →ₗ[ℝ] Ed) v‖) =
            t * ‖(T₀.symm.linear : Ed →ₗ[ℝ] Ed) v‖ := by field_simp [hr_m_pos.ne', hvn.ne']
        have hr : (‖v‖ / r_m) * (2 * δ_s) = (2 * δ_s / r_m) * ‖v‖ := by ring
        linarith
      have hlim : Tendsto (fun t : ℝ => t * ‖(T₀.symm.linear : Ed →ₗ[ℝ] Ed) v‖) (𝓝[<] 1)
          (𝓝 (1 * ‖(T₀.symm.linear : Ed →ₗ[ℝ] Ed) v‖)) :=
        (continuous_id.mul continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      rw [one_mul] at hlim
      exact le_of_tendsto hlim (Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one)
        fun t ht => hstep t ht.1 ht.2)
  have hT₀_norm : ‖(T₀.linear : Ed →ₗ[ℝ] Ed).toContinuousLinearMap‖ ≤ 2 / r_low := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    by_cases hv : v = 0
    · subst hv; simp
    · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hstep : ∀ t : ℝ, 0 < t → t < 1 →
          t * ‖(T₀.linear : Ed →ₗ[ℝ] Ed) v‖ ≤ (2 / r_low) * ‖v‖ := fun t ht0 ht1 => by
        set w : Ed := (t * r_low / ‖v‖) • v
        have hwS : w ∈ S := hS_lo (by
          rw [mem_ball_zero_iff]; dsimp only [w]
          rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hvn.ne']
          nlinarith)
        have hdiff : (T₀.linear : Ed →ₗ[ℝ] Ed) w = T₀ w - T₀ 0 := by
          simpa using (T₀ : Ed →ᵃ[ℝ] Ed).linear_apply_vsub w 0
        have h1 : ‖T₀ w‖ < 1 := mem_ball_zero_iff.mp (hT₀_out (mem_image_of_mem T₀ hwS))
        have h2 : ‖T₀ 0‖ < 1 := mem_ball_zero_iff.mp (hT₀_out (mem_image_of_mem T₀ h0S))
        have h3 : ‖(T₀.linear : Ed →ₗ[ℝ] Ed) w‖ ≤ 2 := by
          rw [hdiff]; exact (norm_sub_le _ _).trans (by linarith)
        have hw_eq : ‖(T₀.linear : Ed →ₗ[ℝ] Ed) w‖ = (t * r_low / ‖v‖) * ‖(T₀.linear : Ed →ₗ[ℝ] Ed) v‖ := by
          dsimp only [w]; rw [map_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
        rw [hw_eq] at h3
        have hm := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ ‖v‖ / r_low by positivity)
        have hl : (‖v‖ / r_low) * ((t * r_low / ‖v‖) * ‖(T₀.linear : Ed →ₗ[ℝ] Ed) v‖) =
            t * ‖(T₀.linear : Ed →ₗ[ℝ] Ed) v‖ := by field_simp [hr_low.ne', hvn.ne']
        have hr : (‖v‖ / r_low) * 2 = (2 / r_low) * ‖v‖ := by ring
        linarith
      have hlim : Tendsto (fun t : ℝ => t * ‖(T₀.linear : Ed →ₗ[ℝ] Ed) v‖) (𝓝[<] 1)
          (𝓝 (1 * ‖(T₀.linear : Ed →ₗ[ℝ] Ed) v‖)) :=
        (continuous_id.mul continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      rw [one_mul] at hlim
      exact le_of_tendsto hlim (Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one)
        fun t ht => hstep t ht.1 ht.2)
  set d₀ : ℝ := |LinearMap.det (T₀.symm.linear : Ed →ₗ[ℝ] Ed)|
  have hd₀_pos : 0 < d₀ := abs_pos.mpr fun h0 => by
    have hmul : LinearMap.det ((T₀.symm.linear : Ed →ₗ[ℝ] Ed).comp (T₀.linear : Ed →ₗ[ℝ] Ed)) = 1 := by
      have : (T₀.symm.linear : Ed →ₗ[ℝ] Ed).comp (T₀.linear : Ed →ₗ[ℝ] Ed) = LinearMap.id :=
        LinearMap.ext fun v => T₀.linear.symm_apply_apply v
      rw [this, LinearMap.det_id]
    rw [LinearMap.det_comp, h0, zero_mul] at hmul; exact zero_ne_one hmul
  have hd₀_le : d₀ ≤ (δ_s / r_m) ^ (d + 1) := by
    have hvol_S : volume S = ENNReal.ofReal d₀ * volume Ω₀ := by
      rw [← Measure.addHaar_image_affineEquiv volume T₀.symm Ω₀]
      have himg : T₀.symm '' Ω₀ = S := image_preimage_eq S T₀.symm.surjective
      rw [himg]
    have hlo_Ω : ENNReal.ofReal (r_m ^ (d + 1)) * volume (Metric.ball (0 : Ed) 1) ≤ volume Ω₀ := by
      have := Measure.addHaar_ball (volume : Measure Ed) (0 : Ed) hr_m_pos.le
      rw [finrank_euclideanSpace_fin] at this
      exact this.symm.trans_le (measure_mono hΩ₀_in)
    have hhi_S : volume S ≤ ENNReal.ofReal (δ_s ^ (d + 1)) * volume (Metric.ball (0 : Ed) 1) := by
      have := Measure.addHaar_ball (volume : Measure Ed) (0 : Ed) hδs_pos.le
      rw [finrank_euclideanSpace_fin] at this
      exact (measure_mono hS_hi).trans this.le
    have h1 : ENNReal.ofReal (d₀ * r_m ^ (d + 1)) * volume (Metric.ball (0 : Ed) 1) ≤
        ENNReal.ofReal (δ_s ^ (d + 1)) * volume (Metric.ball (0 : Ed) 1) := by
      rw [ENNReal.ofReal_mul hd₀_pos.le, mul_assoc]
      exact (mul_le_mul_right hlo_Ω _).trans (hvol_S ▸ hhi_S)
    have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne) h1
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (by positivity)] at h2
    have h3 := le_of_mul_le_mul_right h2 hBvol_pos
    rw [div_pow, le_div_iff₀ (pow_pos hr_m_pos _)]; exact h3
  -- Define normalized potential `w₀(z) = α₀ * (u (T₀.symm z) - h₀)` with `α₀ = d₀^(-2/(d+1))`.
  set α₀ : ℝ := d₀ ^ (-(2 : ℝ) / ((d + 1 : ℕ) : ℝ))
  have hα₀_pos : 0 < α₀ := Real.rpow_pos_of_pos hd₀_pos _
  have hα₀_pow : α₀ ^ (d + 1) = d₀⁻¹ ^ 2 := by
    dsimp only [α₀]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hd₀_pos.le,
      div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)),
      Real.rpow_neg hd₀_pos.le, Real.rpow_two, inv_pow]
  let w₀ : Ed → ℝ := fun z => α₀ * (u (T₀.symm z) - h₀)
  have hw₀_conv : ConvexOn ℝ Set.univ w₀ := by
    have h1 : ConvexOn ℝ Set.univ (fun z : Ed => u (T₀.symm z)) :=
      convexOn_comp_affineEquiv T₀.symm hu_conv
    have h2 : ConvexOn ℝ Set.univ (fun z : Ed => u (T₀.symm z) - h₀) :=
      h1.sub (concaveOn_const h₀ convex_univ)
    exact convexOn_const_mul hα₀_pos.le h2
  have hw₀_cont : Continuous w₀ :=
    continuous_const.mul ((hu_cd.continuous.comp T₀.symm.continuous_of_finiteDimensional).sub continuous_const)
  have hw₀_fr : ∀ z ∈ frontier Ω₀, w₀ z = 0 := fun z hz => by
    have hfr_S : T₀.symm z ∈ frontier S := by
      let hH := (AffineEquiv.toContinuousAffineEquiv T₀.symm).toHomeomorph
      have hpre : Ω₀ = hH ⁻¹' S := rfl
      rw [hpre, ← hH.preimage_frontier S] at hz
      exact hz
    have hu_eq : u (T₀.symm z) = h₀ := by
      have hS_cl_1 : closure S ⊆ Metric.ball (0 : Ed) 1 :=
        (closure_mono hS_hi).trans (closure_ball_subset_closedBall.trans
          (closedBall_subset_ball (by linarith)))
      have hz1 : T₀.symm z ∈ Metric.ball (0 : Ed) 1 := hS_cl_1 hfr_S.1
      have hle : u (T₀.symm z) ≤ h₀ := by
        obtain ⟨seq, hsm, hsl⟩ := mem_closure_iff_seq_limit.mp hfr_S.1
        exact le_of_tendsto (hu_cd.continuous.continuousAt.tendsto.comp hsl)
          (Eventually.of_forall fun k => (hsm k).2.le)
      have hge : h₀ ≤ u (T₀.symm z) := by
        by_contra hlt; push Not at hlt
        exact hfr_S.2 (hS_open.interior_eq.symm ▸ ⟨hz1, hlt⟩)
      linarith
    simp [w₀, hu_eq]
  have hw₀_ge_z₀ : ∀ z : Ed, w₀ (T₀ 0) ≤ w₀ z := fun z => by
    simp only [w₀, AffineEquiv.symm_apply_apply, hu0]
    exact mul_le_mul_of_nonneg_left (by linarith [hu_nn (T₀.symm z)]) hα₀_pos.le
  set z₀ : Ed := T₀ 0
  have hz₀Ω : z₀ ∈ Ω₀ := by simp [Ω₀, z₀, h0S]
  -- Monge–Ampère measure of `w₀` on any open subset `U ⊆ Ω₀`.
  set ε₀ : ℝ := K_g * δ_s
  have hε₀_nn : 0 ≤ ε₀ := mul_nonneg hKg hδs_pos.le
  have hε₀_half : ε₀ ≤ 1 / 2 := by
    have h1 : δ_s ≤ 1 / (2 * (K_g + 1)) := (min_le_right _ _).trans (min_le_left _ _)
    calc K_g * δ_s ≤ (K_g + 1) * (1 / (2 * (K_g + 1))) :=
          mul_le_mul (by linarith) h1 hδs_pos.le (by positivity)
      _ = 1 / 2 := by field_simp [show K_g + 1 ≠ 0 by positivity]
  have hg_Ω₀ : ∀ z ∈ Ω₀, 1 - ε₀ ≤ g (T₀.symm z) ∧ g (T₀.symm z) ≤ 1 + ε₀ := fun z hz => by
    have hzS : T₀.symm z ∈ S := hz
    have hnorm : ‖T₀.symm z‖ < δ_s := mem_ball_zero_iff.mp (hS_hi hzS)
    have h1 := hg_lip (T₀.symm z) hzS.1
    have h2 : K_g * ‖T₀.symm z‖ ≤ ε₀ := mul_le_mul_of_nonneg_left hnorm.le hKg
    have h3 := abs_le.mp (h1.trans h2)
    exact ⟨by linarith, by linarith⟩
  have hMA_w₀_global : ∀ {s : Set Ed}, MeasurableSet s →
      TauCeti.mongeAmpereMeasure (volume : Measure Ed) (fun z => (w₀ z : EReal)) s =
        ENNReal.ofReal d₀⁻¹ * ∫⁻ y in T₀.symm '' s, ENNReal.ofReal (g y) ∂volume := by
    intro s hs
    have hw₀_eq : (fun z : Ed => (w₀ z : EReal)) =
        fun z => (α₀ : EReal) * (((fun y => (u y : EReal)) ∘ T₀.symm) z +
          ((inner ℝ z (0 : Ed) + (-h₀) : ℝ) : EReal)) := funext fun z => by
      simp [w₀, inner_zero_right, sub_eq_add_neg, EReal.coe_mul, EReal.coe_add]
    rw [hw₀_eq, TauCeti.mongeAmpereMeasure_mul_of_pos volume _ hα₀_pos, smul_apply, smul_eq_mul,
      TauCeti.mongeAmpereMeasure_add_affine volume _ (0 : Ed) (-h₀),
      TauCeti.mongeAmpereMeasure_comp_affineEquiv_apply volume _ T₀.symm hs,
      finrank_euclideanSpace_fin, hα₀_pow, hMA]
    have hTs_meas : MeasurableSet (T₀.symm '' s) := by
      rw [show T₀.symm '' s = T₀ ⁻¹' s from T₀.symm.toEquiv.image_eq_preimage_symm s]
      exact hs.preimage T₀.continuous_of_finiteDimensional.measurable
    rw [withDensity_apply _ hTs_meas, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    change d₀⁻¹ ^ 2 * d₀ = d₀⁻¹
    field_simp [hd₀_pos.ne']
  have hMA_w₀_ite : ∀ {U : Set Ed}, IsOpen U → Convex ℝ U → U ⊆ Ω₀ →
      ENNReal.ofReal (1 - ε₀) • (volume : Measure Ed).restrict U ≤
        TauCeti.mongeAmpereMeasure (volume : Measure Ed) (fun z => if z ∈ U then (w₀ z : EReal) else ⊤) ∧
      TauCeti.mongeAmpereMeasure (volume : Measure Ed) (fun z => if z ∈ U then (w₀ z : EReal) else ⊤) ≤
        ENNReal.ofReal (1 + ε₀) • (volume : Measure Ed).restrict U := by
    intro U hUo hUc hUsub
    have hite : TauCeti.mongeAmpereMeasure (volume : Measure Ed)
        (fun z => if z ∈ U then (w₀ z : EReal) else ⊤) =
        (TauCeti.mongeAmpereMeasure (volume : Measure Ed) (fun z => (w₀ z : EReal))).restrict U := by
      have h1 := TauCeti.mongeAmpereMeasure_ite_eq_restrict (μ := (volume : Measure Ed))
        hUo hUc (subset_univ U) hw₀_conv
      simpa only [mem_univ, ↓reduceIte] using h1
    rw [hite]
    have hvol_T : ∀ s : Set Ed, volume (T₀.symm '' s) = ENNReal.ofReal d₀ * volume s := fun s =>
      Measure.addHaar_image_affineEquiv volume T₀.symm s
    have hcancel : ENNReal.ofReal d₀⁻¹ * ENNReal.ofReal d₀ = 1 := by
      rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hd₀_pos.ne', ENNReal.ofReal_one]
    constructor
    · refine Measure.le_iff.2 fun s hs => ?_
      rw [smul_apply, smul_eq_mul, Measure.restrict_apply hs, Measure.restrict_apply hs,
        hMA_w₀_global (hs.inter hUo.measurableSet)]
      have hm : MeasurableSet (T₀.symm '' (s ∩ U)) := by
        rw [show T₀.symm '' (s ∩ U) = T₀ ⁻¹' (s ∩ U) from T₀.symm.toEquiv.image_eq_preimage_symm _]
        exact (hs.inter hUo.measurableSet).preimage T₀.continuous_of_finiteDimensional.measurable
      have hle : ENNReal.ofReal (1 - ε₀) * volume (T₀.symm '' (s ∩ U)) ≤
          ∫⁻ y in T₀.symm '' (s ∩ U), ENNReal.ofReal (g y) ∂volume := by
        rw [← setLIntegral_const]
        refine setLIntegral_mono' hm ?_
        rintro _ ⟨z, hz, rfl⟩
        exact ENNReal.ofReal_le_ofReal (hg_Ω₀ z (hUsub hz.2)).1
      calc ENNReal.ofReal (1 - ε₀) * volume (s ∩ U)
          = (ENNReal.ofReal d₀⁻¹ * ENNReal.ofReal d₀) * (ENNReal.ofReal (1 - ε₀) * volume (s ∩ U)) := by
            rw [hcancel, one_mul]
        _ = ENNReal.ofReal d₀⁻¹ * (ENNReal.ofReal (1 - ε₀) * volume (T₀.symm '' (s ∩ U))) := by
            rw [hvol_T]; ring
        _ ≤ ENNReal.ofReal d₀⁻¹ * ∫⁻ y in T₀.symm '' (s ∩ U), ENNReal.ofReal (g y) ∂volume := by gcongr
    · refine Measure.le_iff.2 fun s hs => ?_
      rw [smul_apply, smul_eq_mul, Measure.restrict_apply hs, Measure.restrict_apply hs,
        hMA_w₀_global (hs.inter hUo.measurableSet)]
      have hm : MeasurableSet (T₀.symm '' (s ∩ U)) := by
        rw [show T₀.symm '' (s ∩ U) = T₀ ⁻¹' (s ∩ U) from T₀.symm.toEquiv.image_eq_preimage_symm _]
        exact (hs.inter hUo.measurableSet).preimage T₀.continuous_of_finiteDimensional.measurable
      have hle : ∫⁻ y in T₀.symm '' (s ∩ U), ENNReal.ofReal (g y) ∂volume ≤
          ENNReal.ofReal (1 + ε₀) * volume (T₀.symm '' (s ∩ U)) := by
        rw [← setLIntegral_const]
        refine setLIntegral_mono' hm ?_
        rintro _ ⟨z, hz, rfl⟩
        exact ENNReal.ofReal_le_ofReal (hg_Ω₀ z (hUsub hz.2)).2
      calc ENNReal.ofReal d₀⁻¹ * ∫⁻ y in T₀.symm '' (s ∩ U), ENNReal.ofReal (g y) ∂volume
          ≤ ENNReal.ofReal d₀⁻¹ * (ENNReal.ofReal (1 + ε₀) * volume (T₀.symm '' (s ∩ U))) := by gcongr
        _ = (ENNReal.ofReal d₀⁻¹ * ENNReal.ofReal d₀) * (ENNReal.ofReal (1 + ε₀) * volume (s ∩ U)) := by
            rw [hvol_T]; ring
        _ = ENNReal.ofReal (1 + ε₀) * volume (s ∩ U) := by rw [hcancel, one_mul]
  -- Step B: Depth lower bound `c_m ≤ -w₀ z₀`, boundary distance `d_m ≤ infDist z₀ Ω₀ᶜ`,
  -- and Aleksandrov collar bound on `w₀` near `frontier Ω₀`.
  obtain ⟨hMA_Ω_lo, hMA_Ω_hi⟩ := hMA_w₀_ite hΩ₀_open hΩ₀_conv Subset.rfl
  have hw₀_z₀_le : w₀ z₀ ≤ -c_m := by
    have hlam_half : ((1 / 2 : ℝ≥0) : ℝ≥0∞) • (volume : Measure Ed).restrict Ω₀ ≤
        TauCeti.mongeAmpereMeasure (volume : Measure Ed) (fun z => if z ∈ Ω₀ then (w₀ z : EReal) else ⊤) := by
      refine le_trans ?_ hMA_Ω_lo
      gcongr
      rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal (by norm_num; linarith)
    have hcv := hC_vol Ω₀ w₀ (1 / 2 : ℝ≥0) (-w₀ z₀) hΩ₀_open hΩ₀_bdd (hw₀_conv.subset (subset_univ _) hΩ₀_conv)
      hw₀_cont.continuousOn (fun z hz => (hw₀_fr z hz).le)
      (fun z _ => by linarith [hw₀_ge_z₀ z]) hlam_half
    rw [finrank_euclideanSpace_fin] at hcv
    have hvol_lo : ENNReal.ofReal (r_m ^ (d + 1)) * volume (Metric.ball (0 : Ed) 1) ≤ volume Ω₀ := by
      have := Measure.addHaar_ball (volume : Measure Ed) (0 : Ed) hr_m_pos.le
      rw [finrank_euclideanSpace_fin] at this
      exact this.symm.trans_le (measure_mono hΩ₀_in)
    have h1 : ENNReal.ofReal ((1 / 2 : ℝ) * (r_m ^ (d + 1) * Bvol) ^ 2) ≤
        ENNReal.ofReal (C_vol_pos * (-w₀ z₀) ^ (d + 1)) := by
      have hsq : ENNReal.ofReal ((r_m ^ (d + 1) * Bvol) ^ 2) ≤ volume Ω₀ ^ 2 := by
        have hB : ENNReal.ofReal Bvol = volume (Metric.ball (0 : Ed) 1) :=
          ENNReal.ofReal_toReal measure_ball_lt_top.ne
        rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_mul (by positivity), hB]
        exact pow_le_pow_left hvol_lo 2
      have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_coe_nnreal]; norm_num
      have hC_le : (C_vol_nn : ℝ≥0∞) ≤ ENNReal.ofReal C_vol_pos := by
        rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
      have hnn_w : 0 ≤ -w₀ z₀ := by
        have hlt : u (T₀.symm z₀) < h₀ := hz₀Ω.2
        dsimp only [w₀]; nlinarith [hα₀_pos]
      calc ENNReal.ofReal ((1 / 2 : ℝ) * (r_m ^ (d + 1) * Bvol) ^ 2)
          = ((1 / 2 : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal ((r_m ^ (d + 1) * Bvol) ^ 2) := by
            rw [ENNReal.ofReal_mul (by norm_num), hhalf]
        _ ≤ ((1 / 2 : ℝ≥0) : ℝ≥0∞) * volume Ω₀ ^ 2 := mul_le_mul_right hsq _
        _ ≤ (C_vol_nn : ℝ≥0∞) * ENNReal.ofReal (-w₀ z₀) ^ (d + 1) := hcv
        _ ≤ ENNReal.ofReal C_vol_pos * ENNReal.ofReal ((-w₀ z₀) ^ (d + 1)) := by
            rw [ENNReal.ofReal_pow hnn_w]; exact mul_le_mul_left hC_le _
        _ = ENNReal.ofReal (C_vol_pos * (-w₀ z₀) ^ (d + 1)) := (ENNReal.ofReal_mul hC_vol_pos.le).symm
    have h2 : (1 / 2 : ℝ) * (r_m ^ (d + 1) * Bvol) ^ 2 ≤ C_vol_pos * (-w₀ z₀) ^ (d + 1) := by
      have := (ENNReal.ofReal_le_ofReal_iff (by
        have hlt : u (T₀.symm z₀) < h₀ := hz₀Ω.2
        have : 0 ≤ -w₀ z₀ := by dsimp only [w₀]; nlinarith [hα₀_pos]
        positivity)).mp h1
      exact this
    have hcm_pow : c_m ^ (d + 1) = (1 / 2 : ℝ) * (r_m ^ (d + 1) * Bvol) ^ 2 / C_vol_pos := by
      dsimp only [c_m]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), inv_mul_cancel₀ (by positivity),
        Real.rpow_one]
    have hpow_le : c_m ^ (d + 1) ≤ (-w₀ z₀) ^ (d + 1) := by
      rw [hcm_pow, div_le_iff₀ hC_vol_pos]; linarith
    have hnn_w : 0 ≤ -w₀ z₀ := by
      have hlt : u (T₀.symm z₀) < h₀ := hz₀Ω.2
      dsimp only [w₀]; nlinarith [hα₀_pos]
    have hle := le_of_pow_le_pow_left₀ (Nat.succ_ne_zero d) hnn_w hpow_le
    linarith
  have halek_w₀ : ∀ z ∈ Ω₀, (-w₀ z) ^ (d + 1) ≤
      ((3 / 2 : ℝ) * 2 ^ (d + 2) * 2 ^ d) * Metric.infDist z Ω₀ᶜ := fun z hz => by
    have hmax := TauCeti.ofReal_neg_pow_mul_addHaar_ball_le_mul_mongeAmpereMeasure
      (volume : Measure Ed) hΩ₀_open hΩ₀_bdd (hw₀_conv.subset (subset_univ _) hΩ₀_conv)
      hw₀_cont.continuousOn (fun y hy => (hw₀_fr y hy).ge) hz
    rw [finrank_euclideanSpace_fin] at hmax
    have hMA_le : TauCeti.mongeAmpereMeasure (volume : Measure Ed)
        (fun y => if y ∈ Ω₀ then (w₀ y : EReal) else ⊤) Ω₀ ≤
        ENNReal.ofReal (3 / 2 : ℝ) * volume (Metric.ball (0 : Ed) 1) := by
      calc _ ≤ (ENNReal.ofReal (1 + ε₀) • (volume : Measure Ed).restrict Ω₀) Ω₀ :=
            Measure.le_iff'.1 hMA_Ω_hi Ω₀
        _ = ENNReal.ofReal (1 + ε₀) * volume Ω₀ := by rw [smul_apply, smul_eq_mul, Measure.restrict_apply_self]
        _ ≤ ENNReal.ofReal (3 / 2 : ℝ) * volume (Metric.ball (0 : Ed) 1) :=
            mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) (measure_mono hΩ₀_out)
    have hdiam : Metric.diam Ω₀ ≤ 2 :=
      (Metric.diam_mono hΩ₀_out isBounded_ball).trans ((Metric.diam_ball zero_le_one).trans_eq (mul_one 2))
    have hdiam_pow : Metric.diam Ω₀ ^ d * Metric.infDist z Ω₀ᶜ ≤ 2 ^ d * Metric.infDist z Ω₀ᶜ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ Metric.diam_nonneg hdiam d) Metric.infDist_nonneg
    have h2pow : (2 : ℝ≥0∞) ^ (d + 1 + 1) = ENNReal.ofReal (2 ^ (d + 2) : ℝ) := by
      rw [show d + 1 + 1 = d + 2 by omega, ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2),
        ENNReal.ofReal_ofNat]
    have hle1 : ENNReal.ofReal (-w₀ z) ^ (d + 1) * volume (Metric.ball (0 : Ed) 1) ≤
        ENNReal.ofReal (((3 / 2 : ℝ) * 2 ^ (d + 2) * 2 ^ d) * Metric.infDist z Ω₀ᶜ) *
          volume (Metric.ball (0 : Ed) 1) := by
      calc ENNReal.ofReal (-w₀ z) ^ (d + 1) * volume (Metric.ball (0 : Ed) 1)
          ≤ 2 ^ (d + 1 + 1) * ENNReal.ofReal (Metric.diam Ω₀ ^ d * Metric.infDist z Ω₀ᶜ) *
              TauCeti.mongeAmpereMeasure volume (fun y => if y ∈ Ω₀ then (w₀ y : EReal) else ⊤) Ω₀ := by
            simpa [Nat.add_sub_cancel] using hmax
        _ ≤ ENNReal.ofReal (2 ^ (d + 2) : ℝ) * ENNReal.ofReal (2 ^ d * Metric.infDist z Ω₀ᶜ) *
              (ENNReal.ofReal (3 / 2 : ℝ) * volume (Metric.ball (0 : Ed) 1)) := by
            rw [h2pow]
            exact mul_le_mul' (mul_le_mul_right (ENNReal.ofReal_le_ofReal hdiam_pow) _) hMA_le
        _ = ENNReal.ofReal (((3 / 2 : ℝ) * 2 ^ (d + 2) * 2 ^ d) * Metric.infDist z Ω₀ᶜ) *
              volume (Metric.ball (0 : Ed) 1) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (mul_nonneg (by positivity) (mul_nonneg (by positivity) Metric.infDist_nonneg))]
            congr 2; ring
    have hw₀_neg : 0 ≤ -w₀ z := by
      have hlt : u (T₀.symm z) < h₀ := hz.2
      dsimp only [w₀]; nlinarith [hα₀_pos]
    have hle2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne) hle1
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hw₀_neg,
      ENNReal.toReal_ofReal (mul_nonneg (by positivity) Metric.infDist_nonneg)] at hle2
    exact le_of_mul_le_mul_right hle2 hBvol_pos
  have hz₀_dist : d_m ≤ Metric.infDist z₀ Ω₀ᶜ := by
    have h1 := halek_w₀ z₀ hz₀Ω
    have hpow : c_m ^ (d + 1) ≤ (-w₀ z₀) ^ (d + 1) :=
      pow_le_pow_left₀ hcm_pos.le (by linarith) (d + 1)
    dsimp only [d_m]
    rw [div_le_iff₀ (by positivity)]
    linarith
  -- Step C: Smooth uniformly convex inner approximation `D` of `Ω₀` and smooth unit-det solution `h`.
  obtain ⟨D, hD_uc, hD_in, hD_cl⟩ :=
    exists_uniformlyConvex_inner_approx hr_m_pos hΩ₀_open hΩ₀_conv hΩ₀_in hΩ₀_out hτ_pos hτ_lt
  have hD_sub_Ω₀ : D ⊆ Ω₀ := subset_closure.trans hD_cl
  have hD_out : D ⊆ Metric.ball (0 : Ed) 1 := hD_sub_Ω₀.trans hΩ₀_out
  have hz₀D : z₀ ∈ D := by
    refine hD_in ⟨(1 - τ)⁻¹ • z₀, ?_, by
      dsimp only; rw [smul_smul, mul_inv_cancel₀ (by linarith), one_smul]⟩
    by_contra hnot
    have h1 : Metric.infDist z₀ Ω₀ᶜ ≤ dist z₀ ((1 - τ)⁻¹ • z₀) := Metric.infDist_le_dist_of_mem hnot
    have hdist : dist z₀ ((1 - τ)⁻¹ • z₀) < d_m := by
      have hsub_smul : z₀ - (1 - τ)⁻¹ • z₀ = (-(τ / (1 - τ))) • z₀ := by
        calc z₀ - (1 - τ)⁻¹ • z₀ = (1 : ℝ) • z₀ - (1 - τ)⁻¹ • z₀ := by rw [one_smul]
          _ = (1 - (1 - τ)⁻¹) • z₀ := (sub_smul _ _ _).symm
          _ = (-(τ / (1 - τ))) • z₀ := by congr 1; field_simp [show 1 - τ ≠ 0 by linarith]; ring
      rw [dist_eq_norm, hsub_smul, norm_smul, Real.norm_eq_abs, abs_neg,
        abs_of_pos (div_pos hτ_pos (by linarith))]
      have hz₀_lt1 : ‖z₀‖ < 1 := mem_ball_zero_iff.mp (hΩ₀_out hz₀Ω)
      have hfrac : τ / (1 - τ) ≤ 2 * τ := by
        rw [div_le_iff₀ (by linarith)]; nlinarith
      calc τ / (1 - τ) * ‖z₀‖ ≤ (2 * τ) * 1 := mul_le_mul hfrac hz₀_lt1.le (norm_nonneg _) (by positivity)
        _ < d_m := by linarith [hτ_dm, hdm_pos]
    linarith
  obtain ⟨h, hh_cd, hh_cont, hh_conv, hh_fr, hh_pd, hh_det, hMA_h, hh_nonpos⟩ :=
    exists_smooth_unit_det_zero_bdry hD_uc
  obtain ⟨hh_lower, hInt_at_z₀⟩ :=
    hIntBnd hD_uc.isOpen hD_uc.convex hD_out hh_cd hh_cont hh_conv hh_fr hh_pd hh_det hMA_h hh_nonpos
  -- Step D: Compare `w₀` and `h` on `D` via Aleksandrov collar on `frontier D` + comparison principle.
  set μ_τ : ℝ := C_alg * τ ^ (((d + 1 : ℕ) : ℝ)⁻¹)
  have hw₀_frD : ∀ y ∈ frontier D, -μ_τ ≤ w₀ y ∧ w₀ y ≤ 0 := fun y hy => by
    have hyΩ : y ∈ Ω₀ := hD_cl hy.1
    have hle0 : w₀ y ≤ 0 := by
      have hlt : u (T₀.symm y) < h₀ := hyΩ.2
      dsimp only [w₀]; nlinarith [hα₀_pos]
    refine ⟨?_, hle0⟩
    have hy_notD : y ∉ D := by rw [hD_uc.isOpen.frontier_eq] at hy; exact hy.2
    have hscaled_not : (1 - τ)⁻¹ • y ∉ Ω₀ := fun hm =>
      hy_notD (hD_in ⟨(1 - τ)⁻¹ • y, hm, by
        dsimp only; rw [smul_smul, mul_inv_cancel₀ (by linarith), one_smul]⟩)
    have hdist_le : Metric.infDist y Ω₀ᶜ ≤ 2 * τ := by
      have hsub_smul : y - (1 - τ)⁻¹ • y = (-(τ / (1 - τ))) • y := by
        calc y - (1 - τ)⁻¹ • y = (1 : ℝ) • y - (1 - τ)⁻¹ • y := by rw [one_smul]
          _ = (1 - (1 - τ)⁻¹) • y := (sub_smul _ _ _).symm
          _ = (-(τ / (1 - τ))) • y := by congr 1; field_simp [show 1 - τ ≠ 0 by linarith]; ring
      calc Metric.infDist y Ω₀ᶜ ≤ dist y ((1 - τ)⁻¹ • y) := Metric.infDist_le_dist_of_mem hscaled_not
        _ = (τ / (1 - τ)) * ‖y‖ := by
            rw [dist_eq_norm, hsub_smul, norm_smul, Real.norm_eq_abs, abs_neg,
              abs_of_pos (div_pos hτ_pos (by linarith))]
        _ ≤ (2 * τ) * 1 := by
            have hfrac : τ / (1 - τ) ≤ 2 * τ := by rw [div_le_iff₀ (by linarith)]; nlinarith
            exact mul_le_mul hfrac (mem_ball_zero_iff.mp (hΩ₀_out hyΩ)).le (norm_nonneg _) (by positivity)
        _ = 2 * τ := mul_one _
    have hpow : (-w₀ y) ^ (d + 1) ≤ μ_τ ^ (d + 1) := by
      have h1 := halek_w₀ y hyΩ
      have hμ_pow : μ_τ ^ (d + 1) = ((3 / 2 : ℝ) * 2 ^ (d + 2) * 2 ^ d * 2) * τ := by
        have hC_pow : C_alg ^ (d + 1) = (3 / 2 : ℝ) * 2 ^ (d + 2) * 2 ^ d * 2 := by
          dsimp only [C_alg]
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
            inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)), Real.rpow_one]
        have hτ_pow : (τ ^ (((d + 1 : ℕ) : ℝ)⁻¹)) ^ (d + 1) = τ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hτ_pos.le,
            inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)), Real.rpow_one]
        dsimp only [μ_τ]; rw [mul_pow, hC_pow, hτ_pow]
      rw [hμ_pow]
      calc (-w₀ y) ^ (d + 1) ≤ ((3 / 2 : ℝ) * 2 ^ (d + 2) * 2 ^ d) * Metric.infDist y Ω₀ᶜ := h1
        _ ≤ ((3 / 2 : ℝ) * 2 ^ (d + 2) * 2 ^ d) * (2 * τ) :=
            mul_le_mul_of_nonneg_left hdist_le (by positivity)
        _ = ((3 / 2 : ℝ) * 2 ^ (d + 2) * 2 ^ d * 2) * τ := by ring
    have hle := le_of_pow_le_pow_left₀ (Nat.succ_ne_zero d) (by dsimp only [μ_τ]; positivity) hpow
    linarith
  obtain ⟨hMA_D_lo, hMA_D_hi⟩ := hMA_w₀_ite hD_uc.isOpen hD_uc.convex hD_sub_Ω₀
  have hw₀_h_close : ∀ z ∈ D, |w₀ z - h z| ≤ E_star := fun z hz => by
    set a_lo : ℝ := (1 - ε₀) ^ (((d + 1 : ℕ) : ℝ)⁻¹)
    set a_hi : ℝ := (1 + ε₀) ^ (((d + 1 : ℕ) : ℝ)⁻¹)
    have ha_lo_pos : 0 < a_lo := Real.rpow_pos_of_pos (by linarith) _
    have ha_hi_pos : 0 < a_hi := Real.rpow_pos_of_pos (by linarith) _
    have ha_lo_pow : a_lo ^ (d + 1) = 1 - ε₀ := by
      dsimp only [a_lo]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith),
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)), Real.rpow_one]
    have ha_hi_pow : a_hi ^ (d + 1) = 1 + ε₀ := by
      dsimp only [a_hi]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith),
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)), Real.rpow_one]
    -- Upper comparison: `w₀ ≤ a_lo * h` on `D`.
    have hup : w₀ z ≤ a_lo * h z := by
      refine TauCeti.le_of_mongeAmpereMeasure_le_of_le_frontier (volume : Measure Ed)
        hD_uc.isOpen hD_uc.isBounded (convexOn_const_mul ha_lo_pos.le hh_conv)
        (hw₀_conv.subset (subset_univ _) hD_uc.convex) (continuousOn_const.mul hh_cont)
        hw₀_cont.continuousOn ?_ (fun y hy => by rw [hh_fr y hy, mul_zero]; exact (hw₀_frD y hy).2) hz
      rw [TauCeti.mongeAmpereMeasure_ite_mul_of_pos volume ha_lo_pos, finrank_euclideanSpace_fin,
        ha_lo_pow, hMA_h]
      exact hMA_D_lo
    -- Lower comparison: `a_hi * h - μ_τ ≤ w₀` on `D`.
    have hlo : a_hi * h z - μ_τ ≤ w₀ z := by
      have hconv_hi : ConvexOn ℝ D (fun y => a_hi * h y + (-μ_τ)) :=
        (convexOn_const_mul ha_hi_pos.le hh_conv).add (convexOn_const (-μ_τ) hD_uc.convex)
      have h1 := TauCeti.le_of_mongeAmpereMeasure_le_of_le_frontier (volume : Measure Ed)
        hD_uc.isOpen hD_uc.isBounded (hw₀_conv.subset (subset_univ _) hD_uc.convex) hconv_hi
        hw₀_cont.continuousOn ((continuousOn_const.mul hh_cont).add continuousOn_const) ?_
        (fun y hy => by simp [hh_fr y hy]; exact (hw₀_frD y hy).1) hz
      · linarith
      · rw [Measure.mongeAmpereMeasure_ite_mul_add_of_pos volume ha_hi_pos (-μ_τ),
          finrank_euclideanSpace_fin, ha_hi_pow, hMA_h]
        exact hMA_D_hi
    -- Elementary bounds `1 - a_lo ≤ 2 * ε₀` and `a_hi - 1 ≤ ε₀` (since `0 ≤ ε₀ ≤ 1/2`).
    have h1_alo : 1 - a_lo ≤ 2 * ε₀ := by
      have ha_le1 : a_lo ≤ 1 := by
        have h1 : a_lo ^ (d + 1) ≤ 1 ^ (d + 1) := by rw [ha_lo_pow, one_pow]; linarith
        exact le_of_pow_le_pow_left₀ (Nat.succ_ne_zero d) zero_le_one h1
      have h1 : 1 - ε₀ ≤ 1 - (1 - a_lo) := by
        have hgeo : (1 - a_lo) ≤ 1 - a_lo ^ (d + 1) := by
          have : a_lo ^ (d + 1) ≤ a_lo := by
            calc a_lo ^ (d + 1) = a_lo * a_lo ^ d := pow_succ' a_lo d
              _ ≤ a_lo * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ ha_lo_pos.le ha_le1) ha_lo_pos.le
              _ = a_lo := mul_one _
          linarith
        rw [ha_lo_pow] at hgeo; linarith
      linarith
    have hahi_1 : a_hi - 1 ≤ ε₀ := by
      have ha_ge1 : 1 ≤ a_hi := by
        have h1 : 1 ^ (d + 1) ≤ a_hi ^ (d + 1) := by rw [ha_hi_pow, one_pow]; linarith
        exact le_of_pow_le_pow_left₀ (Nat.succ_ne_zero d) ha_hi_pos.le h1
      have : a_hi ≤ a_hi ^ (d + 1) := by
        calc a_hi = a_hi * 1 := (mul_one _).symm
          _ ≤ a_hi * a_hi ^ d := mul_le_mul_of_nonneg_left (one_le_pow₀ ha_ge1) ha_hi_pos.le
          _ = a_hi ^ (d + 1) := (pow_succ' a_hi d).symm
      rw [ha_hi_pow] at this; linarith
    have h2Chε : 2 * C_h * ε₀ ≤ E_star / 2 := by
      have h1 : δ_s ≤ E_star / (4 * C_h * (K_g + 1)) :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      calc 2 * C_h * (K_g * δ_s) ≤ 2 * C_h * ((K_g + 1) * (E_star / (4 * C_h * (K_g + 1)))) := by
            have := mul_le_mul (by linarith : K_g ≤ K_g + 1) h1 hδs_pos.le (by positivity)
            exact mul_le_mul_of_nonneg_left this (by positivity)
        _ = E_star / 2 := by field_simp [hCh_pos.ne', show K_g + 1 ≠ 0 by positivity]; ring
    have hhz_lo : -C_h ≤ h z := hh_lower z hz
    have hhz_hi : h z ≤ 0 := hh_nonpos z hz
    rw [abs_le]
    constructor
    · have : (a_hi - 1) * h z ≥ -(ε₀ * C_h) := by nlinarith
      linarith [hμτ_le]
    · have : (a_lo - 1) * h z ≤ 2 * ε₀ * C_h := by nlinarith
      linarith [hμτ_le]
  -- Steps E–F: Delegate to `quad_upper_from_compare_unit_det`.
  have hh_z₀_le : h z₀ ≤ -(3 / 4 : ℝ) * c_m := by
    have h1 := (abs_le.mp (hw₀_h_close z₀ hz₀D)).1
    have hE_cm : E_star ≤ c_m / 4 := min_le_left _ _
    linarith
  obtain ⟨hball_rh_D, hHess_h, hC3_h⟩ := hInt_at_z₀ hz₀D hh_z₀_le
  exact quad_upper_from_compare_unit_det d hKg hδ_star hη_star hs_star hCq_pos hr_m_pos hrh_pos
    hlam_pos hlam_le1 hLam_ge1 hC3_nn hρ_pos hρ_ball hρ_tay hE_pos
    ((min_le_right _ _).trans (min_le_left _ _))
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    hδs_pos hr_low
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    hIter hu_conv hu_cd hu0 hu_nn hMA hg_lip hT₀symm_norm hT₀_norm
    rfl hd₀_pos hd₀_le rfl hα₀_pos hα₀_pow (fun z (hz : z ∈ Ω₀) => hz.1)
    hD_uc.isOpen hD_sub_Ω₀ hz₀D hh_cd hh_det hball_rh_D hHess_h hC3_h hw₀_h_close hw₀_ge_z₀

end StepZeroInit

/-! ### Section 4: Local and Global `C^{1,1}` Regularity of `gnomonicSupportFn` -/

section GnomonicGlobalC11

/-- Convexity trick: a uniform local quadratic upper bound `u(x + h) - u(x) - ⟪∇ u x, h⟫ ≤ C ‖h‖²`
on `ball 0 r` implies that `∇ u` is `(4 C)`-Lipschitz on `ball 0 (r / 4)`. -/
private lemma local_lipschitz_grad_of_quad_upper {d : ℕ}
    {u : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} {r C : ℝ}
    (hr : 0 < r) (hC : 0 < C)
    (hu_conv : ConvexOn ℝ Set.univ u) (hu_cd : ContDiff ℝ 1 u)
    (hquad : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) r,
      ∀ h ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) r,
        u (x + h) - u x - ⟪∇ u x, h⟫ ≤ C * ‖h‖ ^ 2) :
    ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) (r / 4),
      ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) (r / 4),
        ‖∇ u y - ∇ u x‖ ≤ (4 * C) * ‖y - x‖ := by
  intro x hx y hy
  by_cases hxy : y = x
  · subst hxy; simp
  by_cases hgx : ∇ u y - ∇ u x = 0
  · rw [hgx, norm_zero]; positivity
  have hx_r : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (d + 1))) r :=
    Metric.ball_subset_ball (by linarith) hx
  have hgn : 0 < ‖∇ u y - ∇ u x‖ := norm_pos_iff.mpr hgx
  have hxy_n : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hxy_lt : ‖y - x‖ < r / 2 := by
    have h1 := mem_ball_zero_iff.mp hx; have h2 := mem_ball_zero_iff.mp hy
    exact (norm_sub_le y x).trans_lt (by linarith)
  set z : EuclideanSpace ℝ (Fin (d + 1)) := (‖y - x‖ / ‖∇ u y - ∇ u x‖) • (∇ u y - ∇ u x)
  have hz_norm : ‖z‖ = ‖y - x‖ := by
    dsimp only [z]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hgn.ne']
  have hyxz_norm : ‖y - x + z‖ ≤ 2 * ‖y - x‖ := by
    calc ‖y - x + z‖ ≤ ‖y - x‖ + ‖z‖ := norm_add_le _ _
      _ = 2 * ‖y - x‖ := by rw [hz_norm]; ring
  have hyxz_in : y - x + z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) r := by
    rw [mem_closedBall_zero_iff]; linarith
  have hconv_y := PaperLib.MongeAmpere.inner_grad_le_sub_of_convex hu_conv
    (hu_cd.differentiable one_ne_zero y) (y := y + z)
  rw [add_sub_cancel_left] at hconv_y
  have hconv_x := PaperLib.MongeAmpere.inner_grad_le_sub_of_convex hu_conv
    (hu_cd.differentiable one_ne_zero x) (y := y)
  have hq := hquad x hx_r (y - x + z) hyxz_in
  rw [show x + (y - x + z) = y + z by abel, inner_add_right] at hq
  have hinner_le : ⟪∇ u y - ∇ u x, z⟫ ≤ C * ‖y - x + z‖ ^ 2 := by
    rw [inner_sub_left]; linarith
  have hinner_eq : ⟪∇ u y - ∇ u x, z⟫ = ‖y - x‖ * ‖∇ u y - ∇ u x‖ := by
    dsimp only [z]
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]; field_simp [hgn.ne']
  have hsq_le : ‖y - x + z‖ ^ 2 ≤ 4 * ‖y - x‖ ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) hyxz_norm 2
    linarith [show (2 * ‖y - x‖) ^ 2 = 4 * ‖y - x‖ ^ 2 by ring]
  have hmul : ‖y - x‖ * ‖∇ u y - ∇ u x‖ ≤ ‖y - x‖ * ((4 * C) * ‖y - x‖) := by
    have : C * ‖y - x + z‖ ^ 2 ≤ C * (4 * ‖y - x‖ ^ 2) := mul_le_mul_of_nonneg_left hsq_le hC.le
    linarith
  exact le_of_mul_le_mul_left hmul hxy_n

/-- **Local `C^{1,1}` regularity** of `gnomonicSupportFn L Q` around `0 ∈ E m` for any solution
`L ∈ 𝒦_o` (`1 ≤ m`) of the isotropic `L_p` Minkowski equation `h_L^{1-p} f_L = c > 0`. -/
theorem exists_local_lipschitz_grad_gnomonicSupportFn {m : ℕ} (hm : 1 ≤ m)
    {L : ConvexBody (E (m + 1))} (hL : HasOriginInInterior L)
    {f_L : PosContSphere (m + 1)} {p c : ℝ} (hc : 0 < c)
    (hfL : (mixedVolumeContext (by omega : 2 ≤ m + 1)).HasCurvatureFn L f_L)
    (hsol : ∀ u : Sphere (m + 1), (supportOnSphere L u) ^ (1 - p) * f_L u = c)
    (Q : E (m + 1) ≃ₗᵢ[ℝ] E (m + 1)) :
    ∃ r_loc > 0, ∃ L_loc > 0,
      ∀ x ∈ Metric.ball (0 : E m) r_loc, ∀ y ∈ Metric.ball (0 : E m) r_loc,
        ‖∇ (gnomonicSupportFn L Q) y - ∇ (gnomonicSupportFn L Q) x‖ ≤ L_loc * ‖y - x‖ := by
  obtain ⟨d, rfl⟩ : ∃ d, m = d + 1 := ⟨m - 1, by omega⟩
  let Ed := EuclideanSpace ℝ (Fin (d + 1))
  let u : Ed → ℝ := gnomonicSupportFn L Q
  have hu_conv : ConvexOn ℝ Set.univ u := convexOn_gnomonicSupportFn L Q
  have hu_cd : ContDiff ℝ 1 u := contDiff_one_gnomonicSupportFn hm hL hfL Q
  have hu_pos : ∀ y : Ed, 0 < u y := gnomonicSupportFn_pos_of_hasOriginInInterior hL Q
  let g : Ed → ℝ := fun y =>
    c * (1 + ‖y‖ ^ 2) ^ (-(((d + 1 : ℕ) + 1 + p : ℝ) / 2)) * (u y) ^ (p - 1)
  have hMA_u : TauCeti.mongeAmpereMeasure (volume : Measure Ed) (fun y => (u y : EReal)) =
      (volume : Measure Ed).withDensity (fun y => ENNReal.ofReal (g y)) := by
    simpa [u, g] using mongeAmpereMeasure_gnomonicSupportFn_lp hm hL hfL hsol Q
  have hg_pos : ∀ y : Ed, 0 < g y := fun y =>
    mul_pos (mul_pos hc (Real.rpow_pos_of_pos (by positivity) _))
      (Real.rpow_pos_of_pos (hu_pos y) _)
  have hg_cd : ContDiff ℝ 1 g := by
    have h1 : ContDiff ℝ 1 (fun y : Ed => (1 + ‖y‖ ^ 2) ^ (-(((d + 1 : ℕ) + 1 + p : ℝ) / 2))) :=
      ContDiff.rpow_const_of_ne (contDiff_const.add ((contDiff_norm_sq ℝ).of_le le_top))
        (fun y => (by positivity : (0 : ℝ) < 1 + ‖y‖ ^ 2).ne')
    have h2 : ContDiff ℝ 1 (fun y : Ed => (u y) ^ (p - 1)) :=
      ContDiff.rpow_const_of_ne hu_cd (fun y => (hu_pos y).ne')
    exact (contDiff_const.mul h1).mul h2
  -- Bounds and Lipschitz constant for `g` on `closedBall 0 2`.
  have hK2_comp : IsCompact (Metric.closedBall (0 : Ed) 2) := isCompact_closedBall 0 2
  obtain ⟨y_min, hy_min, hg_min⟩ :=
    hK2_comp.exists_isMinOn ⟨0, mem_closedBall_self (by norm_num)⟩ hg_cd.continuous.continuousOn
  obtain ⟨y_max, hy_max, hg_max⟩ :=
    hK2_comp.exists_isMaxOn ⟨0, mem_closedBall_self (by norm_num)⟩ hg_cd.continuous.continuousOn
  set g_lo : ℝ := g y_min
  set g_hi : ℝ := g y_max
  have hg_lo_pos : 0 < g_lo := hg_pos y_min
  have hg_hi_pos : 0 < g_hi := hg_pos y_max
  obtain ⟨M_dg, hM_dg⟩ := hK2_comp.exists_bound_of_continuousOn
    (hg_cd.continuous_fderiv one_ne_zero).continuousOn
  set L_g : ℝ := max 0 M_dg
  have hg_lip2 : ∀ a ∈ Metric.closedBall (0 : Ed) 2, ∀ b ∈ Metric.closedBall (0 : Ed) 2,
      |g a - g b| ≤ L_g * ‖a - b‖ := by
    have hlip : LipschitzOnWith L_g.toNNReal g (Metric.closedBall (0 : Ed) 2) :=
      (convex_closedBall (0 : Ed) 2).lipschitzOnWith_of_nnNorm_fderiv_le (𝕜 := ℝ)
        (fun y _ => hg_cd.differentiable one_ne_zero y)
        (fun y hy => by
          rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (le_max_left _ _)]
          exact (hM_dg y hy).trans (le_max_right _ _))
    intro a ha b hb
    have h := hlip.dist_le_mul a ha b hb
    rwa [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (le_max_left _ _)] at h
  set K_g : ℝ := L_g / g_lo
  have hKg_nn : 0 ≤ K_g := div_nonneg (le_max_left _ _) hg_lo_pos.le
  obtain ⟨δ_s, hδs_pos, hδs_le, hStep0⟩ := exists_quad_upper_of_small_section d hKg_nn
  -- Uniform strict convexity height `h₀ > 0` on `closedBall 0 (1/2) × sphere 0 δ_s`.
  have hgrad_cont : Continuous (∇ u) :=
    (toDual ℝ Ed).symm.continuous.comp (hu_cd.continuous_fderiv one_ne_zero)
  let D_gap : Ed × Ed → ℝ := fun q => u (q.1 + q.2) - u q.1 - ⟪∇ u q.1, q.2⟫
  have hD_cont : Continuous D_gap :=
    ((hu_cd.continuous.comp (continuous_fst.add continuous_snd)).sub
      (hu_cd.continuous.comp continuous_fst)).sub
      ((hgrad_cont.comp continuous_fst).inner continuous_snd)
  let K_prod : Set (Ed × Ed) := Metric.closedBall (0 : Ed) (1 / 2) ×ˢ Metric.sphere (0 : Ed) δ_s
  have hK_prod_comp : IsCompact K_prod :=
    (isCompact_closedBall 0 (1 / 2)).prod (isCompact_sphere 0 δ_s)
  have hK_prod_ne : K_prod.Nonempty := by
    refine ⟨(0, δ_s • EuclideanSpace.single ⟨0, Nat.succ_pos d⟩ (1 : ℝ)),
      mem_closedBall_self (by norm_num), ?_⟩
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg hδs_pos.le,
      PiLp.norm_single, norm_one, mul_one]
  obtain ⟨q₀, hq₀K, hq₀_min⟩ := hK_prod_comp.exists_isMinOn hK_prod_ne hD_cont.continuousOn
  have hq₀_ne : q₀.1 ≠ q₀.1 + q₀.2 := fun heq => by
    have h0 : q₀.2 = 0 := by
      have : q₀.1 + 0 = q₀.1 + q₀.2 := by simpa using heq
      exact (add_left_cancel this).symm
    have h1 := mem_sphere_zero_iff_norm.mp hq₀K.2
    rw [h0, norm_zero] at h1; linarith
  have hD_pos : 0 < D_gap q₀ := by
    have hst := strict_support_ineq_gnomonicSupportFn hm hL hfL Q hq₀_ne
    rw [add_sub_cancel_left] at hst; dsimp only [D_gap, u]; linarith
  set h₀ : ℝ := D_gap q₀ / 2
  have hh₀_pos : 0 < h₀ := half_pos hD_pos
  -- Uniform lower section radius `r_low > 0` from global Lipschitz of `u` and bounded `∇ u`.
  obtain ⟨R_lip, hR_lip⟩ := lipschitz_gnomonicSupportFn L Q
  obtain ⟨M_gr, hM_gr⟩ := (isCompact_closedBall (0 : Ed) (1 / 2)).exists_bound_of_continuousOn
    hgrad_cont.continuousOn
  set M_tot : ℝ := (R_lip : ℝ) + max 0 M_gr + 1
  have hM_tot_pos : 0 < M_tot := by
    have : 0 ≤ (R_lip : ℝ) := NNReal.coe_nonneg _
    have : 0 ≤ max 0 M_gr := le_max_left _ _
    dsimp only [M_tot]; linarith
  set r_low : ℝ := min (δ_s / 2) (h₀ / M_tot)
  have hr_low_pos : 0 < r_low := lt_min (half_pos hδs_pos) (div_pos hh₀_pos hM_tot_pos)
  obtain ⟨r_unif, C_unif, hr_unif_pos, hC_unif_pos, hQuad⟩ := hStep0 hr_low_pos
  -- Apply `hQuad` at every base point `x ∈ ball 0 r_eff`!
  set r_eff : ℝ := min (1 / 2) r_unif
  have hr_eff_pos : 0 < r_eff := lt_min (by norm_num) hr_unif_pos
  set C_eff : ℝ := g_hi ^ (((d + 1 : ℕ) : ℝ)⁻¹) * C_unif
  have hC_eff_pos : 0 < C_eff := mul_pos (Real.rpow_pos_of_pos hg_hi_pos _) hC_unif_pos
  have hquad_all : ∀ x ∈ Metric.ball (0 : Ed) r_eff, ∀ h ∈ Metric.closedBall (0 : Ed) r_eff,
      u (x + h) - u x - ⟪∇ u x, h⟫ ≤ C_eff * ‖h‖ ^ 2 := by
    intro x hx h hh
    have hx_half : x ∈ Metric.closedBall (0 : Ed) (1 / 2) :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (min_le_left _ _) hx)
    have hx2 : x ∈ Metric.closedBall (0 : Ed) 2 :=
      Metric.closedBall_subset_closedBall (by norm_num) hx_half
    set c_x : ℝ := (g x) ^ (-(((d + 1 : ℕ) : ℝ)⁻¹))
    have hgx_pos : 0 < g x := hg_pos x
    have hcx_pos : 0 < c_x := Real.rpow_pos_of_pos hgx_pos _
    have hcx_pow : c_x ^ (d + 1) = (g x)⁻¹ := by
      dsimp only [c_x]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hgx_pos.le, neg_mul,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)), Real.rpow_neg_one]
    let ux : Ed → ℝ := fun y => c_x * (u (x + y) - u x - ⟪∇ u x, y⟫)
    let gx : Ed → ℝ := fun y => g (x + y) / g x
    set h₀x : ℝ := c_x * h₀
    have hux_conv : ConvexOn ℝ Set.univ ux := by
      have h1 : ConvexOn ℝ Set.univ (fun y : Ed => u (x + y)) := by
        have hcomp := convexOn_comp_affineEquiv (AffineEquiv.constVAdd ℝ Ed x) hu_conv
        exact hcomp
      have h2 : ConvexOn ℝ Set.univ (fun y : Ed => u (x + y) + (-u x - ⟪∇ u x, y⟫)) := by
        refine h1.add ⟨convex_univ, fun a _ b _ s t _ _ hst => ?_⟩
        simp only [smul_eq_mul, inner_add_right, real_inner_smul_right]
        have hlin : s * (-u x - ⟪∇ u x, a⟫) + t * (-u x - ⟪∇ u x, b⟫) =
            -(s + t) * u x - (s * ⟪∇ u x, a⟫ + t * ⟪∇ u x, b⟫) := by ring
        rw [hlin, hst]; linarith
      have heq : ux = fun y => c_x * (u (x + y) + (-u x - ⟪∇ u x, y⟫)) :=
        funext fun y => by dsimp only [ux]; ring
      rw [heq]
      exact convexOn_const_mul hcx_pos.le h2
    have hux_cd : ContDiff ℝ 1 ux :=
      contDiff_const.mul (((hu_cd.comp (contDiff_const.add contDiff_id)).sub contDiff_const).sub
        (innerSL ℝ (∇ u x)).contDiff)
    have hux0 : ux 0 = 0 := by simp [ux]
    have hux_grad0 : ∇ ux 0 = 0 := by
      have hmin : IsLocalMin ux 0 := Filter.Eventually.of_forall fun y => by
        rw [hux0]; dsimp only [ux]
        have h1 := PaperLib.MongeAmpere.inner_grad_le_sub_of_convex hu_conv
          (hu_cd.differentiable one_ne_zero x) (y := x + y)
        rw [add_sub_cancel_left] at h1
        exact mul_nonneg hcx_pos.le (by linarith)
      simp [gradient, hmin.fderiv_eq_zero]
    have hMA_ux : TauCeti.mongeAmpereMeasure (volume : Measure Ed) (fun y => (ux y : EReal)) =
        (volume : Measure Ed).withDensity (fun y => ENNReal.ofReal (gx y)) := by
      ext s hs
      let Tx : Ed ≃ᵃ[ℝ] Ed := AffineEquiv.constVAdd ℝ Ed x
      have hux_er : (fun y : Ed => (ux y : EReal)) =
          fun y => (c_x : EReal) * (((fun w => (u w : EReal)) ∘ Tx) y +
            ((inner ℝ y (-(∇ u x)) + (-u x) : ℝ) : EReal)) := funext fun y => by
        simp only [Function.comp_apply, Tx, AffineEquiv.constVAdd_apply, vadd_eq_add,
          ← EReal.coe_add, ← EReal.coe_mul]
        congr 1
        dsimp only [ux]
        rw [inner_neg_right, real_inner_comm]; ring
      rw [hux_er, TauCeti.mongeAmpereMeasure_mul_of_pos volume _ hcx_pos, smul_apply, smul_eq_mul,
        TauCeti.mongeAmpereMeasure_add_affine volume _ (-(∇ u x)) (-u x),
        TauCeti.mongeAmpereMeasure_comp_affineEquiv_apply volume _ Tx hs,
        finrank_euclideanSpace_fin, hcx_pow, hMA_u]
      have hTx_det : |LinearMap.det (Tx.linear : Ed →ₗ[ℝ] Ed)| = 1 := by
        have : (Tx.linear : Ed →ₗ[ℝ] Ed) = LinearMap.id := by ext v; simp [Tx]
        rw [this, LinearMap.det_id, abs_one]
      have hTs_meas : MeasurableSet (Tx '' s) := by
        rw [show Tx '' s = Tx.symm ⁻¹' s from Tx.toEquiv.image_eq_preimage_symm s]
        exact hs.preimage Tx.symm.continuous_of_finiteDimensional.measurable
      rw [hTx_det, ENNReal.ofReal_one, one_mul, withDensity_apply _ hTs_meas, withDensity_apply _ hs]
      have hmeas_emb : MeasurableEmbedding (Tx : Ed → Ed) :=
        (AffineEquiv.toContinuousAffineEquiv Tx).toHomeomorph.measurableEmbedding
      have hmap_vol : Measure.map Tx (volume : Measure Ed) = (volume : Measure Ed) := by
        ext t ht
        rw [Measure.map_apply hmeas_emb.measurable ht,
          show Tx ⁻¹' t = Tx.symm '' t from (Tx.symm.toEquiv.image_eq_preimage_symm t).symm,
          Measure.addHaar_image_affineEquiv volume Tx.symm t]
        have : (Tx.symm.linear : Ed →ₗ[ℝ] Ed) = LinearMap.id := by ext v; simp [Tx]
        rw [this, LinearMap.det_id, abs_one, ENNReal.ofReal_one, one_mul]
      have hchange : ∫⁻ y in Tx '' s, ENNReal.ofReal (g y) ∂volume =
          ∫⁻ y in s, ENNReal.ofReal (g (x + y)) ∂volume := by
        conv_lhs => rw [← hmap_vol]
        rw [← lintegral_indicator hTs_meas, hmeas_emb.lintegral_map, ← lintegral_indicator hs]
        refine lintegral_congr fun y => ?_
        by_cases hy : y ∈ s
        · rw [Set.indicator_of_mem (mem_image_of_mem Tx hy), Set.indicator_of_mem hy]; rfl
        · rw [Set.indicator_of_notMem (fun hm => hy ((Tx.injective.mem_set_image).mp hm)),
            Set.indicator_of_notMem hy]
      rw [hchange, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun hs fun y _ => ?_
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hgx_pos.le)]
      congr 1; dsimp only [gx]; ring
    have hgx_lip : ∀ y ∈ Metric.ball (0 : Ed) 1, |gx y - 1| ≤ K_g * ‖y‖ := fun y hy => by
      have hxy2 : x + y ∈ Metric.closedBall (0 : Ed) 2 := by
        rw [mem_closedBall_zero_iff]
        have h1 := mem_closedBall_zero_iff.mp hx_half
        have h2 := mem_ball_zero_iff.mp hy
        exact (norm_add_le x y).trans (by linarith)
      have hdiff : gx y - 1 = (g (x + y) - g x) / g x := by
        dsimp only [gx]; field_simp [hgx_pos.ne']
      rw [hdiff, abs_div, abs_of_pos hgx_pos]
      have h1 := hg_lip2 (x + y) hxy2 x hx2
      rw [add_sub_cancel_left] at h1
      have h2 : g_lo ≤ g x := hg_min hx2
      calc |g (x + y) - g x| / g x ≤ (L_g * ‖y‖) / g_lo :=
            div_le_div₀ (by positivity) h1 hg_lo_pos h2
        _ = K_g * ‖y‖ := by dsimp only [K_g]; ring
    have hS_lo_x : Metric.ball (0 : Ed) r_low ⊆ {y ∈ Metric.ball (0 : Ed) 1 | ux y < h₀x} := by
      intro y hy
      have hyn : ‖y‖ < r_low := mem_ball_zero_iff.mp hy
      have hy1 : y ∈ Metric.ball (0 : Ed) 1 := by
        rw [mem_ball_zero_iff]
        have : r_low ≤ δ_s / 2 := min_le_left _ _
        linarith
      refine ⟨hy1, ?_⟩
      dsimp only [ux, h₀x]
      refine mul_lt_mul_of_pos_left ?_ hcx_pos
      have hlip_y : u (x + y) - u x ≤ (R_lip : ℝ) * ‖y‖ := by
        have h1 := hR_lip.dist_le_mul (x + y) x
        rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left] at h1
        exact (le_abs_self _).trans h1
      have hgr_y : -⟪∇ u x, y⟫ ≤ max 0 M_gr * ‖y‖ := by
        have h1 := abs_real_inner_le_norm (∇ u x) y
        have h2 : ‖∇ u x‖ ≤ max 0 M_gr := (hM_gr x hx_half).trans (le_max_right _ _)
        have h3 := h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg y))
        linarith [(abs_le.mp h3).1]
      have hlt_h₀ : M_tot * ‖y‖ < h₀ := by
        have hr2 : r_low ≤ h₀ / M_tot := min_le_right _ _
        calc M_tot * ‖y‖ < M_tot * r_low := mul_lt_mul_of_pos_left hyn hM_tot_pos
          _ ≤ M_tot * (h₀ / M_tot) := mul_le_mul_of_nonneg_left hr2 hM_tot_pos.le
          _ = h₀ := mul_div_cancel₀ _ hM_tot_pos.ne'
      have : u (x + y) - u x - ⟪∇ u x, y⟫ ≤ M_tot * ‖y‖ := by
        dsimp only [M_tot]; nlinarith [norm_nonneg y]
      linarith
    have hS_hi_x : {y ∈ Metric.ball (0 : Ed) 1 | ux y < h₀x} ⊆ Metric.ball (0 : Ed) δ_s := by
      intro y hy
      by_contra hnot
      rw [mem_ball_zero_iff, not_lt] at hnot
      have hyn_pos : 0 < ‖y‖ := hδs_pos.trans_le hnot
      set t : ℝ := δ_s / ‖y‖
      have ht_pos : 0 < t := div_pos hδs_pos hyn_pos
      have ht_le1 : t ≤ 1 := (div_le_one hyn_pos).mpr hnot
      set w : Ed := t • y
      have hw_sph : w ∈ Metric.sphere (0 : Ed) δ_s := by
        rw [mem_sphere_zero_iff_norm]; dsimp only [w]
        rw [norm_smul, Real.norm_of_nonneg ht_pos.le, div_mul_cancel₀ _ hyn_pos.ne']
      have hDw : D_gap q₀ ≤ D_gap (x, w) := hq₀_min ⟨hx_half, hw_sph⟩
      have hconv_w : ux w ≤ t * ux y := by
        have h1 := hux_conv.2 (mem_univ (0 : Ed)) (mem_univ y) (sub_nonneg.mpr ht_le1) ht_pos.le (by ring)
        simpa [hux0, w, smul_eq_mul] using h1
      have hux_w_ge : c_x * D_gap q₀ ≤ ux w := by
        dsimp only [ux, D_gap] at hDw ⊢
        exact mul_le_mul_of_nonneg_left hDw hcx_pos.le
      have hux_y_lt : ux y < c_x * (D_gap q₀ / 2) := hy.2
      have ht_ux_lt : t * ux y < c_x * D_gap q₀ := by
        have hnn : 0 ≤ ux y := by
          have := PaperLib.MongeAmpere.inner_grad_le_sub_of_convex hux_conv
            (hux_cd.differentiable one_ne_zero 0) (y := y)
          simpa [hux0, hux_grad0] using this
        calc t * ux y ≤ 1 * ux y := mul_le_mul_of_nonneg_right ht_le1 hnn
          _ = ux y := one_mul _
          _ < c_x * (D_gap q₀ / 2) := hux_y_lt
          _ ≤ c_x * D_gap q₀ := by nlinarith [hcx_pos, hD_pos]
      linarith
    have hq_ux := hQuad (mul_pos hcx_pos hh₀_pos) hux_conv hux_cd hux0 hux_grad0 hMA_ux hgx_lip
      hS_lo_x hS_hi_x h (Metric.closedBall_subset_closedBall (min_le_right _ _) hh)
    have hcx_inv : c_x⁻¹ = (g x) ^ (((d + 1 : ℕ) : ℝ)⁻¹) := by
      dsimp only [c_x]; rw [Real.rpow_neg hgx_pos.le, inv_inv]
    have hgx_le : (g x) ^ (((d + 1 : ℕ) : ℝ)⁻¹) ≤ g_hi ^ (((d + 1 : ℕ) : ℝ)⁻¹) :=
      Real.rpow_le_rpow hgx_pos.le (hg_max hx2) (by positivity)
    have hmul := mul_le_mul_of_nonneg_left hq_ux (inv_nonneg.mpr hcx_pos.le)
    dsimp only [ux] at hmul
    rw [← mul_assoc, inv_mul_cancel₀ hcx_pos.ne', one_mul, hcx_inv] at hmul
    calc u (x + h) - u x - ⟪∇ u x, h⟫ ≤ (g x) ^ (((d + 1 : ℕ) : ℝ)⁻¹) * (C_unif * ‖h‖ ^ 2) := hmul
      _ ≤ g_hi ^ (((d + 1 : ℕ) : ℝ)⁻¹) * (C_unif * ‖h‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hgx_le (by positivity)
      _ = C_eff * ‖h‖ ^ 2 := by dsimp only [C_eff]; ring
  exact ⟨r_eff / 4, by positivity, 4 * C_eff, by positivity,
    local_lipschitz_grad_of_quad_upper hr_eff_pos hC_eff_pos hu_conv hu_cd hquad_all⟩

/-- Elementary global `2`-Lipschitz bound for `gnomonicSphere : E m → Sphere (m + 1)`. -/
private lemma norm_gnomonicSphere_sub_le {m : ℕ} (x y : E m) :
    ‖(gnomonicSphere x).1 - (gnomonicSphere y).1‖ ≤ 2 * ‖x - y‖ := by
  set a : E (m + 1) := gnomonicLift x
  set b : E (m + 1) := gnomonicLift y
  have ha1 : 1 ≤ ‖a‖ := by
    rw [norm_gnomonicLift]; exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖x‖])
  have hb1 : 1 ≤ ‖b‖ := by
    rw [norm_gnomonicLift]; exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖y‖])
  have ha_pos : 0 < ‖a‖ := zero_lt_one.trans_le ha1
  have hb_pos : 0 < ‖b‖ := zero_lt_one.trans_le hb1
  have hab_diff : ‖a - b‖ = ‖x - y‖ := by
    have : a - b = gnomonicEmbed m (x - y) := by
      simp [a, b, gnomonicLift, map_sub]
    rw [this, (gnomonicEmbed m).norm_map]
  have hsplit : ‖a‖⁻¹ • a - ‖b‖⁻¹ • b =
      ‖a‖⁻¹ • (a - b) + (‖a‖⁻¹ - ‖b‖⁻¹) • b := by
    rw [smul_sub, sub_smul]; abel
  change ‖‖a‖⁻¹ • a - ‖b‖⁻¹ • b‖ ≤ 2 * ‖x - y‖
  rw [hsplit]
  have h1 : ‖‖a‖⁻¹ • (a - b)‖ ≤ ‖x - y‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha_pos.le), hab_diff]
    exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ ha1)
  have h2 : ‖(‖a‖⁻¹ - ‖b‖⁻¹) • b‖ ≤ ‖x - y‖ := by
    rw [norm_smul, Real.norm_eq_abs, show ‖a‖⁻¹ - ‖b‖⁻¹ = (‖b‖ - ‖a‖) / (‖a‖ * ‖b‖) by
      field_simp [ha_pos.ne', hb_pos.ne'], abs_div, abs_of_pos (mul_pos ha_pos hb_pos),
      div_mul_eq_mul_div, mul_div_mul_right _ _ hb_pos.ne']
    have htri : |‖b‖ - ‖a‖| ≤ ‖a - b‖ := by
      rw [abs_sub_comm]; exact abs_norm_sub_norm_le a b
    rw [hab_diff] at htri
    calc |‖b‖ - ‖a‖| / ‖a‖ ≤ ‖x - y‖ / 1 := div_le_div₀ (norm_nonneg _) htri zero_lt_one ha1
      _ = ‖x - y‖ := div_one _
  exact (norm_add_le _ _).trans (by linarith)

/-- **Global `C^{1,1}` regularity of `gnomonicSupportFn L Q`**: for any `1 ≤ m`, any `L ∈ 𝒦_o`
in `ℝ^{m+1}` solving the isotropic `L_p` Minkowski equation `h_L^{1-p} f_L = c > 0`, and any
orthogonal map `Q`, the gradient `∇ (gnomonicSupportFn L Q)` is globally Lipschitz on all of
`E m`. -/
theorem exists_global_lipschitz_grad_gnomonicSupportFn {m : ℕ} (hm : 1 ≤ m)
    {L : ConvexBody (E (m + 1))} (hL : HasOriginInInterior L)
    {f_L : PosContSphere (m + 1)} {p c : ℝ} (hc : 0 < c)
    (hfL : (mixedVolumeContext (by omega : 2 ≤ m + 1)).HasCurvatureFn L f_L)
    (hsol : ∀ u : Sphere (m + 1), (supportOnSphere L u) ^ (1 - p) * f_L u = c)
    (Q : E (m + 1) ≃ₗᵢ[ℝ] E (m + 1)) :
    ∃ L_glob > 0, ∀ x y : E m,
      ‖∇ (gnomonicSupportFn L Q) x - ∇ (gnomonicSupportFn L Q) y‖ ≤ L_glob * ‖x - y‖ := by
  -- Define the unique supporting point `suppPt v ∈ L` in each unit direction `v ∈ Sphere (m + 1)`.
  choose suppPt hsupp_mem hsupp_eq using fun v : Sphere (m + 1) => exists_mem_supportFn_eq L v.1
  -- Express `Q'⁻¹ (suppPt (Q'_sph (gnomonicSphere y)))` via `(∇ u, u - ⟪∇ u, y⟫)`.
  have hsupp_chart : ∀ (Q' : E (m + 1) ≃ₗᵢ[ℝ] E (m + 1)) (y : E m),
      let w : Sphere (m + 1) := sphereHomeomorphOfLinearIsometryEquiv Q' (gnomonicSphere y)
      gnomonicProj m (Q'.symm (suppPt w)) = ∇ (gnomonicSupportFn L Q') y ∧
      (Q'.symm (suppPt w)) (Fin.last m) =
        gnomonicSupportFn L Q' y - ⟪∇ (gnomonicSupportFn L Q') y, y⟫ := by
    intro Q' y w
    set u' := gnomonicSupportFn L Q'
    have hdiff' : Differentiable ℝ u' :=
      (contDiff_one_gnomonicSupportFn hm hL hfL Q').differentiable one_ne_zero
    have hpos := norm_gnomonicLift_pos y
    have hvec : Q' (gnomonicLift y) = ‖gnomonicLift y‖ • w.1 := by
      change Q' (gnomonicLift y) = ‖gnomonicLift y‖ • Q' (‖gnomonicLift y‖⁻¹ • gnomonicLift y)
      rw [map_smul, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
    have hp_eq : ⟪suppPt w, Q' (gnomonicLift y)⟫ = u' y := by
      change ⟪suppPt w, Q' (gnomonicLift y)⟫ = supportFn L (Q' (gnomonicLift y))
      rw [hvec, real_inner_smul_right, supportFn_smul_vec L hpos.le, hsupp_eq w]
    have hg_sub : ∀ z : E m, u' y + ⟪z - y, gnomonicProj m (Q'.symm (suppPt w))⟫ ≤ u' z := fun z => by
      have h1 : ⟪suppPt w, Q' (gnomonicLift z)⟫ ≤ u' z := inner_le_supportFn (hsupp_mem w) _
      have h2 : ⟪suppPt w, Q' (gnomonicLift z)⟫ = u' y + ⟪z - y, gnomonicProj m (Q'.symm (suppPt w))⟫ := by
        have hdiff_lift : Q' (gnomonicLift z) = Q' (gnomonicLift y) + Q' (gnomonicEmbed m (z - y)) := by
          rw [← map_add]; congr 1; simp only [gnomonicLift, map_sub]; abel
        rw [hdiff_lift, inner_add_right, hp_eq, ← Q'.symm.inner_map_map, Q'.symm_apply_apply,
          inner_gnomonicEmbed_right, real_inner_comm]
      linarith
    have hg_eq : gnomonicProj m (Q'.symm (suppPt w)) = ∇ u' y := by
      have hmem : gnomonicProj m (Q'.symm (suppPt w)) ∈
          TauCeti.subdifferential (innerₗ (E m)) (fun z => (u' z : EReal)) y := by
        rw [TauCeti.mem_subdifferential_iff_forall_toReal_add_le _
          (fun _ => EReal.coe_ne_bot _) (EReal.coe_ne_top _)]
        intro z _
        simpa only [EReal.toReal_coe, innerₗ_apply_apply] using hg_sub z
      exact (TauCeti.hasGradientAt_toReal_of_mem_subdifferential hmem
        (Eventually.of_forall fun _ => EReal.coe_ne_top _) (hdiff' y)).gradient.symm
    refine ⟨hg_eq, ?_⟩
    have hsplit : ⟪Q'.symm (suppPt w), gnomonicLift y⟫ =
        ⟪gnomonicProj m (Q'.symm (suppPt w)), y⟫ + (Q'.symm (suppPt w)) (Fin.last m) := by
      rw [gnomonicLift, inner_add_right, inner_gnomonicEmbed_right, northPoleVec,
        EuclideanSpace.inner_single_right]; simp
    have hinner_eq : ⟪Q'.symm (suppPt w), gnomonicLift y⟫ = u' y := by
      rw [← hp_eq, ← Q'.inner_map_map, Q'.apply_symm_apply]
    rw [hg_eq] at hsplit; linarith
  -- Local Lipschitz of `suppPt` around every `v ∈ Sphere (m + 1)`.
  have hloc_supp : ∀ v : Sphere (m + 1), ∃ δ > 0, ∃ K > 0,
      ∀ w₁ ∈ Metric.ball v δ, ∀ w₂ ∈ Metric.ball v δ,
        ‖suppPt w₁ - suppPt w₂‖ ≤ K * dist w₁ w₂ := by
    intro v
    obtain ⟨Qv, hQv⟩ := exists_orth_map_northPole (mem_sphere_zero_iff_norm.mp v.2)
    obtain ⟨r_loc, hr_loc, L_loc, hL_loc, hlip_grad⟩ :=
      exists_local_lipschitz_grad_gnomonicSupportFn hm hL hc hfL hsol Qv
    set r₀ : ℝ := min 1 r_loc
    have hr₀_pos : 0 < r₀ := lt_min one_pos hr_loc
    obtain ⟨R_u, hR_u⟩ := lipschitz_gnomonicSupportFn L Qv
    obtain ⟨M_g, hM_g⟩ := (isCompact_closedBall (0 : E m) r₀).exists_bound_of_continuousOn
      ((toDual ℝ (E m)).symm.continuous.comp
        ((contDiff_one_gnomonicSupportFn hm hL hfL Qv).continuous_fderiv one_ne_zero)).continuousOn
    -- Choose `δ > 0` small enough that `w ∈ ball v δ` implies `Qv⁻¹ w ∈ upperHemisphere m`
    -- with last coordinate `≥ 1/2` and `gnomonicSphereInv (Qv⁻¹ w) ∈ ball 0 r₀`.
    set δ : ℝ := min (1 / 2) (r₀ / 4)
    have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
    have hinv_props : ∀ w ∈ Metric.ball v δ,
        let w' : Sphere (m + 1) := sphereHomeomorphOfLinearIsometryEquiv Qv.symm w
        (1 / 2 : ℝ) ≤ w'.1 (Fin.last m) ∧ gnomonicSphereInv w' ∈ Metric.ball (0 : E m) r₀ := by
      intro w hw w'
      have hdist : ‖w'.1 - northPoleVec m‖ < δ := by
        have h1 : dist w v < δ := Metric.mem_ball.mp hw
        change ‖w.1 - v.1‖ < δ at h1
        have h2 : w'.1 - northPoleVec m = Qv.symm (w.1 - v.1) := by
          rw [map_sub, show Qv.symm v.1 = northPoleVec m from by rw [← hQv, Qv.symm_apply_apply]]; rfl
        rw [h2, Qv.symm.norm_map]; exact h1
      have hlast_diff : |w'.1 (Fin.last m) - 1| < δ := by
        have h1 := PiLp.norm_apply_le (w'.1 - northPoleVec m) (Fin.last m)
        simpa [Real.norm_eq_abs, northPoleVec] using h1.trans_lt hdist
      have hlast_ge : (1 / 2 : ℝ) ≤ w'.1 (Fin.last m) := by
        have := (abs_lt.mp hlast_diff).1; linarith [min_le_left (1 / 2 : ℝ) (r₀ / 4)]
      refine ⟨hlast_ge, ?_⟩
      rw [mem_ball_zero_iff, gnomonicSphereInv, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (by linarith))]
      have hproj_lt : ‖gnomonicProj m w'.1‖ < δ := by
        have heq : gnomonicProj m w'.1 = gnomonicProj m (w'.1 - northPoleVec m) := by
          ext j; simp [gnomonicProj, Fin.init, northPoleVec]
        rw [heq]
        have hproj_le : ∀ z : E (m + 1), ‖gnomonicProj m z‖ ≤ ‖z‖ := fun z => by
          rw [← (gnomonicEmbed m).norm_map]
          have hsq : ‖gnomonicEmbed m (gnomonicProj m z)‖ ^ 2 ≤ ‖z‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
            have hsum_eq : ∑ i : Fin m, ‖gnomonicEmbed m (gnomonicProj m z) i.castSucc‖ ^ 2 =
                ∑ i : Fin m, ‖z i.castSucc‖ ^ 2 :=
              Finset.sum_congr rfl fun i _ => by simp [gnomonicProj, Fin.init]
            rw [hsum_eq, gnomonicEmbed_apply_last, norm_zero, zero_pow two_ne_zero, add_zero, Fin.sum_univ_castSucc]; exact le_add_of_nonneg_right (sq_nonneg ‖z (Fin.last m)‖)
          nlinarith [norm_nonneg (gnomonicEmbed m (gnomonicProj m z)), norm_nonneg z]
        exact (hproj_le _).trans_lt hdist
      have hinv_le : (w'.1 (Fin.last m))⁻¹ ≤ 2 := by
        rw [inv_le_iff_one_le_mul₀ (by linarith)]; linarith
      calc (w'.1 (Fin.last m))⁻¹ * ‖gnomonicProj m w'.1‖
          < 2 * δ := by
            have := mul_le_mul_of_nonneg_right hinv_le (norm_nonneg (gnomonicProj m w'.1))
            linarith [mul_lt_mul_of_pos_left hproj_lt zero_lt_two]
        _ ≤ r₀ := by linarith [min_le_right (1 / 2 : ℝ) (r₀ / 4)]
    -- `gnomonicSphereInv` is `6`-Lipschitz on `Qv⁻¹ '' ball v δ`.
    have hinv_lip : ∀ w₁ ∈ Metric.ball v δ, ∀ w₂ ∈ Metric.ball v δ,
        ‖gnomonicSphereInv (sphereHomeomorphOfLinearIsometryEquiv Qv.symm w₁) -
          gnomonicSphereInv (sphereHomeomorphOfLinearIsometryEquiv Qv.symm w₂)‖ ≤ 6 * dist w₁ w₂ := by
      intro w₁ hw₁ w₂ hw₂
      set a := sphereHomeomorphOfLinearIsometryEquiv Qv.symm w₁
      set b := sphereHomeomorphOfLinearIsometryEquiv Qv.symm w₂
      have ha_last : (1 / 2 : ℝ) ≤ a.1 (Fin.last m) := (hinv_props w₁ hw₁).1
      have hb_last : (1 / 2 : ℝ) ≤ b.1 (Fin.last m) := (hinv_props w₂ hw₂).1
      have hab : ‖a.1 - b.1‖ = dist w₁ w₂ := by
        change ‖Qv.symm w₁.1 - Qv.symm w₂.1‖ = ‖w₁.1 - w₂.1‖
        rw [← map_sub, Qv.symm.norm_map]
      have hproj_le : ∀ z : E (m + 1), ‖gnomonicProj m z‖ ≤ ‖z‖ := fun z => by
        rw [← (gnomonicEmbed m).norm_map]
        have hsq : ‖gnomonicEmbed m (gnomonicProj m z)‖ ^ 2 ≤ ‖z‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
          have hsum_eq : ∑ i : Fin m, ‖gnomonicEmbed m (gnomonicProj m z) i.castSucc‖ ^ 2 =
              ∑ i : Fin m, ‖z i.castSucc‖ ^ 2 :=
            Finset.sum_congr rfl fun i _ => by simp [gnomonicProj, Fin.init]
          rw [hsum_eq, gnomonicEmbed_apply_last, norm_zero, zero_pow two_ne_zero, add_zero, Fin.sum_univ_castSucc]; exact le_add_of_nonneg_right (sq_nonneg ‖z (Fin.last m)‖)
        nlinarith [norm_nonneg (gnomonicEmbed m (gnomonicProj m z)), norm_nonneg z]
      have hsplit : gnomonicSphereInv a - gnomonicSphereInv b =
          (a.1 (Fin.last m))⁻¹ • gnomonicProj m (a.1 - b.1) +
            ((a.1 (Fin.last m))⁻¹ - (b.1 (Fin.last m))⁻¹) • gnomonicProj m b.1 := by
        simp only [gnomonicSphereInv, map_sub, smul_sub, sub_smul]; abel
      rw [hsplit]
      have h1 : ‖(a.1 (Fin.last m))⁻¹ • gnomonicProj m (a.1 - b.1)‖ ≤ 2 * dist w₁ w₂ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith))]
        have hinv : (a.1 (Fin.last m))⁻¹ ≤ 2 := by rw [inv_le_iff_one_le_mul₀ (by linarith)]; linarith
        calc (a.1 (Fin.last m))⁻¹ * ‖gnomonicProj m (a.1 - b.1)‖
            ≤ 2 * ‖a.1 - b.1‖ := mul_le_mul hinv (hproj_le _) (norm_nonneg _) zero_le_two
          _ = 2 * dist w₁ w₂ := by rw [hab]
      have h2 : ‖((a.1 (Fin.last m))⁻¹ - (b.1 (Fin.last m))⁻¹) • gnomonicProj m b.1‖ ≤ 4 * dist w₁ w₂ := by
        have ha_pos : 0 < a.1 (Fin.last m) := lt_of_lt_of_le (by norm_num) ha_last
        have hb_pos : 0 < b.1 (Fin.last m) := lt_of_lt_of_le (by norm_num) hb_last
        rw [norm_smul, Real.norm_eq_abs,
          show (a.1 (Fin.last m))⁻¹ - (b.1 (Fin.last m))⁻¹ =
            (b.1 (Fin.last m) - a.1 (Fin.last m)) / (a.1 (Fin.last m) * b.1 (Fin.last m)) by
              field_simp [ha_pos.ne', hb_pos.ne'],
          abs_div, abs_of_pos (mul_pos ha_pos hb_pos)]
        have hnum : |b.1 (Fin.last m) - a.1 (Fin.last m)| ≤ dist w₁ w₂ := by
          rw [abs_sub_comm, ← hab]
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (a.1 - b.1) (Fin.last m)
        have hden : (1 / 4 : ℝ) ≤ a.1 (Fin.last m) * b.1 (Fin.last m) := by nlinarith
        have hpb : ‖gnomonicProj m b.1‖ ≤ 1 := by
          exact (hproj_le b.1).trans (mem_sphere_zero_iff_norm.mp b.2).le
        calc |b.1 (Fin.last m) - a.1 (Fin.last m)| / (a.1 (Fin.last m) * b.1 (Fin.last m)) *
              ‖gnomonicProj m b.1‖
            ≤ (dist w₁ w₂ / (1 / 4 : ℝ)) * 1 :=
              mul_le_mul (div_le_div₀ dist_nonneg hnum (by norm_num) hden) hpb (norm_nonneg _) (by positivity)
          _ = 4 * dist w₁ w₂ := by ring
      exact (norm_add_le _ _).trans (by linarith)
    set K_v : ℝ := 6 * (L_loc + (R_u : ℝ) + L_loc + max 0 M_g) + 1
    refine ⟨δ, hδ_pos, K_v, by
      have : 0 ≤ (R_u : ℝ) := NNReal.coe_nonneg _
      have : 0 ≤ max 0 M_g := le_max_left _ _
      dsimp only [K_v]; linarith, fun w₁ hw₁ w₂ hw₂ => ?_⟩
    set y₁ := gnomonicSphereInv (sphereHomeomorphOfLinearIsometryEquiv Qv.symm w₁)
    set y₂ := gnomonicSphereInv (sphereHomeomorphOfLinearIsometryEquiv Qv.symm w₂)
    have hy₁_in : y₁ ∈ Metric.ball (0 : E m) r₀ := (hinv_props w₁ hw₁).2
    have hy₂_in : y₂ ∈ Metric.ball (0 : E m) r₀ := (hinv_props w₂ hw₂).2
    have hw₁_eq : sphereHomeomorphOfLinearIsometryEquiv Qv (gnomonicSphere y₁) = w₁ := by
      have hu1 : sphereHomeomorphOfLinearIsometryEquiv Qv.symm w₁ ∈ upperHemisphere m := by
        change 0 < (sphereHomeomorphOfLinearIsometryEquiv Qv.symm w₁).1 (Fin.last m)
        linarith [(hinv_props w₁ hw₁).1]
      rw [gnomonicSphere_gnomonicSphereInv hu1]; ext; simp [sphereHomeomorphOfLinearIsometryEquiv]
    have hw₂_eq : sphereHomeomorphOfLinearIsometryEquiv Qv (gnomonicSphere y₂) = w₂ := by
      have hu2 : sphereHomeomorphOfLinearIsometryEquiv Qv.symm w₂ ∈ upperHemisphere m := by
        change 0 < (sphereHomeomorphOfLinearIsometryEquiv Qv.symm w₂).1 (Fin.last m)
        linarith [(hinv_props w₂ hw₂).1]
      rw [gnomonicSphere_gnomonicSphereInv hu2]; ext; simp [sphereHomeomorphOfLinearIsometryEquiv]
    obtain ⟨hp1, hl1⟩ := hsupp_chart Qv y₁
    obtain ⟨hp2, hl2⟩ := hsupp_chart Qv y₂
    rw [hw₁_eq] at hp1 hl1; rw [hw₂_eq] at hp2 hl2
    have hsplit_norm : ∀ z : E (m + 1), ‖z‖ ≤ ‖gnomonicProj m z‖ + |z (Fin.last m)| := fun z => by
      have hsq : ‖z‖ ^ 2 = ‖gnomonicProj m z‖ ^ 2 + |z (Fin.last m)| ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc,
          Real.norm_eq_abs, sq_abs]
        rfl
      nlinarith [norm_nonneg z, norm_nonneg (gnomonicProj m z), abs_nonneg (z (Fin.last m))]
    have hnorm_eq : ‖suppPt w₁ - suppPt w₂‖ = ‖Qv.symm (suppPt w₁) - Qv.symm (suppPt w₂)‖ := by
      rw [← map_sub, Qv.symm.norm_map]
    rw [hnorm_eq]
    have h1 := hsplit_norm (Qv.symm (suppPt w₁) - Qv.symm (suppPt w₂))
    rw [map_sub, hp1, hp2, PiLp.sub_apply, hl1, hl2] at h1
    have hgrad_d : ‖∇ (gnomonicSupportFn L Qv) y₁ - ∇ (gnomonicSupportFn L Qv) y₂‖ ≤ L_loc * ‖y₁ - y₂‖ := by
      rw [norm_sub_rev, norm_sub_rev y₁ y₂]
      exact hlip_grad y₁ (Metric.ball_subset_ball (min_le_right _ _) hy₁_in)
        y₂ (Metric.ball_subset_ball (min_le_right _ _) hy₂_in)
    have hu_d : |gnomonicSupportFn L Qv y₁ - gnomonicSupportFn L Qv y₂| ≤ (R_u : ℝ) * ‖y₁ - y₂‖ := by
      simpa [Real.dist_eq, dist_eq_norm] using hR_u.dist_le_mul y₁ y₂
    have hinner_d : |⟪∇ (gnomonicSupportFn L Qv) y₁, y₁⟫ - ⟪∇ (gnomonicSupportFn L Qv) y₂, y₂⟫| ≤
        (L_loc + max 0 M_g) * ‖y₁ - y₂‖ := by
      have hsplit_i : ⟪∇ (gnomonicSupportFn L Qv) y₁, y₁⟫ - ⟪∇ (gnomonicSupportFn L Qv) y₂, y₂⟫ =
          ⟪∇ (gnomonicSupportFn L Qv) y₁ - ∇ (gnomonicSupportFn L Qv) y₂, y₁⟫ +
          ⟪∇ (gnomonicSupportFn L Qv) y₂, y₁ - y₂⟫ := by
        rw [inner_sub_left, inner_sub_right]; ring
      rw [hsplit_i]
      have ha : |⟪∇ (gnomonicSupportFn L Qv) y₁ - ∇ (gnomonicSupportFn L Qv) y₂, y₁⟫| ≤
          L_loc * ‖y₁ - y₂‖ := by
        have hy₁_le1 : ‖y₁‖ ≤ 1 := (mem_ball_zero_iff.mp hy₁_in).le.trans (min_le_left _ _)
        calc _ ≤ ‖∇ (gnomonicSupportFn L Qv) y₁ - ∇ (gnomonicSupportFn L Qv) y₂‖ * ‖y₁‖ :=
              abs_real_inner_le_norm _ _
          _ ≤ (L_loc * ‖y₁ - y₂‖) * 1 := mul_le_mul hgrad_d hy₁_le1 (norm_nonneg _) (by positivity)
          _ = L_loc * ‖y₁ - y₂‖ := mul_one _
      have hb : |⟪∇ (gnomonicSupportFn L Qv) y₂, y₁ - y₂⟫| ≤ max 0 M_g * ‖y₁ - y₂‖ :=
        (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right
            ((hM_g y₂ (Metric.ball_subset_closedBall hy₂_in)).trans (le_max_right _ _)) (norm_nonneg _))
      exact (abs_add_le _ _).trans (by linarith)
    have hlast_d : |(gnomonicSupportFn L Qv y₁ - ⟪∇ (gnomonicSupportFn L Qv) y₁, y₁⟫) -
        (gnomonicSupportFn L Qv y₂ - ⟪∇ (gnomonicSupportFn L Qv) y₂, y₂⟫)| ≤
        ((R_u : ℝ) + L_loc + max 0 M_g) * ‖y₁ - y₂‖ := by
      have heq : (gnomonicSupportFn L Qv y₁ - ⟪∇ (gnomonicSupportFn L Qv) y₁, y₁⟫) -
          (gnomonicSupportFn L Qv y₂ - ⟪∇ (gnomonicSupportFn L Qv) y₂, y₂⟫) =
          (gnomonicSupportFn L Qv y₁ - gnomonicSupportFn L Qv y₂) -
          (⟪∇ (gnomonicSupportFn L Qv) y₁, y₁⟫ - ⟪∇ (gnomonicSupportFn L Qv) y₂, y₂⟫) := by ring
      rw [heq]; exact (abs_sub _ _).trans (by linarith)
    have htot_y : ‖Qv.symm (suppPt w₁) - Qv.symm (suppPt w₂)‖ ≤
        (L_loc + (R_u : ℝ) + L_loc + max 0 M_g) * ‖y₁ - y₂‖ := by linarith
    have hy_lip := hinv_lip w₁ hw₁ w₂ hw₂
    have hcoeff_nn : 0 ≤ L_loc + (R_u : ℝ) + L_loc + max 0 M_g := by
      have : 0 ≤ (R_u : ℝ) := NNReal.coe_nonneg _
      have : 0 ≤ max 0 M_g := le_max_left _ _
      linarith
    calc ‖Qv.symm (suppPt w₁) - Qv.symm (suppPt w₂)‖
        ≤ (L_loc + (R_u : ℝ) + L_loc + max 0 M_g) * (6 * dist w₁ w₂) :=
          htot_y.trans (mul_le_mul_of_nonneg_left hy_lip hcoeff_nn)
      _ ≤ K_v * dist w₁ w₂ := by
          dsimp only [K_v]; nlinarith [dist_nonneg (x := w₁) (y := w₂)]
  -- Global Lipschitz of `suppPt` on compact `Sphere (m + 1)` by finite subcover.
  have : CompactSpace (Sphere (m + 1)) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E (m + 1)) 1)
  have hcomp_sph : IsCompact (Set.univ : Set (Sphere (m + 1))) := isCompact_univ
  choose δ_f hδ_f_pos K_f hK_f_pos hlip_f using hloc_supp
  obtain ⟨t, ht_cov⟩ := hcomp_sph.elim_nhds_subcover (fun v => Metric.ball v (δ_f v / 2))
    (fun v _ => Metric.ball_mem_nhds v (half_pos (hδ_f_pos v)))
  have ht_ne : t.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hv₀ : (⟨northPoleVec m, by simp [northPoleVec]⟩ : Sphere (m + 1)) ∈
        ⋃ v ∈ t, Metric.ball v (δ_f v / 2) := ht_cov.2 (mem_univ _)
    simp [hemp] at hv₀
  set δ_min : ℝ := t.inf' ht_ne (fun v => δ_f v / 2)
  have hδ_min_pos : 0 < δ_min := (Finset.lt_inf'_iff ht_ne).mpr fun v _ => half_pos (hδ_f_pos v)
  set K_max : ℝ := t.sup' ht_ne K_f
  have hK_max_pos : 0 < K_max := by
    obtain ⟨v₀, hv₀⟩ := ht_ne; exact (hK_f_pos v₀).trans_le (Finset.le_sup' K_f hv₀)
  obtain ⟨R_L, hR_L_pos, hR_L⟩ := L.isBounded.exists_pos_norm_le
  set L_supp : ℝ := max K_max (2 * R_L / δ_min)
  have hL_supp_pos : 0 < L_supp := lt_of_lt_of_le hK_max_pos (le_max_left _ _)
  have hsupp_glob : ∀ w₁ w₂ : Sphere (m + 1), ‖suppPt w₁ - suppPt w₂‖ ≤ L_supp * dist w₁ w₂ := by
    intro w₁ w₂
    by_cases hclose : dist w₁ w₂ < δ_min
    · have hw₁_mem : w₁ ∈ ⋃ v ∈ t, Metric.ball v (δ_f v / 2) := ht_cov.2 (mem_univ w₁)
      simp only [Set.mem_iUnion, exists_prop] at hw₁_mem
      obtain ⟨v, hvt, hw₁_ball⟩ := hw₁_mem
      have hδ_le : δ_min ≤ δ_f v / 2 := Finset.inf'_le (fun u => δ_f u / 2) hvt
      have hw₁_v : w₁ ∈ Metric.ball v (δ_f v) := Metric.ball_subset_ball (by linarith [hδ_f_pos v]) hw₁_ball
      have hw₂_v : w₂ ∈ Metric.ball v (δ_f v) := by
        rw [Metric.mem_ball]
        have h1 : dist w₁ v < δ_f v / 2 := Metric.mem_ball.mp hw₁_ball
        have h2 : dist w₂ w₁ < δ_f v / 2 := by rw [dist_comm]; exact hclose.trans_le hδ_le
        linarith [dist_triangle w₂ w₁ v]
      have hKv : K_f v ≤ L_supp := (Finset.le_sup' K_f hvt).trans (le_max_left _ _)
      exact (hlip_f v w₁ hw₁_v w₂ hw₂_v).trans (mul_le_mul_of_nonneg_right hKv dist_nonneg)
    · push Not at hclose
      have hbd : ‖suppPt w₁ - suppPt w₂‖ ≤ 2 * R_L :=
        (norm_sub_le _ _).trans (by linarith [hR_L _ (hsupp_mem w₁), hR_L _ (hsupp_mem w₂)])
      calc ‖suppPt w₁ - suppPt w₂‖ ≤ 2 * R_L := hbd
        _ = (2 * R_L / δ_min) * δ_min := (div_mul_cancel₀ _ hδ_min_pos.ne').symm
        _ ≤ (2 * R_L / δ_min) * dist w₁ w₂ := mul_le_mul_of_nonneg_left hclose (by positivity)
        _ ≤ L_supp * dist w₁ w₂ := mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg
  -- Conclude global Lipschitz of `∇ (gnomonicSupportFn L Q)` on all of `E m`!
  refine ⟨2 * L_supp, by positivity, fun x y => ?_⟩
  set wx := sphereHomeomorphOfLinearIsometryEquiv Q (gnomonicSphere x)
  set wy := sphereHomeomorphOfLinearIsometryEquiv Q (gnomonicSphere y)
  have hgx := (hsupp_chart Q x).1
  have hgy := (hsupp_chart Q y).1
  rw [← hgx, ← hgy, ← map_sub]
  have hproj_le : ∀ z : E (m + 1), ‖gnomonicProj m z‖ ≤ ‖z‖ := fun z => by
    rw [← (gnomonicEmbed m).norm_map]
    have hsq : ‖gnomonicEmbed m (gnomonicProj m z)‖ ^ 2 ≤ ‖z‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
      have hsum_eq : ∑ i : Fin m, ‖gnomonicEmbed m (gnomonicProj m z) i.castSucc‖ ^ 2 =
          ∑ i : Fin m, ‖z i.castSucc‖ ^ 2 :=
        Finset.sum_congr rfl fun i _ => by simp [gnomonicProj, Fin.init]
      rw [hsum_eq, gnomonicEmbed_apply_last, norm_zero, zero_pow two_ne_zero, add_zero, Fin.sum_univ_castSucc]; exact le_add_of_nonneg_right (sq_nonneg ‖z (Fin.last m)‖)
    nlinarith [norm_nonneg (gnomonicEmbed m (gnomonicProj m z)), norm_nonneg z]
  have hdist_w : dist wx wy ≤ 2 * ‖x - y‖ := by
    change ‖Q (gnomonicSphere x).1 - Q (gnomonicSphere y).1‖ ≤ 2 * ‖x - y‖
    rw [← map_sub, Q.norm_map]
    exact norm_gnomonicSphere_sub_le x y
  calc ‖gnomonicProj m (Q.symm (suppPt wx) - Q.symm (suppPt wy))‖
      ≤ ‖Q.symm (suppPt wx) - Q.symm (suppPt wy)‖ := hproj_le _
    _ = ‖suppPt wx - suppPt wy‖ := by rw [← map_sub, Q.symm.norm_map]
    _ ≤ L_supp * dist wx wy := hsupp_glob wx wy
    _ ≤ L_supp * (2 * ‖x - y‖) := mul_le_mul_of_nonneg_left hdist_w hL_supp_pos.le
    _ = (2 * L_supp) * ‖x - y‖ := by ring

end GnomonicGlobalC11

end

end CurvatureImageIterations

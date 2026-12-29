module

public import CurvatureImageIterations.PDE.GnomonicMongeAmpere
public import ExtraTauCeti.Analysis.Convex.MongeAmpere.Affine
public import ExtraTauCeti.Analysis.Convex.MongeAmpere.Engulfing
public import ExtraTauCeti.Analysis.Convex.MongeAmpere.GradientHolder
public import TauCeti.Analysis.Convex.ContinuousFDeriv
public import ExtraTauCeti.Analysis.Convex.FenchelMoreau
public import Mathlib.Analysis.LocallyConvex.Separation

@[expose] public section

/-!
# Caffarelli Strict Convexity, `C¹`, and `C^{1,α}` Regularity

Using the Aleksandrov Monge–Ampère equation from `GnomonicMongeAmpere.lean` and the TauCeti
section/engulfing/Hölder-gradient machinery (`Engulfing.lean`, `GradientHolder.lean`), this module
proves unconditionally that for any `1 ≤ m` and any convex body `L ∈ 𝒦_o` in `ℝ^{m+1}` possessing a
positive continuous curvature function `f_L`:
1. **Caffarelli localization / strict convexity** (`subsingleton_zeroSet_of_mongeAmpereMeasure_bounds`):
   if a nonnegative convex function on a bounded open convex domain `Ω ⊂ ℝ^m` is strictly positive
   on `frontier Ω` and satisfies two-sided Aleksandrov Monge–Ampère bounds `λ ≤ MA_u ≤ Λ` on `Ω`,
   then its zero set `{y ∈ Ω | u y = 0}` is a subsingleton.
2. **Unique outer normal (`L` has no corners)** (`unique_outerNormal_of_hasCurvatureFn`):
   every boundary point of `L` has a unique outer unit normal, so every gnomonic support function
   `u_{L, Q}` is strictly convex.
3. **Unique supporting point (`L` has no flat spots)** (`unique_supportPoint_of_hasCurvatureFn`):
   by Fenchel–Moreau duality applied to `u_{L, Q}^*` on `interior (π(L))`, every supporting
   hyperplane touches `L` at a unique point.
4. **Global `C¹` and local `C^{1,α}` regularity** (`contDiff_one_gnomonicSupportFn`,
   `exists_holderOnWith_gradient_gnomonicSupportFn`):
   every gnomonic support function `u_{L, Q}` is `C¹` on `ℝ^m`, strictly convex with compactly
   contained sections, and locally `C^{1,α}` on every compact subset of `ℝ^m`.
-/

open scoped RealInnerProductSpace Pointwise Topology ENNReal NNReal ContDiff Gradient Classical
open Set Metric Filter MeasureTheory

namespace CurvatureImageIterations

noncomputable section

/-! ### Householder orthogonal map sending `northPoleVec m` to any unit vector -/

/-- Householder orthogonal reflection across the hyperplane orthogonal to `w ≠ 0`. -/
private def householderReflect {n : ℕ} {w : E n} (hw : w ≠ 0) : E n ≃ₗᵢ[ℝ] E n := by
  have hw2 : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
  let f : E n →ₗ[ℝ] E n :=
    LinearMap.id - ((2 / ‖w‖ ^ 2 : ℝ) • (LinearMap.toSpanSingleton ℝ (E n) w).comp (innerSL ℝ w).toLinearMap)
  have hf_apply : ∀ x : E n, f x = x - (2 * ⟪w, x⟫ / ‖w‖ ^ 2) • w := fun x => by
    simp only [f, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      ContinuousLinearMap.coe_coe, innerSL_apply_apply, LinearMap.toSpanSingleton_apply, smul_smul,
      div_mul_eq_mul_div]
  have hf_inv : ∀ x : E n, f (f x) = x := fun x => by
    rw [hf_apply, hf_apply, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    have hcoeff : 2 * (⟪w, x⟫ - 2 * ⟪w, x⟫ / ‖w‖ ^ 2 * ‖w‖ ^ 2) / ‖w‖ ^ 2 = -(2 * ⟪w, x⟫ / ‖w‖ ^ 2) := by
      field_simp [hw2]; ring
    rw [hcoeff, neg_smul, sub_neg_eq_add, sub_add_cancel]
  have hf_norm : ∀ x : E n, ‖f x‖ = ‖x‖ := fun x => by
    have hsq : ‖f x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [hf_apply, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        real_inner_smul_right, real_inner_comm x w]
      field_simp [hw2]; ring
    nlinarith [norm_nonneg (f x), norm_nonneg x]
  exact
    { toLinearEquiv := LinearEquiv.ofInvolutive f hf_inv
      norm_map' := hf_norm }

private lemma householderReflect_apply {n : ℕ} {w : E n} (hw : w ≠ 0) (x : E n) :
    householderReflect hw x = x - (2 * ⟪w, x⟫ / ‖w‖ ^ 2) • w := by
  change ((LinearMap.id - ((2 / ‖w‖ ^ 2 : ℝ) •
    (LinearMap.toSpanSingleton ℝ (E n) w).comp (innerSL ℝ w).toLinearMap) : E n →ₗ[ℝ] E n)) x = _
  simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    ContinuousLinearMap.coe_coe, innerSL_apply_apply, LinearMap.toSpanSingleton_apply, smul_smul,
    div_mul_eq_mul_div]

/-- For any unit vector `e ∈ E (m + 1)`, there exists an orthogonal transformation `Q` sending
`northPoleVec m` to `e`. -/
lemma exists_orth_map_northPole {m : ℕ} {e : E (m + 1)} (he : ‖e‖ = 1) :
    ∃ Q : E (m + 1) ≃ₗᵢ[ℝ] E (m + 1), Q (northPoleVec m) = e := by
  by_cases h : e = northPoleVec m
  · exact ⟨LinearIsometryEquiv.refl ℝ (E (m + 1)), by simp [h]⟩
  · have hw : e - northPoleVec m ≠ 0 := sub_ne_zero.mpr h
    refine ⟨householderReflect hw, ?_⟩
    set w := e - northPoleVec m
    have hw2 : ‖w‖ ^ 2 = 2 - 2 * ⟪northPoleVec m, e⟫ := by
      dsimp only [w]
      rw [norm_sub_sq_real, he, norm_northPoleVec, real_inner_comm e]
      ring
    have hin : ⟪w, northPoleVec m⟫ = ⟪northPoleVec m, e⟫ - 1 := by
      dsimp only [w]
      rw [inner_sub_left, real_inner_comm e, real_inner_self_eq_norm_sq, norm_northPoleVec]; ring
    have hw2_ne : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
    have h1ne : 1 - ⟪northPoleVec m, e⟫ ≠ 0 := by
      intro h0; apply hw2_ne; rw [hw2]; linarith
    have hcoeff : 2 * ⟪w, northPoleVec m⟫ / ‖w‖ ^ 2 = -1 := by
      rw [hin, hw2]
      have : 2 - 2 * ⟪northPoleVec m, e⟫ = 2 * (1 - ⟪northPoleVec m, e⟫) := by ring
      rw [this]; field_simp [h1ne]; ring
    rw [householderReflect_apply, hcoeff, neg_one_smul, sub_neg_eq_add]
    change northPoleVec m + (e - northPoleVec m) = e; abel

/-- If a convex set `S ⊆ E d` contains `0` in its interior and a continuous linear functional `ℓ`
is bounded above by `c` on `interior S`, then `ℓ z ≤ c` for every `z ∈ S`. -/
private lemma apply_le_of_lt_on_interior {d : ℕ} {S : Set (E d)} (hS_conv : Convex ℝ S)
    (h0S : (0 : E d) ∈ interior S) {ℓ : E d →L[ℝ] ℝ} {c : ℝ}
    (hℓ : ∀ x ∈ interior S, ℓ x < c) {z : E d} (hz : z ∈ S) : ℓ z ≤ c := by
  obtain ⟨ε₀, hε₀_pos, hε₀_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0S)
  have hmem_int : ∀ t : ℝ, 0 < t → t < 1 → (1 - t) • z ∈ interior S := fun t ht0 ht1 => by
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
    refine ⟨t * ε₀, mul_pos ht0 hε₀_pos, fun q hq => ?_⟩
    set v : E d := t⁻¹ • (q - (1 - t) • z)
    have hv_ball : v ∈ Metric.ball (0 : E d) ε₀ := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht0.le)]
      rw [mem_ball, dist_eq_norm] at hq
      rw [inv_mul_lt_iff₀ ht0]; linarith
    have hq_eq : q = (1 - t) • z + t • v := by
      dsimp only [v]; rw [smul_smul, mul_inv_cancel₀ ht0.ne', one_smul]; abel
    rw [hq_eq]
    exact hS_conv hz (hε₀_sub hv_ball) (by linarith) ht0.le (by ring)
  have hlt_t : ∀ t : ℝ, 0 < t → t < 1 → (1 - t) * ℓ z < c := fun t ht0 ht1 => by
    have := hℓ ((1 - t) • z) (hmem_int t ht0 ht1)
    rwa [map_smul, smul_eq_mul] at this
  by_contra hgt; push Not at hgt
  set t : ℝ := min (1 / 2) ((ℓ z - c) / (2 * (|ℓ z| + 1)))
  have ht0 : 0 < t := lt_min (by norm_num) (by positivity)
  have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have ht_le : t ≤ (ℓ z - c) / (2 * (|ℓ z| + 1)) := min_le_right _ _
  have hprod : t * |ℓ z| ≤ (ℓ z - c) / 2 := by
    have h1 : t * (|ℓ z| + 1) ≤ (ℓ z - c) / 2 := by
      have h2 := mul_le_mul_of_nonneg_right ht_le (by positivity : (0 : ℝ) ≤ 2 * (|ℓ z| + 1))
      rw [div_mul_cancel₀ _ (by positivity : (2 * (|ℓ z| + 1) : ℝ) ≠ 0)] at h2
      linarith
    nlinarith [ht0]
  have hlt := hlt_t t ht0 ht1
  have habs : t * ℓ z ≤ t * |ℓ z| := mul_le_mul_of_nonneg_left (le_abs_self _) ht0.le
  linarith

/-! ### Caffarelli Localization / Strict Convexity Theorem -/

set_option maxHeartbeats 800000 in
/-- **Caffarelli's strict convexity / localization theorem**: if `u : E m → ℝ` is convex on a
bounded open convex set `Ω`, continuous and nonnegative on `closure Ω`, strictly positive on
`frontier Ω`, and satisfies two-sided Monge–Ampère bounds `λ · vol|_Ω ≤ MA_{u|_Ω} ≤ Λ · vol|_Ω`
with `0 < λ`, `0 < Λ`, then `{y ∈ Ω | u y = 0}` is a subsingleton. -/
theorem subsingleton_zeroSet_of_mongeAmpereMeasure_bounds {m : ℕ}
    {Ω : Set (E m)}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_conv : Convex ℝ Ω)
    {u : E m → ℝ} (hu_conv : ConvexOn ℝ Ω u) (hu_cont : ContinuousOn u (closure Ω))
    (hu_nn : ∀ x ∈ closure Ω, 0 ≤ u x) (hu_fr : ∀ x ∈ frontier Ω, 0 < u x)
    {lam Lam : ℝ≥0} (hlam : 0 < lam) (hLam : 0 < Lam)
    (hlo : (lam : ℝ≥0∞) • (volume : Measure (E m)).restrict Ω ≤
      TauCeti.mongeAmpereMeasure volume (fun x => if x ∈ Ω then (u x : EReal) else ⊤))
    (hhi : TauCeti.mongeAmpereMeasure volume (fun x => if x ∈ Ω then (u x : EReal) else ⊤) ≤
      (Lam : ℝ≥0∞) • (volume : Measure (E m)).restrict Ω) :
    {y ∈ Ω | u y = 0}.Subsingleton := by
  intro z₁ hz₁ z₂ hz₂
  by_contra hne
  let Z : Set (E m) := {y ∈ Ω | u y = 0}
  have hZ_eq : Z = {y ∈ closure Ω | u y = 0} := by
    ext y; simp only [Z, Set.mem_ofPred_eq]
    constructor
    · exact fun ⟨hy, hu0⟩ => ⟨subset_closure hy, hu0⟩
    · rintro ⟨hy_cl, hu0⟩
      refine ⟨?_, hu0⟩
      by_contra hy_not
      have hy_fr : y ∈ frontier Ω := ⟨hy_cl, by rwa [hΩ_open.interior_eq]⟩
      linarith [hu_fr y hy_fr]
  have hZ_closed : IsClosed Z := by
    rw [hZ_eq]
    exact hu_cont.preimage_isClosed_of_isClosed isClosed_closure isClosed_singleton
  have hZ_comp : IsCompact Z := (hΩ_bdd.isCompact_closure).of_isClosed_subset hZ_closed
    (fun y hy => subset_closure hy.1)
  have hZ_conv : Convex ℝ Z := by
    intro x hx y hy a b ha hb hab
    refine ⟨hΩ_conv hx.1 hy.1 ha hb hab, le_antisymm ?_ (hu_nn _ (subset_closure (hΩ_conv hx.1 hy.1 ha hb hab)))⟩
    have h1 := hu_conv.2 hx.1 hy.1 ha hb hab
    rw [hx.2, hy.2, smul_eq_mul, smul_eq_mul, mul_zero, mul_zero, add_zero] at h1
    exact h1
  -- Choose `y₀ ∈ Z` maximizing `‖y - z₁‖` on compact `Z`: `y₀` is a strongly exposed point of `Z`!
  obtain ⟨y₀, hy₀Z, hy₀_max⟩ := hZ_comp.exists_isMaxOn ⟨z₁, hz₁⟩
    (continuous_norm.comp (continuous_id.sub continuous_const)).continuousOn
  set R : ℝ := ‖y₀ - z₁‖
  have hR_pos : 0 < R := by
    have h1 : ‖z₂ - z₁‖ ≤ R := hy₀_max hz₂
    have h2 : 0 < ‖z₂ - z₁‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne))
    linarith
  set e : E m := R⁻¹ • (y₀ - z₁)
  have he_norm : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le), inv_mul_cancel₀ hR_pos.ne']
  have hZ_le : ∀ y ∈ Z, ⟪y - y₀, e⟫ ≤ 0 := fun y hy => by
    have hnorm : ‖y - z₁‖ ≤ R := hy₀_max hy
    have hsq : ‖y - z₁‖ ^ 2 ≤ R ^ 2 := sq_le_sq' (by linarith [norm_nonneg (y - z₁)]) hnorm
    have hdecomp : y - z₁ = (y - y₀) + (y₀ - z₁) := by abel
    rw [hdecomp, norm_add_sq_real] at hsq
    have hinner : ⟪y - y₀, y₀ - z₁⟫ ≤ 0 := by nlinarith [sq_nonneg ‖y - y₀‖]
    rw [real_inner_smul_right]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hR_pos.le) hinner
  have hz₁_inner : ⟪z₁ - y₀, e⟫ = -R := by
    have h1 : z₁ - y₀ = -(y₀ - z₁) := by abel
    rw [h1, inner_neg_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
      show ‖y₀ - z₁‖ = R from rfl]
    field_simp [hR_pos.ne']
  -- Let `a = R / 2` and `z = (3 / 4) • y₀ + (1 / 4) • z₁ ∈ Z`, so `⟪z - y₀, e⟫ = -a / 2`.
  set a : ℝ := R / 2
  have ha_pos : 0 < a := half_pos hR_pos
  set z : E m := ((3 / 4 : ℝ) • y₀ + (1 / 4 : ℝ) • z₁)
  have hzZ : z ∈ Z := hZ_conv hy₀Z hz₁ (by norm_num) (by norm_num) (by norm_num)
  have hz_inner : ⟪z - y₀, e⟫ = -(a / 2) := by
    have h1 : z - y₀ = (1 / 4 : ℝ) • (z₁ - y₀) := by
      dsimp only [z]
      calc (3 / 4 : ℝ) • y₀ + (1 / 4 : ℝ) • z₁ - y₀
          = (1 / 4 : ℝ) • z₁ + (-(1 / 4 : ℝ)) • y₀ := by module
        _ = (1 / 4 : ℝ) • (z₁ - y₀) := by rw [smul_sub]; module
    rw [h1, real_inner_smul_left, hz₁_inner]
    dsimp only [a]; ring
  -- Get the universal engulfing constant `C` from `TauCeti`.
  obtain ⟨C, hC⟩ := TauCeti.exists_add_smul_sub_mem_of_mongeAmpereMeasure_le (volume : Measure (E m))
  set t₀ : ℝ := (lam : ℝ) / (2 * ((C : ℝ) + 1) * (Lam : ℝ) * (2 : ℝ) ^ m)
  have ht₀_pos : 0 < t₀ := by
    have hlam' : (0 : ℝ) < lam := NNReal.coe_pos.mpr hlam
    have hLam' : (0 : ℝ) < Lam := NNReal.coe_pos.mpr hLam
    have hC' : (0 : ℝ) ≤ C := C.coe_nonneg
    positivity
  set δ : ℝ := min a (t₀ * a / 4)
  have hδ_pos : 0 < δ := lt_min ha_pos (by positivity)
  have hδ_le_a : δ ≤ a := min_le_left _ _
  have hδ_le_ta : δ ≤ t₀ * a / 4 := min_le_right _ _
  -- Find `M > 0` bounding `⟪x - y₀, e⟫ + a` on `closure Ω`.
  have hlin_cont : Continuous (fun x : E m => ⟪x - y₀, e⟫ + a) :=
    ((continuous_id.sub continuous_const).inner continuous_const).add continuous_const
  obtain ⟨M₀, hM₀⟩ := hΩ_bdd.isCompact_closure.exists_bound_of_continuousOn hlin_cont.continuousOn
  set M : ℝ := max 1 M₀
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left 1 M₀)
  have hM_bd : ∀ x ∈ closure Ω, ⟪x - y₀, e⟫ + a ≤ M := fun x hx =>
    (le_abs_self _).trans (((Real.norm_eq_abs _).symm ▸ hM₀ x hx).trans (le_max_right 1 M₀))
  -- Find `c_fr > 0` with `u ≥ c_fr` on compact `frontier Ω` (if nonempty).
  have hc_fr : ∃ c₁ > 0, ∀ x ∈ frontier Ω, c₁ ≤ u x := by
    by_cases hne_fr : (frontier Ω).Nonempty
    · obtain ⟨x₁, hx₁, hx₁_min⟩ := (hΩ_bdd.isCompact_closure.of_isClosed_subset isClosed_frontier
        frontier_subset_closure).exists_isMinOn hne_fr (hu_cont.mono frontier_subset_closure)
      exact ⟨u x₁, hu_fr x₁ hx₁, fun x hx => hx₁_min hx⟩
    · exact ⟨1, one_pos, fun x hx => (hne_fr ⟨x, hx⟩).elim⟩
  obtain ⟨c₁, hc₁_pos, hc₁⟩ := hc_fr
  -- Find `c_δ > 0` with `u ≥ c_δ` on compact `K_δ = {x ∈ closure Ω | δ ≤ ⟪x - y₀, e⟫}`.
  let Kδ : Set (E m) := {x ∈ closure Ω | δ ≤ ⟪x - y₀, e⟫}
  have hKδ_comp : IsCompact Kδ :=
    hΩ_bdd.isCompact_closure.of_isClosed_subset
      (isClosed_closure.inter (isClosed_le continuous_const
        (show Continuous (fun x : E m => ⟪x - y₀, e⟫) from
          (continuous_id.sub continuous_const).inner continuous_const)))
      (fun _ hx => hx.1)
  have hc_δ : ∃ c₂ > 0, ∀ x ∈ Kδ, c₂ ≤ u x := by
    by_cases hne_K : Kδ.Nonempty
    · obtain ⟨x₂, hx₂, hx₂_min⟩ := hKδ_comp.exists_isMinOn hne_K (hu_cont.mono fun _ hx => hx.1)
      have hx₂_pos : 0 < u x₂ := by
        have hnn := hu_nn x₂ hx₂.1
        rcases hnn.eq_or_lt with heq | hlt
        · exfalso
          have hx₂Z : x₂ ∈ Z := by rw [hZ_eq]; exact ⟨hx₂.1, heq.symm⟩
          linarith [hZ_le x₂ hx₂Z, hx₂.2]
        · exact hlt
      exact ⟨u x₂, hx₂_pos, fun x hx => hx₂_min hx⟩
    · exact ⟨1, one_pos, fun x hx => (hne_K ⟨x, hx⟩).elim⟩
  obtain ⟨c₂, hc₂_pos, hc₂⟩ := hc_δ
  -- Choose `ε > 0` so small that `v x = u x - ε * (⟪x - y₀, e⟫ + a)` is positive on `frontier Ω` and `K_δ`.
  set ε : ℝ := min c₁ c₂ / (2 * M)
  have hε_pos : 0 < ε := by positivity
  let v : E m → ℝ := fun x => u x - ε * (⟪x - y₀, e⟫ + a)
  let G : Set (E m) := {x ∈ Ω | v x < 0}
  have hv_cont : ContinuousOn v (closure Ω) :=
    hu_cont.sub (continuous_const.mul
      (((continuous_id.sub continuous_const).inner continuous_const).add continuous_const)).continuousOn
  have hv_conv : ConvexOn ℝ Ω v := by
    refine ⟨hΩ_conv, fun x hx y hy s t hs ht hst => ?_⟩
    have hu_le := hu_conv.2 hx hy hs ht hst
    have hlin : ⟪s • x + t • y - y₀, e⟫ + a = s * (⟪x - y₀, e⟫ + a) + t * (⟪y - y₀, e⟫ + a) := by
      have hsub : s • x + t • y - y₀ = s • (x - y₀) + t • (y - y₀) := by
        rw [smul_sub, smul_sub]
        have h1 : s • y₀ + t • y₀ = y₀ := by rw [← add_smul, hst, one_smul]
        calc s • x + t • y - y₀ = s • x + t • y - (s • y₀ + t • y₀) := by rw [h1]
          _ = s • x - s • y₀ + (t • y - t • y₀) := by abel
      rw [hsub, inner_add_left, real_inner_smul_left, real_inner_smul_left]
      have : a = s * a + t * a := by rw [← add_mul, hst, one_mul]
      linarith
    simp only [v, smul_eq_mul] at hu_le ⊢
    rw [hlin]
    nlinarith
  have hv_fr_pos : ∀ x ∈ frontier Ω, 0 < v x := fun x hx => by
    have h1 : c₁ ≤ u x := hc₁ x hx
    have h2 : ⟪x - y₀, e⟫ + a ≤ M := hM_bd x (frontier_subset_closure hx)
    have h3 : ε * M ≤ c₁ / 2 := by
      dsimp only [ε]
      calc min c₁ c₂ / (2 * M) * M = min c₁ c₂ / 2 := by field_simp [hM_pos.ne']
        _ ≤ c₁ / 2 := by linarith [min_le_left c₁ c₂]
    have h4 : ε * (⟪x - y₀, e⟫ + a) ≤ ε * M := mul_le_mul_of_nonneg_left h2 hε_pos.le
    dsimp only [v]; linarith
  have hv_Kδ_pos : ∀ x ∈ Kδ, 0 < v x := fun x hx => by
    have h1 : c₂ ≤ u x := hc₂ x hx
    have h2 : ⟪x - y₀, e⟫ + a ≤ M := hM_bd x hx.1
    have h3 : ε * M ≤ c₂ / 2 := by
      dsimp only [ε]
      calc min c₁ c₂ / (2 * M) * M = min c₁ c₂ / 2 := by field_simp [hM_pos.ne']
        _ ≤ c₂ / 2 := by linarith [min_le_right c₁ c₂]
    have h4 : ε * (⟪x - y₀, e⟫ + a) ≤ ε * M := mul_le_mul_of_nonneg_left h2 hε_pos.le
    dsimp only [v]; linarith
  have hG_sub_Ω : G ⊆ Ω := fun _ hx => hx.1
  have hG_open : IsOpen G :=
    (hv_cont.mono subset_closure).isOpen_inter_preimage hΩ_open isOpen_Iio
  have hG_bdd : Bornology.IsBounded G := hΩ_bdd.subset hG_sub_Ω
  have hG_conv : Convex ℝ G := by
    intro x hx y hy s t hs ht hst
    refine ⟨hΩ_conv hx.1 hy.1 hs ht hst, ?_⟩
    have h1 := hv_conv.2 hx.1 hy.1 hs ht hst
    have h2 : s * v x + t * v y < 0 := by
      rcases hs.eq_or_lt with rfl | hs'
      · have ht1 : t = 1 := by linarith
        subst ht1; linarith [hy.2]
      · nlinarith [hx.2, hy.2, ht]
    simpa [smul_eq_mul] using h1.trans_lt h2
  have hclG_sub_Ω : closure G ⊆ Ω := by
    intro x hx
    have hx_clΩ : x ∈ closure Ω := closure_mono hG_sub_Ω hx
    have hvx_le : v x ≤ 0 := by
      have hsub : G ⊆ {y ∈ closure Ω | v y ≤ 0} := fun y hy => ⟨subset_closure hy.1, hy.2.le⟩
      have hcl : IsClosed {y ∈ closure Ω | v y ≤ 0} :=
        hv_cont.preimage_isClosed_of_isClosed isClosed_closure isClosed_Iic
      exact (hcl.closure_subset_iff.mpr hsub hx).2
    by_contra hx_not
    have hx_fr : x ∈ frontier Ω := ⟨hx_clΩ, by rwa [hΩ_open.interior_eq]⟩
    linarith [hv_fr_pos x hx_fr]
  have hv_fr_G : ∀ x ∈ frontier G, v x = 0 := fun x hx => by
    have hxΩ : x ∈ Ω := hclG_sub_Ω hx.1
    have hle : v x ≤ 0 := by
      have hsub : G ⊆ {y ∈ closure Ω | v y ≤ 0} := fun y hy => ⟨subset_closure hy.1, hy.2.le⟩
      have hcl : IsClosed {y ∈ closure Ω | v y ≤ 0} :=
        hv_cont.preimage_isClosed_of_isClosed isClosed_closure isClosed_Iic
      exact (hcl.closure_subset_iff.mpr hsub hx.1).2
    have hge : 0 ≤ v x := by
      by_contra hlt; push Not at hlt
      exact hx.2 (hG_open.interior_eq.symm ▸ ⟨hxΩ, hlt⟩)
    exact le_antisymm hle hge
  -- Every `x ∈ G` has `⟪x - y₀, e⟫ < δ`, so `v x ≥ -ε (δ + a)`.
  have hG_inner_lt : ∀ x ∈ G, ⟪x - y₀, e⟫ < δ := fun x hx => by
    by_contra hge; push Not at hge
    have hxK : x ∈ Kδ := ⟨subset_closure hx.1, hge⟩
    linarith [hv_Kδ_pos x hxK, hx.2]
  set k : ℝ := ε * (δ + a)
  set h : ℝ := ε * a
  have hv_low : ∀ x ∈ G, -k ≤ v x := fun x hx => by
    have h1 := hu_nn x (subset_closure hx.1)
    have h2 := hG_inner_lt x hx
    dsimp only [v, k]; nlinarith
  -- Transfer two-sided Monge–Ampère bounds from `u` on `Ω` to `v` on `G`.
  have hMA_v_eq : TauCeti.mongeAmpereMeasure volume (fun x => if x ∈ G then (v x : EReal) else ⊤) =
      (TauCeti.mongeAmpereMeasure volume (fun x => if x ∈ Ω then (u x : EReal) else ⊤)).restrict G := by
    have hres := TauCeti.mongeAmpereMeasure_ite_eq_restrict (μ := (volume : Measure (E m)))
      hG_open hG_conv hG_sub_Ω hv_conv
    rw [hres]
    congr 1
    let ℓ : E m →ₗ[ℝ] ℝ := (-ε) • (innerSL ℝ e).toLinearMap
    let c : ℝ := ε * (⟪y₀, e⟫ - a)
    have hv_eq : (fun x => if x ∈ Ω then (v x : EReal) else ⊤) =
        (fun x => if x ∈ Ω then ((u x + ℓ x + c : ℝ) : EReal) else ⊤) := by
      funext x; by_cases hx : x ∈ Ω
      · simp only [hx, ↓reduceIte, EReal.coe_eq_coe_iff, v, ℓ, c, LinearMap.smul_apply,
          ContinuousLinearMap.coe_coe, innerSL_apply_apply, smul_eq_mul, inner_sub_left,
          real_inner_comm e x]
        ring
      · simp only [hx, ↓reduceIte]
    rw [hv_eq, TauCeti.mongeAmpereMeasure_ite_add_linearMap]
  have hMA_lo : (lam : ℝ≥0∞) • (volume : Measure (E m)).restrict G ≤
      TauCeti.mongeAmpereMeasure volume (fun x => if x ∈ G then (v x : EReal) else ⊤) := by
    rw [hMA_v_eq]
    have h1 := Measure.restrict_mono_measure hlo (s := G)
    rwa [Measure.restrict_smul, Measure.restrict_restrict_of_subset hG_sub_Ω] at h1
  have hMA_hi : TauCeti.mongeAmpereMeasure volume (fun x => if x ∈ G then (v x : EReal) else ⊤) G ≤
      Lam * volume G := by
    rw [hMA_v_eq, Measure.restrict_apply_self]
    have h1 := hhi G
    rwa [smul_apply, Measure.restrict_apply hG_open.measurableSet,
      Set.inter_eq_left.mpr hG_sub_Ω, smul_eq_mul] at h1
  -- Apply `TauCeti.exists_add_smul_sub_mem_of_mongeAmpereMeasure_le` at `y₀, z ∈ G`!
  have hy₀G : y₀ ∈ G := by
    refine ⟨hy₀Z.1, ?_⟩
    simp only [v, hy₀Z.2, sub_self, inner_zero_left, zero_add, zero_sub]
    linarith [mul_pos hε_pos ha_pos]
  have hv_y₀ : v y₀ ≤ -h := by
    simp only [v, h, hy₀Z.2, sub_self, inner_zero_left, zero_add, zero_sub, le_refl]
  have hzG : z ∈ G := by
    refine ⟨hzZ.1, ?_⟩
    simp only [v, hzZ.2, hz_inner, zero_sub]
    have : 0 < ε * (-(a / 2) + a) := mul_pos hε_pos (by linarith)
    linarith
  have hineq : (C : ℝ) * (Lam : ℝ) * k ^ Module.finrank ℝ (E m) * t₀ <
      (lam : ℝ) * h ^ Module.finrank ℝ (E m) := by
    rw [finrank_euclideanSpace_fin]
    have hlam' : (0 : ℝ) < lam := NNReal.coe_pos.mpr hlam
    have hLam' : (0 : ℝ) < Lam := NNReal.coe_pos.mpr hLam
    have hC' : (0 : ℝ) ≤ C := C.coe_nonneg
    have hk_le : k ≤ 2 * h := by dsimp only [k, h]; nlinarith
    have hk_pow : k ^ m ≤ (2 * h) ^ m := pow_le_pow_left₀ (by positivity) hk_le m
    have h1 : (C : ℝ) * (Lam : ℝ) * k ^ m * t₀ ≤ (C : ℝ) * (Lam : ℝ) * (2 * h) ^ m * t₀ := by
      have : 0 ≤ (C : ℝ) * (Lam : ℝ) * t₀ := by positivity
      nlinarith
    have h2 : (C : ℝ) * (Lam : ℝ) * (2 * h) ^ m * t₀ =
        ((C : ℝ) / (2 * ((C : ℝ) + 1))) * ((lam : ℝ) * h ^ m) := by
      dsimp only [t₀]; rw [mul_pow]
      have hd1 : (0 : ℝ) < 2 * ((C : ℝ) + 1) := by positivity
      have hd2 : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      field_simp [hd1.ne', hLam'.ne', hd2.ne']
    have hfrac : (C : ℝ) / (2 * ((C : ℝ) + 1)) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    have hrhs_pos : 0 < (lam : ℝ) * h ^ m := by positivity
    calc (C : ℝ) * (Lam : ℝ) * k ^ m * t₀
        ≤ ((C : ℝ) / (2 * ((C : ℝ) + 1))) * ((lam : ℝ) * h ^ m) := h2 ▸ h1
      _ < 1 * ((lam : ℝ) * h ^ m) := mul_lt_mul_of_pos_right hfrac hrhs_pos
      _ = (lam : ℝ) * h ^ m := one_mul _
  have hwG : y₀ + t₀ • (y₀ - z) ∈ G :=
    hC G v lam Lam h k hG_open hG_bdd (hv_conv.subset hG_sub_Ω hG_conv)
      (hv_cont.mono (closure_mono hG_sub_Ω)) hv_fr_G hv_low hMA_lo hMA_hi
      y₀ hy₀G (by positivity) hv_y₀ z hzG t₀ ht₀_pos.le hineq
  -- Contradiction: `⟪(y₀ + t₀ • (y₀ - z)) - y₀, e⟫ = t₀ * (a / 2)`, yet `< δ ≤ t₀ * a / 4`!
  have hw_lt : ⟪y₀ + t₀ • (y₀ - z) - y₀, e⟫ < δ := hG_inner_lt _ hwG
  have hw_eq : ⟪y₀ + t₀ • (y₀ - z) - y₀, e⟫ = t₀ * (a / 2) := by
    have h1 : y₀ + t₀ • (y₀ - z) - y₀ = (-t₀) • (z - y₀) := by
      rw [add_sub_cancel_left, neg_smul, ← smul_neg, neg_sub]
    rw [h1, real_inner_smul_left, hz_inner]; ring
  linarith [hw_lt, hw_eq, hδ_le_ta, mul_pos ht₀_pos ha_pos]

/-! ### Two-sided Monge–Ampère bounds on balls for `gnomonicSupportFn L Q` -/

/-- On every ball `B(0, R)`, the gnomonic support function `u_{L, Q}` of a body with positive
continuous curvature function `f_L` satisfies uniform two-sided Monge–Ampère bounds. -/
lemma exists_mongeAmpereMeasure_bounds_gnomonicSupportFn {m : ℕ} (hm : 1 ≤ m)
    {L : ConvexBody (E (m + 1))} (hL : HasOriginInInterior L)
    {f_L : PosContSphere (m + 1)}
    (hfL : (mixedVolumeContext (by omega : 2 ≤ m + 1)).HasCurvatureFn L f_L)
    (Q : E (m + 1) ≃ₗᵢ[ℝ] E (m + 1)) {R : ℝ} (hR : 0 < R) :
    ∃ lam Lam : ℝ≥0, 0 < lam ∧ 0 < Lam ∧
      (∀ y ∈ Metric.closedBall (0 : E m) R,
        (lam : ℝ) ≤ (1 + ‖y‖ ^ 2) ^ (-((m + 2 : ℝ) / 2)) *
          f_L (sphereHomeomorphOfLinearIsometryEquiv Q (gnomonicSphere y)) ∧
        (1 + ‖y‖ ^ 2) ^ (-((m + 2 : ℝ) / 2)) *
          f_L (sphereHomeomorphOfLinearIsometryEquiv Q (gnomonicSphere y)) ≤ (Lam : ℝ)) ∧
      (lam : ℝ≥0∞) • (volume : Measure (E m)).restrict (Metric.ball 0 R) ≤
        TauCeti.mongeAmpereMeasure volume
          (fun y : E m => if y ∈ Metric.ball (0 : E m) R then (gnomonicSupportFn L Q y : EReal) else ⊤) ∧
      TauCeti.mongeAmpereMeasure volume
          (fun y : E m => if y ∈ Metric.ball (0 : E m) R then (gnomonicSupportFn L Q y : EReal) else ⊤) ≤
        (Lam : ℝ≥0∞) • (volume : Measure (E m)).restrict (Metric.ball 0 R) := by
  let w : E m → ℝ := fun y => (1 + ‖y‖ ^ 2) ^ (-((m + 2 : ℝ) / 2)) *
    f_L (sphereHomeomorphOfLinearIsometryEquiv Q (gnomonicSphere y))
  have hw_cont : Continuous w :=
    ((continuous_const.add (continuous_norm.pow 2)).rpow_const fun y =>
      Or.inl (by positivity : (0 : ℝ) < 1 + ‖y‖ ^ 2).ne').mul
      (f_L.continuous.comp ((sphereHomeomorphOfLinearIsometryEquiv Q).continuous.comp
        (continuous_gnomonicSphere m)))
  have hw_pos : ∀ y : E m, 0 < w y := fun y =>
    mul_pos (Real.rpow_pos_of_pos (by positivity) _) (f_L.pos _)
  have hcomp : IsCompact (Metric.closedBall (0 : E m) R) := isCompact_closedBall 0 R
  have hne : (Metric.closedBall (0 : E m) R).Nonempty := ⟨0, mem_closedBall_self hR.le⟩
  obtain ⟨y_min, hy_min, hmin⟩ := hcomp.exists_isMinOn hne hw_cont.continuousOn
  obtain ⟨y_max, hy_max, hmax⟩ := hcomp.exists_isMaxOn hne hw_cont.continuousOn
  let lam : ℝ≥0 := ⟨w y_min, (hw_pos y_min).le⟩
  let Lam : ℝ≥0 := ⟨w y_max, (hw_pos y_max).le⟩
  have hlam_pos : 0 < lam := NNReal.coe_pos.mp (hw_pos y_min)
  have hLam_pos : 0 < Lam := NNReal.coe_pos.mp (hw_pos y_max)
  have hMA_glob := mongeAmpereMeasure_gnomonicSupportFn_eq hm hL hfL Q
  have hMA_res : TauCeti.mongeAmpereMeasure (volume : Measure (E m))
      (fun y : E m => if y ∈ Metric.ball (0 : E m) R then (gnomonicSupportFn L Q y : EReal) else ⊤) =
      ((volume : Measure (E m)).restrict (Metric.ball 0 R)).withDensity
        (fun y => ENNReal.ofReal (w y)) := by
    have h1 := TauCeti.mongeAmpereMeasure_ite_eq_restrict (μ := (volume : Measure (E m)))
      isOpen_ball (convex_ball (0 : E m) R) (subset_univ _) (convexOn_gnomonicSupportFn L Q)
    simp only [Set.mem_univ, ↓reduceIte] at h1
    rw [h1, hMA_glob, restrict_withDensity measurableSet_ball]
  refine ⟨lam, Lam, hlam_pos, hLam_pos, fun y hy => ⟨hmin hy, hmax hy⟩, ?_, ?_⟩
  · rw [hMA_res]
    refine Measure.le_iff.2 fun s hs => ?_
    rw [smul_apply, smul_eq_mul, withDensity_apply _ hs]
    calc (lam : ℝ≥0∞) * ((volume : Measure (E m)).restrict (Metric.ball 0 R)) s
        = ∫⁻ _ in s, (lam : ℝ≥0∞) ∂((volume : Measure (E m)).restrict (Metric.ball 0 R)) :=
          (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ y in s, ENNReal.ofReal (w y) ∂((volume : Measure (E m)).restrict (Metric.ball 0 R)) := by
          rw [Measure.restrict_restrict hs]
          refine setLIntegral_mono' (hs.inter measurableSet_ball) fun y hy => ?_
          rw [show (lam : ℝ≥0∞) = ENNReal.ofReal (w y_min) from (ENNReal.ofReal_eq_coe_nnreal _).symm]
          exact ENNReal.ofReal_le_ofReal (hmin (Metric.ball_subset_closedBall hy.2))
  · rw [hMA_res]
    refine Measure.le_iff.2 fun s hs => ?_
    rw [smul_apply, smul_eq_mul, withDensity_apply _ hs]
    calc ∫⁻ y in s, ENNReal.ofReal (w y) ∂((volume : Measure (E m)).restrict (Metric.ball 0 R))
        ≤ ∫⁻ _ in s, (Lam : ℝ≥0∞) ∂((volume : Measure (E m)).restrict (Metric.ball 0 R)) := by
          rw [Measure.restrict_restrict hs]
          refine setLIntegral_mono' (hs.inter measurableSet_ball) fun y hy => ?_
          rw [show (Lam : ℝ≥0∞) = ENNReal.ofReal (w y_max) from (ENNReal.ofReal_eq_coe_nnreal _).symm]
          exact ENNReal.ofReal_le_ofReal (hmax (Metric.ball_subset_closedBall hy.2))
      _ = (Lam : ℝ≥0∞) * ((volume : Measure (E m)).restrict (Metric.ball 0 R)) s :=
          setLIntegral_const _ _

/-! ### Part A: Unique outer unit normal (`L` has no corners, `u_{L, Q}` is strictly convex) -/

/-- **Unique outer unit normal**: if `L ∈ 𝒦_o` (`1 ≤ m`) has a positive continuous curvature
function, then no point `p ∈ L` can be supported by two distinct outer unit normals `u₁ ≠ u₂`. -/
theorem unique_outerNormal_of_hasCurvatureFn {m : ℕ} (hm : 1 ≤ m)
    {L : ConvexBody (E (m + 1))} (hL : HasOriginInInterior L)
    {f_L : PosContSphere (m + 1)}
    (hfL : (mixedVolumeContext (by omega : 2 ≤ m + 1)).HasCurvatureFn L f_L)
    {p : E (m + 1)} (hp : p ∈ L)
    {u₁ u₂ : Sphere (m + 1)}
    (hu₁ : ⟪p, u₁.1⟫ = supportOnSphere L u₁)
    (hu₂ : ⟪p, u₂.1⟫ = supportOnSphere L u₂) :
    u₁ = u₂ := by
  -- Since `0 ∈ interior L`, `closedBall 0 r ⊆ L` for some `r > 0`, so `supportOnSphere L u ≥ r > 0`.
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hL)
  have hsup_ge : ∀ u : Sphere (m + 1), r / 2 ≤ supportOnSphere L u := fun u => by
    have hmem : (r / 2) • u.1 ∈ L := hr_sub (by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (half_pos hr_pos).le,
        mem_sphere_zero_iff_norm.mp u.2, mul_one]; linarith)
    have h1 := inner_le_supportFn hmem u.1
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp u.2,
      one_pow, mul_one] at h1
    exact h1
  have hp_pos : 0 < ‖p‖ := by
    have h1 : r / 2 ≤ ⟪p, u₁.1⟫ := hu₁ ▸ hsup_ge u₁
    have h2 : ⟪p, u₁.1⟫ ≤ ‖p‖ * ‖u₁.1‖ := real_inner_le_norm p u₁.1
    rw [mem_sphere_zero_iff_norm.mp u₁.2, mul_one] at h2
    linarith
  set e : E (m + 1) := ‖p‖⁻¹ • p
  have he_norm : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp_pos.le), inv_mul_cancel₀ hp_pos.ne']
  obtain ⟨Q, hQ⟩ := exists_orth_map_northPole he_norm
  have hQp : Q.symm p = ‖p‖ • northPoleVec m := by
    apply Q.injective
    rw [Q.apply_symm_apply, map_smul, hQ]
    simp [e, smul_smul, mul_inv_cancel₀ hp_pos.ne']
  -- Every supporting normal `u` at `p` satisfies `(Q⁻¹ u)_{m+1} > 0`, hence lies in `H⁺`.
  have h_in_H : ∀ u : Sphere (m + 1), ⟪p, u.1⟫ = supportOnSphere L u →
      sphereHomeomorphOfLinearIsometryEquiv Q.symm u ∈ upperHemisphere m := fun u hu => by
    change 0 < (Q.symm u.1) (Fin.last m)
    have hcoord : (Q.symm u.1) (Fin.last m) = ⟪northPoleVec m, Q.symm u.1⟫ := by
      rw [PiLp.inner_apply, Fin.sum_univ_castSucc]
      simp
    rw [hcoord, ← Q.inner_map_map, Q.apply_symm_apply, hQ, real_inner_smul_left, hu]
    exact mul_pos (inv_pos.mpr hp_pos) (lt_of_lt_of_le (half_pos hr_pos) (hsup_ge u))
  set v₁ := sphereHomeomorphOfLinearIsometryEquiv Q.symm u₁
  set v₂ := sphereHomeomorphOfLinearIsometryEquiv Q.symm u₂
  have hv₁ : v₁ ∈ upperHemisphere m := h_in_H u₁ hu₁
  have hv₂ : v₂ ∈ upperHemisphere m := h_in_H u₂ hu₂
  set y₁ := gnomonicSphereInv v₁
  set y₂ := gnomonicSphereInv v₂
  have hy₁_eq : Q (gnomonicSphere y₁).1 = u₁.1 := by
    change Q (gnomonicSphere (gnomonicSphereInv v₁)).1 = u₁.1
    rw [gnomonicSphere_gnomonicSphereInv hv₁]
    exact Q.apply_symm_apply u₁.1
  have hy₂_eq : Q (gnomonicSphere y₂).1 = u₂.1 := by
    change Q (gnomonicSphere (gnomonicSphereInv v₂)).1 = u₂.1
    rw [gnomonicSphere_gnomonicSphereInv hv₂]
    exact Q.apply_symm_apply u₂.1
  -- Consider `w(y) = u_{L, Q}(y) - ‖p‖ ≥ 0` on `B(0, R)`.
  let w : E m → ℝ := fun y => gnomonicSupportFn L Q y - ‖p‖
  have hp_lift : ∀ y : E m, ⟪p, Q (gnomonicLift y)⟫ = ‖p‖ := fun y => by
    rw [← Q.symm.inner_map_map, Q.symm_apply_apply, hQp, real_inner_smul_left, gnomonicLift,
      inner_add_right, real_inner_comm (gnomonicEmbed m y) (northPoleVec m),
      inner_gnomonicEmbed_northPoleVec,
      zero_add, real_inner_self_eq_norm_sq, norm_northPoleVec, one_pow, mul_one]
  have hw_nn : ∀ y : E m, 0 ≤ w y := fun y => by
    have h1 := inner_le_supportFn hp (Q (gnomonicLift y))
    rw [hp_lift y] at h1
    dsimp only [w, gnomonicSupportFn]; linarith
  have hw_zero_of : ∀ y : E m, ∀ u : Sphere (m + 1), Q (gnomonicSphere y).1 = u.1 →
      ⟪p, u.1⟫ = supportOnSphere L u → w y = 0 := fun y u hQu hu => by
    have hlift_pos := norm_gnomonicLift_pos y
    have hvec : Q (gnomonicLift y) = ‖gnomonicLift y‖ • u.1 := by
      rw [← hQu]; change Q (gnomonicLift y) = ‖gnomonicLift y‖ • Q (‖gnomonicLift y‖⁻¹ • gnomonicLift y)
      rw [map_smul, smul_smul, mul_inv_cancel₀ hlift_pos.ne', one_smul]
    have h1 : gnomonicSupportFn L Q y = ‖gnomonicLift y‖ * supportOnSphere L u := by
      rw [gnomonicSupportFn, hvec, supportFn_smul_vec L hlift_pos.le]; rfl
    have h2 : ‖p‖ = ‖gnomonicLift y‖ * ⟪p, u.1⟫ := by
      rw [← hp_lift y, hvec, real_inner_smul_right]
    dsimp only [w]; rw [h1, h2, hu, sub_self]
  have hwy₁ : w y₁ = 0 := hw_zero_of y₁ u₁ hy₁_eq hu₁
  have hwy₂ : w y₂ = 0 := hw_zero_of y₂ u₂ hy₂_eq hu₂
  -- Choose `R` so large that `w > 0` on `frontier (ball 0 R)` and `y₁, y₂ ∈ ball 0 R`.
  set R : ℝ := max (max ‖y₁‖ ‖y₂‖) (2 * ‖p‖ / r) + 1
  have hR_pos : 0 < R := by
    have : 0 ≤ max (max ‖y₁‖ ‖y₂‖) (2 * ‖p‖ / r) := le_trans (norm_nonneg y₁) (le_trans (le_max_left _ _) (le_max_left _ _))
    linarith
  have hy₁B : y₁ ∈ Metric.ball (0 : E m) R := by
    rw [mem_ball_zero_iff]
    have := le_trans (le_max_left ‖y₁‖ ‖y₂‖) (le_max_left _ (2 * ‖p‖ / r))
    linarith
  have hy₂B : y₂ ∈ Metric.ball (0 : E m) R := by
    rw [mem_ball_zero_iff]
    have := le_trans (le_max_right ‖y₁‖ ‖y₂‖) (le_max_left _ (2 * ‖p‖ / r))
    linarith
  have hw_fr : ∀ y ∈ frontier (Metric.ball (0 : E m) R), 0 < w y := fun y hy => by
    have hynorm : ‖y‖ = R := by
      have h1 : y ∈ Metric.sphere (0 : E m) R := by
        rwa [frontier_ball (0 : E m) hR_pos.ne'] at hy
      exact mem_sphere_zero_iff_norm.mp h1
    have hsqrt_gt : R < Real.sqrt (1 + ‖y‖ ^ 2) := by
      rw [hynorm]
      exact (Real.sqrt_sq hR_pos.le).symm.trans_lt (Real.sqrt_lt_sqrt (sq_nonneg R) (by linarith))
    have hR_ge : 2 * ‖p‖ / r < R := by
      have := le_max_right (max ‖y₁‖ ‖y₂‖) (2 * ‖p‖ / r); linarith
    have hu_gt : ‖p‖ < gnomonicSupportFn L Q y := by
      rw [gnomonicSupportFn_eq_mul_supportOnSphere]
      have hsup := hsup_ge (sphereHomeomorphOfLinearIsometryEquiv Q (gnomonicSphere y))
      have h1 : ‖p‖ < (r / 2) * R := by
        have := (div_lt_iff₀ hr_pos).mp hR_ge
        linarith
      calc ‖p‖ < (r / 2) * R := h1
        _ < (r / 2) * Real.sqrt (1 + ‖y‖ ^ 2) := mul_lt_mul_of_pos_left hsqrt_gt (half_pos hr_pos)
        _ ≤ supportOnSphere L (sphereHomeomorphOfLinearIsometryEquiv Q (gnomonicSphere y)) *
              Real.sqrt (1 + ‖y‖ ^ 2) := mul_le_mul_of_nonneg_right hsup (Real.sqrt_nonneg _)
        _ = Real.sqrt (1 + ‖y‖ ^ 2) *
              supportOnSphere L (sphereHomeomorphOfLinearIsometryEquiv Q (gnomonicSphere y)) := mul_comm _ _
    dsimp only [w]; linarith
  -- Apply Caffarelli's strict convexity theorem to `w = u_{L, Q} - ‖p‖` on `ball 0 R`.
  obtain ⟨lam, Lam, hlam, hLam, _, hlo, hhi⟩ :=
    exists_mongeAmpereMeasure_bounds_gnomonicSupportFn hm hL hfL Q hR_pos
  have hMA_w : TauCeti.mongeAmpereMeasure (volume : Measure (E m))
      (fun y => if y ∈ Metric.ball (0 : E m) R then (w y : EReal) else ⊤) =
      TauCeti.mongeAmpereMeasure (volume : Measure (E m))
      (fun y => if y ∈ Metric.ball (0 : E m) R then (gnomonicSupportFn L Q y : EReal) else ⊤) := by
    have heq : (fun y : E m => if y ∈ Metric.ball (0 : E m) R then (w y : EReal) else ⊤) =
        (fun y : E m => if y ∈ Metric.ball (0 : E m) R then
          ((gnomonicSupportFn L Q y + (0 : E m →ₗ[ℝ] ℝ) y + (-‖p‖) : ℝ) : EReal) else ⊤) := by
      funext y; by_cases hy : y ∈ Metric.ball (0 : E m) R
      · simp [hy, w, sub_eq_add_neg]
      · simp [hy]
    rw [heq, TauCeti.mongeAmpereMeasure_ite_add_linearMap]
  have hw_conv : ConvexOn ℝ (Metric.ball (0 : E m) R) w := by
    refine ⟨convex_ball 0 R, fun x _ y _ a b ha hb hab => ?_⟩
    have h1 := (convexOn_gnomonicSupportFn L Q).2 (mem_univ x) (mem_univ y) ha hb hab
    simp only [w, smul_eq_mul] at h1 ⊢
    have : ‖p‖ = a * ‖p‖ + b * ‖p‖ := by rw [← add_mul, hab, one_mul]
    linarith
  have hw_cont : ContinuousOn w (closure (Metric.ball (0 : E m) R)) :=
    ((continuous_gnomonicSupportFn L Q).sub continuous_const).continuousOn
  have hy_eq : y₁ = y₂ :=
    subsingleton_zeroSet_of_mongeAmpereMeasure_bounds isOpen_ball isBounded_ball (convex_ball 0 R)
      hw_conv hw_cont (fun y _ => hw_nn y) hw_fr hlam hLam
      (hMA_w.symm ▸ hlo) (hMA_w.symm ▸ hhi) ⟨hy₁B, hwy₁⟩ ⟨hy₂B, hwy₂⟩
  apply Subtype.ext
  rw [← hy₁_eq, ← hy₂_eq, hy_eq]

/-! ### Part B: Unique supporting point (`L` has no flat spots, `u_{L, Q}` is `C¹`) -/

/-- Projection of `interior L` onto `E m` is open, and every point in `interior (π '' L)` lifts
to a point in `interior L` when `0 ∈ interior L`. -/
private lemma exists_mem_interior_of_mem_interior_proj {m : ℕ}
    {L : ConvexBody (E (m + 1))} (hL : HasOriginInInterior L)
    {x' : E m} (hx' : x' ∈ interior (gnomonicProj m '' (L : Set (E (m + 1))))) :
    ∃ t : ℝ, gnomonicEmbed m x' + t • northPoleVec m ∈ interior (L : Set (E (m + 1))) := by
  obtain ⟨ε₀, hε₀_pos, hε₀_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hL)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx')
  set δ : ℝ := r / (2 * (‖x'‖ + 1))
  have hδ_pos : 0 < δ := by positivity
  have hmem_ball : (1 + δ) • x' ∈ Metric.ball x' r := by
    rw [mem_ball, dist_eq_norm, show (1 + δ) • x' - x' = δ • x' by module, norm_smul,
      Real.norm_of_nonneg hδ_pos.le]
    have h1 : δ * ‖x'‖ < δ * (‖x'‖ + 1) := mul_lt_mul_of_pos_left (by linarith) hδ_pos
    have h2 : δ * (‖x'‖ + 1) = r / 2 := by dsimp only [δ]; field_simp [(by positivity : (0 : ℝ) < ‖x'‖ + 1).ne']
    linarith
  obtain ⟨z, hzL, hz_proj⟩ := hr_sub hmem_ball
  set α : ℝ := (1 + δ)⁻¹
  have hα_pos : 0 < α := inv_pos.mpr (by linarith)
  have hα_lt1 : α < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  set w : E (m + 1) := α • z
  have hw_proj : gnomonicProj m w = x' := by
    dsimp only [w]; rw [map_smul, hz_proj, smul_smul, inv_mul_cancel₀ (by linarith : (1 + δ) ≠ 0), one_smul]
  have hw_decomp : w = gnomonicEmbed m x' + w (Fin.last m) • northPoleVec m := by
    ext i; refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · have hj : x' j = w j.castSucc := by rw [← hw_proj]; rfl
      simp [hj]
  refine ⟨w (Fin.last m), ?_⟩
  rw [← hw_decomp, mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  refine ⟨(1 - α) * ε₀, by nlinarith, fun q hq => ?_⟩
  have h1α : 0 < 1 - α := by linarith
  set v : E (m + 1) := (1 - α)⁻¹ • (q - w)
  have hv_ball : v ∈ Metric.ball (0 : E (m + 1)) ε₀ := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h1α.le)]
    rw [mem_ball, dist_eq_norm] at hq
    rw [inv_mul_lt_iff₀ h1α]; linarith
  have hq_eq : q = α • z + (1 - α) • v := by
    dsimp only [v, w]
    rw [smul_smul, mul_inv_cancel₀ h1α.ne', one_smul]; abel
  rw [hq_eq]
  exact L.convex hzL (hε₀_sub hv_ball) hα_pos.le h1α.le (by ring)

/-- Exact evaluation of the Fenchel conjugate `u^*` of `u(y) = h_L(y, 1)` on `interior (π(L))`:
for every `x' ∈ interior (π(L))`, `u^*(x') = -t_max(x')`, where `t_max(x') = sup {t | (x', t) ∈ L}`. -/
private lemma fenchelConjugate_gnomonicSupportFn_eq {m : ℕ}
    {L : ConvexBody (E (m + 1))} (hL : HasOriginInInterior L)
    {x' : E m} (hx' : x' ∈ interior (gnomonicProj m '' (L : Set (E (m + 1))))) :
    ∃ t_max : ℝ,
      gnomonicEmbed m x' + t_max • northPoleVec m ∈ L ∧
      (∀ t : ℝ, gnomonicEmbed m x' + t • northPoleVec m ∈ L → t ≤ t_max) ∧
      TauCeti.fenchelConjugate (innerₗ (E m))
        (fun y : E m => (gnomonicSupportFn L (LinearIsometryEquiv.refl ℝ (E (m + 1))) y : EReal)) x' =
        ((-t_max : ℝ) : EReal) := by
  let S : Set ℝ := {t : ℝ | gnomonicEmbed m x' + t • northPoleVec m ∈ L}
  obtain ⟨t_int, ht_int⟩ := exists_mem_interior_of_mem_interior_proj hL hx'
  have hS_ne : S.Nonempty := ⟨t_int, interior_subset (s := (L : Set (E (m + 1)))) ht_int⟩
  obtain ⟨B, _, hB⟩ := L.isBounded.exists_pos_norm_le
  have hS_bdd : BddAbove S := ⟨B, fun t ht => by
    have hnorm := hB _ ht
    have hcoord : |t| ≤ ‖gnomonicEmbed m x' + t • northPoleVec m‖ := by
      have h1 := PiLp.norm_apply_le (gnomonicEmbed m x' + t • northPoleVec m) (Fin.last m)
      simpa using h1
    exact (le_abs_self t).trans (hcoord.trans hnorm)⟩
  set t_max : ℝ := sSup S
  have hS_closed : IsClosed S :=
    L.isClosed.preimage (continuous_const.add (continuous_id.smul continuous_const))
  have ht_max_mem : gnomonicEmbed m x' + t_max • northPoleVec m ∈ L :=
    hS_closed.csSup_mem hS_ne hS_bdd
  have ht_le : ∀ t : ℝ, gnomonicEmbed m x' + t • northPoleVec m ∈ L → t ≤ t_max :=
    fun t ht => le_csSup hS_bdd ht
  -- `t_int < t_max` since `(x', t_int) ∈ interior L`.
  have ht_int_lt : t_int < t_max := by
    obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp ht_int)
    have hmem : gnomonicEmbed m x' + (t_int + ρ / 2) • northPoleVec m ∈ L := by
      apply hρ_sub
      rw [mem_ball, dist_eq_norm]
      have hdiff : (gnomonicEmbed m x' + (t_int + ρ / 2) • northPoleVec m) -
          (gnomonicEmbed m x' + t_int • northPoleVec m) = (ρ / 2) • northPoleVec m := by
        rw [add_sub_add_left_eq_sub, ← sub_smul]; simp
      rw [hdiff, norm_smul, norm_northPoleVec, mul_one, Real.norm_of_nonneg (half_pos hρ_pos).le]
      linarith
    linarith [ht_le (t_int + ρ / 2) hmem]
  set x_top : E (m + 1) := gnomonicEmbed m x' + t_max • northPoleVec m
  have hx_top_not_int : x_top ∉ interior (L : Set (E (m + 1))) := by
    intro hint
    obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
    have hmem : gnomonicEmbed m x' + (t_max + ρ / 2) • northPoleVec m ∈ L := by
      apply hρ_sub
      rw [mem_ball, dist_eq_norm]
      have hdiff : (gnomonicEmbed m x' + (t_max + ρ / 2) • northPoleVec m) - x_top =
          (ρ / 2) • northPoleVec m := by
        dsimp only [x_top]; rw [add_sub_add_left_eq_sub, ← sub_smul]; simp
      rw [hdiff, norm_smul, norm_northPoleVec, mul_one, Real.norm_of_nonneg (half_pos hρ_pos).le]
      linarith
    linarith [ht_le (t_max + ρ / 2) hmem]
  -- Separate `x_top` from open convex `interior L` via Hahn–Banach.
  obtain ⟨ℓ, hℓ_lt⟩ := geometric_hahn_banach_open_point L.convex.interior isOpen_interior hx_top_not_int
  set ξ : E (m + 1) := (InnerProductSpace.toDual ℝ (E (m + 1))).symm ℓ
  have hξ_apply : ∀ z : E (m + 1), ⟪z, ξ⟫ = ℓ z := fun z => by
    rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
  -- Every `z ∈ L` satisfies `⟪z, ξ⟫ ≤ ⟪x_top, ξ⟫` (by approaching `z` from `0 ∈ interior L`).
  have hξ_le : ∀ z ∈ L, ⟪z, ξ⟫ ≤ ⟪x_top, ξ⟫ := fun z hz => by
    rw [hξ_apply, hξ_apply]
    exact apply_le_of_lt_on_interior L.convex hL hℓ_lt hz
  -- Crucially, `ξ (Fin.last m) > 0` because `⟪(x', t_int), ξ⟫ < ⟪(x', t_max), ξ⟫`!
  have hξ_last_pos : 0 < ξ (Fin.last m) := by
    have hlt : ⟪gnomonicEmbed m x' + t_int • northPoleVec m, ξ⟫ < ⟪x_top, ξ⟫ := by
      rw [hξ_apply, hξ_apply]; exact hℓ_lt _ ht_int
    have hdiff : ⟪x_top, ξ⟫ - ⟪gnomonicEmbed m x' + t_int • northPoleVec m, ξ⟫ =
        (t_max - t_int) * ξ (Fin.last m) := by
      rw [← inner_sub_left]
      have hsub : x_top - (gnomonicEmbed m x' + t_int • northPoleVec m) =
          (t_max - t_int) • northPoleVec m := by
        dsimp only [x_top]; rw [add_sub_add_left_eq_sub, ← sub_smul]
      rw [hsub, real_inner_smul_left, PiLp.inner_apply, Fin.sum_univ_castSucc]
      simp
    have hprod : 0 < (t_max - t_int) * ξ (Fin.last m) := by linarith
    exact pos_of_mul_pos_right hprod (by linarith)
  -- Let `y₀ = (ξ_{m+1})⁻¹ • gnomonicProj m ξ`, so `gnomonicLift y₀ = (ξ_{m+1})⁻¹ • ξ`.
  set y₀ : E m := (ξ (Fin.last m))⁻¹ • gnomonicProj m ξ
  have hlift_y₀ : gnomonicLift y₀ = (ξ (Fin.last m))⁻¹ • ξ := by
    ext i; refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [PiLp.smul_apply, inv_mul_cancel₀ hξ_last_pos.ne']
    · simp [y₀, gnomonicProj, Fin.init, PiLp.smul_apply]
  have hu_y₀ : gnomonicSupportFn L (LinearIsometryEquiv.refl ℝ (E (m + 1))) y₀ = ⟪x', y₀⟫ + t_max := by
    have h1 : gnomonicSupportFn L (LinearIsometryEquiv.refl ℝ (E (m + 1))) y₀ =
        ⟪x_top, gnomonicLift y₀⟫ := by
      apply le_antisymm
      · rw [gnomonicSupportFn, LinearIsometryEquiv.coe_refl, id_eq]
        obtain ⟨p, hp, hpeq⟩ := exists_mem_supportFn_eq L (gnomonicLift y₀)
        rw [← hpeq, hlift_y₀, real_inner_smul_right, real_inner_smul_right]
        exact mul_le_mul_of_nonneg_left (hξ_le p hp) (inv_nonneg.mpr hξ_last_pos.le)
      · exact inner_le_supportFn ht_max_mem (gnomonicLift y₀)
    rw [h1]
    dsimp only [x_top, gnomonicLift]
    rw [inner_add_left, inner_add_right, inner_add_right, (gnomonicEmbed m).inner_map_map,
      inner_gnomonicEmbed_northPoleVec, real_inner_smul_left,
      real_inner_comm (gnomonicEmbed m y₀) (northPoleVec m),
      inner_gnomonicEmbed_northPoleVec, real_inner_smul_left, real_inner_self_eq_norm_sq,
      norm_northPoleVec]
    ring
  refine ⟨t_max, ht_max_mem, ht_le, le_antisymm ?_ ?_⟩
  · -- `u^*(x') ≤ -t_max`: for every `y`, `⟪x', y⟫ - u(y) ≤ -t_max`.
    refine TauCeti.fenchelConjugate_le (innerₗ (E m)) fun y => ?_
    have h1 : ⟪x_top, gnomonicLift y⟫ ≤ gnomonicSupportFn L (LinearIsometryEquiv.refl ℝ (E (m + 1))) y :=
      inner_le_supportFn ht_max_mem (gnomonicLift y)
    have h2 : ⟪x_top, gnomonicLift y⟫ = ⟪x', y⟫ + t_max := by
      dsimp only [x_top, gnomonicLift]
      rw [inner_add_left, inner_add_right, inner_add_right, (gnomonicEmbed m).inner_map_map,
        inner_gnomonicEmbed_northPoleVec, real_inner_smul_left,
        real_inner_comm (gnomonicEmbed m y) (northPoleVec m),
        inner_gnomonicEmbed_northPoleVec, real_inner_smul_left, real_inner_self_eq_norm_sq,
        norm_northPoleVec]
      ring
    simp only [innerₗ_apply_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    linarith [real_inner_comm x' y]
  · -- `-t_max ≤ u^*(x')`: attained at `y₀`.
    have h1 := TauCeti.sub_le_fenchelConjugate (innerₗ (E m))
      (fun y : E m => (gnomonicSupportFn L (LinearIsometryEquiv.refl ℝ (E (m + 1))) y : EReal)) y₀ x'
    simp only [innerₗ_apply_apply, ← EReal.coe_sub] at h1
    refine le_trans ?_ h1
    rw [EReal.coe_le_coe_iff, hu_y₀]
    linarith [real_inner_comm x' y₀]

/-- **Fenchel-dual Monge–Ampère bounds**: if `u : E m → ℝ` is continuous and convex with
`MA_u = w · volume` (`w > 0` continuous), then on any bounded open convex set `Ω` with
`closure Ω ⊆ interior (dom u^*)`, the conjugate `u^*` satisfies two-sided Monge–Ampère bounds. -/
private lemma mongeAmpereMeasure_fenchelConjugate_bounds {m : ℕ}
    {u w : E m → ℝ} (hu_conv : ConvexOn ℝ Set.univ u) (hu_cont : Continuous u)
    (hw_cont : Continuous w) (hw_pos : ∀ y : E m, 0 < w y)
    (hMA : TauCeti.mongeAmpereMeasure (volume : Measure (E m)) (fun y => (u y : EReal)) =
      (volume : Measure (E m)).withDensity (fun y => ENNReal.ofReal (w y)))
    {Ω : Set (E m)}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_conv : Convex ℝ Ω)
    (hΩ_dom : closure Ω ⊆ interior {x | TauCeti.fenchelConjugate (innerₗ (E m)) (fun y => (u y : EReal)) x ≠ ⊤}) :
    ∃ lam' Lam' : ℝ≥0, 0 < lam' ∧ 0 < Lam' ∧
      (lam' : ℝ≥0∞) • (volume : Measure (E m)).restrict Ω ≤
        TauCeti.mongeAmpereMeasure volume
          (fun x => if x ∈ Ω then ((TauCeti.fenchelConjugate (innerₗ (E m)) (fun y => (u y : EReal)) x).toReal : EReal) else ⊤) ∧
      TauCeti.mongeAmpereMeasure volume
          (fun x => if x ∈ Ω then ((TauCeti.fenchelConjugate (innerₗ (E m)) (fun y => (u y : EReal)) x).toReal : EReal) else ⊤) ≤
        (Lam' : ℝ≥0∞) • (volume : Measure (E m)).restrict Ω := by
  let f : E m → EReal := fun y => (u y : EReal)
  let fstar : E m → EReal := TauCeti.fenchelConjugate (innerₗ (E m)) f
  have hf_conv : Convex ℝ {p : E m × ℝ | f p.1 ≤ p.2} := by
    have := TauCeti.convexOn_iff_convex_epigraph_ite.1 hu_conv
    simpa [f] using this
  have hf_bot : ∀ y, f y ≠ ⊥ := fun _ => EReal.coe_ne_bot _
  have hf_lsc : LowerSemicontinuous f :=
    continuous_coe_real_ereal.comp_lowerSemicontinuous hu_cont.lowerSemicontinuous
      fun _ _ hab => EReal.coe_le_coe_iff.2 hab
  have hf_biconj : TauCeti.fenchelConjugate (innerₗ (E m)) fstar = f :=
    TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ hf_conv hf_lsc hf_bot
  have hfstar_conv : Convex ℝ {p : E m × ℝ | fstar p.1 ≤ p.2} :=
    TauCeti.convex_epigraph_fenchelConjugate (innerₗ (E m)) f
  have hfstar_bot : ∀ x, fstar x ≠ ⊥ :=
    TauCeti.fenchelConjugate_ne_bot (innerₗ (E m)) (EReal.coe_ne_top (u 0))
  -- Reciprocity: `y ∈ ∂fstar(x) ↔ x ∈ ∂f(y)`!
  have hrecip : ∀ x y : E m, y ∈ TauCeti.subdifferential (innerₗ (E m)) fstar x ↔
      x ∈ TauCeti.subdifferential (innerₗ (E m)) f y := fun x y => by
    have h1 := TauCeti.mem_subdifferential_fenchelConjugate_iff (innerₗ (E m)) (f := f) (x := y) (y := x)
      (by simpa only [flip_innerₗ] using congrFun hf_biconj y)
    simpa only [flip_innerₗ] using h1
  -- Subgradients of `fstar` over `closure Ω` lie in some closed ball `closedBall 0 R₀`.
  obtain ⟨R₀, hR₀⟩ := TauCeti.exists_norm_le_of_mem_subdifferential hfstar_conv hfstar_bot
    hΩ_bdd.isCompact_closure hΩ_dom
  set R : ℝ := max 1 R₀
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left 1 R₀)
  -- `w` has positive min `l₀` and max `L₀` on `closedBall 0 R`.
  obtain ⟨y_min, _, hmin⟩ := (isCompact_closedBall (0 : E m) R).exists_isMinOn
    ⟨0, mem_closedBall_self hR_pos.le⟩ hw_cont.continuousOn
  obtain ⟨y_max, _, hmax⟩ := (isCompact_closedBall (0 : E m) R).exists_isMaxOn
    ⟨0, mem_closedBall_self hR_pos.le⟩ hw_cont.continuousOn
  set l₀ : ℝ := w y_min
  set L₀ : ℝ := w y_max
  have hl₀_pos : 0 < l₀ := hw_pos y_min
  have hL₀_pos : 0 < L₀ := hw_pos y_max
  let lam' : ℝ≥0 := ⟨L₀⁻¹, inv_nonneg.mpr hL₀_pos.le⟩
  let Lam' : ℝ≥0 := ⟨l₀⁻¹, inv_nonneg.mpr hl₀_pos.le⟩
  have hlam'_pos : 0 < lam' := NNReal.coe_pos.mp (inv_pos.mpr hL₀_pos)
  have hLam'_pos : 0 < Lam' := NNReal.coe_pos.mp (inv_pos.mpr hl₀_pos)
  -- `MA_{fstar|_Ω} = (MA_{fstar}).restrict Ω`.
  have hMA_res : TauCeti.mongeAmpereMeasure (volume : Measure (E m))
      (fun x => if x ∈ Ω then ((fstar x).toReal : EReal) else ⊤) =
      (TauCeti.mongeAmpereMeasure (volume : Measure (E m)) fstar).restrict Ω :=
    TauCeti.mongeAmpereMeasure_ite_toReal_eq_restrict (μ := (volume : Measure (E m)))
      hfstar_conv hfstar_bot hΩ_open hΩ_conv (subset_closure.trans (hΩ_dom.trans interior_subset))
  -- Key estimate: for any measurable `s ⊆ Ω`, `l₀ * MA_{fstar}(s) ≤ volume s ≤ L₀ * MA_{fstar}(s)`.
  have hkey : ∀ {s : Set (E m)}, MeasurableSet s → s ⊆ Ω →
      ENNReal.ofReal l₀ * TauCeti.mongeAmpereMeasure volume fstar s ≤ volume s ∧
      volume s ≤ ENNReal.ofReal L₀ * TauCeti.mongeAmpereMeasure volume fstar s := by
    intro s hs hsΩ
    have hsD : s ∩ interior {x | fstar x ≠ ⊤} = s :=
      Set.inter_eq_left.mpr (hsΩ.trans (subset_closure.trans hΩ_dom))
    rw [TauCeti.mongeAmpereMeasure_apply volume hfstar_conv hfstar_bot Measure.AbsolutelyContinuous.rfl hs,
      hsD]
    set B : Set (E m) := TauCeti.subgradientImage (innerₗ (E m)) fstar s
    have hB_sub : B ⊆ Metric.closedBall (0 : E m) R := by
      rintro y hy
      obtain ⟨x, hxs, hyx⟩ := (TauCeti.mem_subgradientImage_iff _).1 hy
      rw [mem_closedBall_zero_iff]
      exact (hR₀ x (subset_closure (hsΩ hxs)) y hyx).trans (le_max_right 1 R₀)
    have hB_null : NullMeasurableSet B volume := by
      have := TauCeti.nullMeasurableSet_subgradientImage hfstar_conv (volume : Measure (E m)) hs
      rwa [hsD] at this
    obtain ⟨tB, htB_meas, htB_ae⟩ := hB_null
    have htB_diff : volume (tB \ B) = 0 := (ae_eq_set.1 htB_ae).2
    have hBt_diff : volume (B \ tB) = 0 := (ae_eq_set.1 htB_ae).1
    set B₁ : Set (E m) := (tB ∪ toMeasurable volume (B \ tB)) ∩ Metric.closedBall (0 : E m) R
    have hB₁_meas : MeasurableSet B₁ :=
      (htB_meas.union (measurableSet_toMeasurable volume _)).inter measurableSet_closedBall
    have hB_sub_B₁ : B ⊆ B₁ := fun y hy =>
      ⟨by by_cases hyt : y ∈ tB; exact Or.inl hyt; exact Or.inr (subset_toMeasurable volume _ ⟨hy, hyt⟩),
        hB_sub hy⟩
    have hB₁_diff_zero : volume (B₁ \ B) = 0 := by
      have h1 : B₁ \ B ⊆ (tB \ B) ∪ toMeasurable volume (B \ tB) := fun y hy => by
        rcases hy.1.1 with hyt | hym
        · exact Or.inl ⟨hyt, hy.2⟩
        · exact Or.inr hym
      have hm0 : volume (toMeasurable volume (B \ tB)) = 0 := by rw [measure_toMeasurable, hBt_diff]
      exact measure_mono_null h1 (measure_union_null htB_diff hm0)
    have hB₁_vol : volume B₁ = volume B := by
      refine le_antisymm ?_ (measure_mono hB_sub_B₁)
      calc volume B₁ ≤ volume (B ∪ (B₁ \ B)) := measure_mono (fun y hy => by
              by_cases hyB : y ∈ B; exact Or.inl hyB; exact Or.inr ⟨hy, hyB⟩)
        _ ≤ volume B + volume (B₁ \ B) := measure_union_le _ _
        _ = volume B := by rw [hB₁_diff_zero, add_zero]
    -- Compute `MA_f B₁ = volume (∂f(B₁))` and compare with `l₀ * volume B₁` and `L₀ * volume B₁`.
    have hf_dom : interior {y | f y ≠ ⊤} = Set.univ := by
      have : {y | f y ≠ ⊤} = Set.univ := by ext y; simp [f]
      rw [this, interior_univ]
    have hMA_B₁ : volume (TauCeti.subgradientImage (innerₗ (E m)) f B₁) =
        ∫⁻ y in B₁, ENNReal.ofReal (w y) ∂volume := by
      have h1 := TauCeti.mongeAmpereMeasure_apply (volume : Measure (E m)) hf_conv hf_bot
        Measure.AbsolutelyContinuous.rfl hB₁_meas
      rw [hf_dom, inter_univ] at h1
      rw [← h1, hMA, withDensity_apply _ hB₁_meas]
    have hMA_B₁_lo : ENNReal.ofReal l₀ * volume B ≤
        volume (TauCeti.subgradientImage (innerₗ (E m)) f B₁) := by
      rw [hMA_B₁, ← hB₁_vol]
      calc ENNReal.ofReal l₀ * volume B₁ = ∫⁻ _ in B₁, ENNReal.ofReal l₀ ∂volume :=
            (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ y in B₁, ENNReal.ofReal (w y) ∂volume :=
            setLIntegral_mono' hB₁_meas fun y hy => ENNReal.ofReal_le_ofReal (hmin hy.2)
    have hMA_B₁_hi : volume (TauCeti.subgradientImage (innerₗ (E m)) f B₁) ≤
        ENNReal.ofReal L₀ * volume B := by
      rw [hMA_B₁, ← hB₁_vol]
      calc ∫⁻ y in B₁, ENNReal.ofReal (w y) ∂volume
          ≤ ∫⁻ _ in B₁, ENNReal.ofReal L₀ ∂volume :=
            setLIntegral_mono' hB₁_meas fun y hy => ENNReal.ofReal_le_ofReal (hmax hy.2)
        _ = ENNReal.ofReal L₀ * volume B₁ := setLIntegral_const _ _
    -- Compare `s` and `∂f(B₁)`: `s ⊆ ∂f(B₁)` and `volume (∂f(B₁) \ s) = 0`!
    have hs_sub : s ⊆ TauCeti.subgradientImage (innerₗ (E m)) f B₁ := by
      intro x hxs
      have hxD : x ∈ interior {z | fstar z ≠ ⊤} := hΩ_dom (subset_closure (hsΩ hxs))
      have hne_sub : (TauCeti.subdifferential (innerₗ (E m)) fstar x).Nonempty :=
        (TauCeti.eventually_nonempty_subdifferential hfstar_conv hfstar_bot
          (mem_interior_iff_mem_nhds.1 hxD)).self_of_nhds
      obtain ⟨y, hyx⟩ := hne_sub
      refine (TauCeti.mem_subgradientImage_iff _).2 ⟨y, hB_sub_B₁ ((TauCeti.mem_subgradientImage_iff _).2
        ⟨x, hxs, hyx⟩), (hrecip x y).1 hyx⟩
    have hdiff_zero : volume (TauCeti.subgradientImage (innerₗ (E m)) f B₁ \ s) = 0 := by
      let N : Set (E m) := {y | ¬ DifferentiableAt ℝ u y}
      have hN_meas : MeasurableSet N := (measurableSet_of_differentiableAt ℝ u).compl
      have hN_zero : volume N = 0 := by
        have hae := TauCeti.ae_eventually_ne_top_and_differentiableAt_toReal (μ := (volume : Measure (E m)))
          hf_conv hf_bot
        refine measure_mono_null (fun y hy => ?_) (ae_iff.1 hae)
        intro h; exact hy (h (EReal.coe_ne_top (u y))).2
      have hMA_N : volume (TauCeti.subgradientImage (innerₗ (E m)) f N) = 0 := by
        have h1 := TauCeti.mongeAmpereMeasure_apply (volume : Measure (E m)) hf_conv hf_bot
          Measure.AbsolutelyContinuous.rfl hN_meas
        rw [hf_dom, inter_univ] at h1
        rw [← h1, hMA, withDensity_apply _ hN_meas, setLIntegral_measure_zero N _ hN_zero]
      let E₀ : Set (E m) := toMeasurable volume (B₁ \ B)
      have hE₀_meas : MeasurableSet E₀ := measurableSet_toMeasurable volume (B₁ \ B)
      have hE₀_zero : volume E₀ = 0 := by rw [measure_toMeasurable, hB₁_diff_zero]
      have hMA_E₀ : volume (TauCeti.subgradientImage (innerₗ (E m)) f E₀) = 0 := by
        have h1 := TauCeti.mongeAmpereMeasure_apply (volume : Measure (E m)) hf_conv hf_bot
          Measure.AbsolutelyContinuous.rfl hE₀_meas
        rw [hf_dom, inter_univ] at h1
        rw [← h1, hMA, withDensity_apply _ hE₀_meas,
          setLIntegral_measure_zero E₀ _ hE₀_zero]
      refine measure_mono_null (fun x hx => ?_) (measure_union_null hMA_E₀ hMA_N)
      obtain ⟨hx_img, hx_nots⟩ := hx
      obtain ⟨y, hyB₁, hxy⟩ := (TauCeti.mem_subgradientImage_iff _).1 hx_img
      by_cases hyB : y ∈ B
      · right
        obtain ⟨x', hx's, hyx'⟩ := (TauCeti.mem_subgradientImage_iff _).1 hyB
        have hx'y : x' ∈ TauCeti.subdifferential (innerₗ (E m)) f y := (hrecip x' y).1 hyx'
        have hne : x ≠ x' := fun h => hx_nots (h ▸ hx's)
        refine (TauCeti.mem_subgradientImage_iff _).2 ⟨y, ?_, hxy⟩
        intro hdiff
        have h1 := TauCeti.hasGradientAt_toReal_of_mem_subdifferential hxy
          (Eventually.of_forall fun _ => EReal.coe_ne_top _) hdiff
        have h2 := TauCeti.hasGradientAt_toReal_of_mem_subdifferential hx'y
          (Eventually.of_forall fun _ => EReal.coe_ne_top _) hdiff
        exact hne (h1.unique h2)
      · left
        exact (TauCeti.mem_subgradientImage_iff _).2 ⟨y, subset_toMeasurable volume (B₁ \ B) ⟨hyB₁, hyB⟩, hxy⟩
    have hvol_eq : volume (TauCeti.subgradientImage (innerₗ (E m)) f B₁) = volume s := by
      refine le_antisymm ?_ (measure_mono hs_sub)
      calc volume (TauCeti.subgradientImage (innerₗ (E m)) f B₁)
          ≤ volume (s ∪ (TauCeti.subgradientImage (innerₗ (E m)) f B₁ \ s)) :=
            measure_mono (fun x hx => by by_cases hxs : x ∈ s; exact Or.inl hxs; exact Or.inr ⟨hx, hxs⟩)
        _ ≤ volume s + volume (TauCeti.subgradientImage (innerₗ (E m)) f B₁ \ s) := measure_union_le _ _
        _ = volume s := by rw [hdiff_zero, add_zero]
    rw [hvol_eq] at hMA_B₁_lo hMA_B₁_hi
    exact ⟨hMA_B₁_lo, hMA_B₁_hi⟩
  refine ⟨lam', Lam', hlam'_pos, hLam'_pos, ?_, ?_⟩
  · rw [hMA_res]
    refine Measure.le_iff.2 fun t ht => ?_
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply ht, Measure.restrict_apply ht]
    have h2 := (hkey (ht.inter hΩ_open.measurableSet) inter_subset_right).2
    have hcancel : ENNReal.ofReal L₀⁻¹ * ENNReal.ofReal L₀ = 1 := by
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hL₀_pos.le), inv_mul_cancel₀ hL₀_pos.ne', ENNReal.ofReal_one]
    calc (lam' : ℝ≥0∞) * volume (t ∩ Ω)
        = ENNReal.ofReal L₀⁻¹ * volume (t ∩ Ω) := by
          rw [ENNReal.ofReal_eq_coe_nnreal (inv_nonneg.mpr hL₀_pos.le)]; rfl
      _ ≤ ENNReal.ofReal L₀⁻¹ * (ENNReal.ofReal L₀ * TauCeti.mongeAmpereMeasure volume fstar (t ∩ Ω)) := by
          gcongr
      _ = TauCeti.mongeAmpereMeasure volume fstar (t ∩ Ω) := by
          rw [← mul_assoc, hcancel, one_mul]
  · rw [hMA_res]
    refine Measure.le_iff.2 fun t ht => ?_
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply ht, Measure.restrict_apply ht]
    have h1 := (hkey (ht.inter hΩ_open.measurableSet) inter_subset_right).1
    have hcancel : ENNReal.ofReal l₀⁻¹ * ENNReal.ofReal l₀ = 1 := by
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hl₀_pos.le), inv_mul_cancel₀ hl₀_pos.ne', ENNReal.ofReal_one]
    calc TauCeti.mongeAmpereMeasure volume fstar (t ∩ Ω)
        = ENNReal.ofReal l₀⁻¹ * (ENNReal.ofReal l₀ * TauCeti.mongeAmpereMeasure volume fstar (t ∩ Ω)) := by
          rw [← mul_assoc, hcancel, one_mul]
      _ ≤ ENNReal.ofReal l₀⁻¹ * volume (t ∩ Ω) := by gcongr
      _ = (Lam' : ℝ≥0∞) * volume (t ∩ Ω) := by
          rw [ENNReal.ofReal_eq_coe_nnreal (inv_nonneg.mpr hl₀_pos.le)]; rfl

/-- **Unique supporting point (`L` has no flat spots)**: if `L ∈ 𝒦_o` (`1 ≤ m`) has a positive
continuous curvature function, then every supporting hyperplane touches `L` at a unique point. -/
theorem unique_supportPoint_of_hasCurvatureFn {m : ℕ} (hm : 1 ≤ m)
    {L : ConvexBody (E (m + 1))} (hL : HasOriginInInterior L)
    {f_L : PosContSphere (m + 1)}
    (hfL : (mixedVolumeContext (by omega : 2 ≤ m + 1)).HasCurvatureFn L f_L)
    (v₀ : Sphere (m + 1)) {p₁ p₂ : E (m + 1)}
    (hp₁ : p₁ ∈ L) (hp₂ : p₂ ∈ L)
    (h1 : ⟪p₁, v₀.1⟫ = supportOnSphere L v₀)
    (h2 : ⟪p₂, v₀.1⟫ = supportOnSphere L v₀) :
    p₁ = p₂ := by
  -- Rotate `v₀` to `northPoleVec m`: replace `L` with `L' = Q⁻¹ L`.
  obtain ⟨Q, hQ⟩ := exists_orth_map_northPole (mem_sphere_zero_iff_norm.mp v₀.2)
  let L' : ConvexBody (E (m + 1)) := linearImage (Q.symm : E (m + 1) →ₗ[ℝ] E (m + 1)) L
  let f' : PosContSphere (m + 1) :=
    { toFun := fun u => f_L (sphereHomeomorphOfLinearIsometryEquiv Q u)
      continuous' := f_L.continuous.comp (sphereHomeomorphOfLinearIsometryEquiv Q).continuous
      pos' := fun u => f_L.pos _ }
  have hL'_int : HasOriginInInterior L' := hasOriginInInterior_linearImage hL
  -- Derive `HasCurvatureFn L' f'` from `mongeAmpereMeasure_gnomonicSupportFn_eq`? Even easier: use `L` directly via `gnomonicSupportFn L Q`?
  -- Let's apply our `fenchelConjugate_gnomonicSupportFn_eq` to `L'`, whose gnomonic support function is `gnomonicSupportFn L Q`!
  let u : E m → ℝ := gnomonicSupportFn L' (LinearIsometryEquiv.refl ℝ (E (m + 1)))
  have hu_eq : u = gnomonicSupportFn L Q :=
    funext fun y => (gnomonicSupportFn_eq_linearImage L Q y).symm
  let w : E m → ℝ := fun y => (1 + ‖y‖ ^ 2) ^ (-((m + 2 : ℝ) / 2)) *
    f_L (sphereHomeomorphOfLinearIsometryEquiv Q (gnomonicSphere y))
  have hw_cont : Continuous w :=
    ((continuous_const.add (continuous_norm.pow 2)).rpow_const fun y =>
      Or.inl (by positivity : (0 : ℝ) < 1 + ‖y‖ ^ 2).ne').mul
      (f_L.continuous.comp ((sphereHomeomorphOfLinearIsometryEquiv Q).continuous.comp
        (continuous_gnomonicSphere m)))
  have hw_pos : ∀ y : E m, 0 < w y := fun y =>
    mul_pos (Real.rpow_pos_of_pos (by positivity) _) (f_L.pos _)
  have hMA : TauCeti.mongeAmpereMeasure (volume : Measure (E m)) (fun y => (u y : EReal)) =
      (volume : Measure (E m)).withDensity (fun y => ENNReal.ofReal (w y)) := by
    rw [hu_eq]
    exact mongeAmpereMeasure_gnomonicSupportFn_eq hm hL hfL Q
  -- `q₁ = Q⁻¹ p₁`, `q₂ = Q⁻¹ p₂` lie in the top face `F = {q ∈ L' | q (Fin.last m) = h_top}`.
  set eN : Sphere (m + 1) := ⟨northPoleVec m, mem_sphere_zero_iff_norm.mpr (norm_northPoleVec m)⟩
  set h_top : ℝ := supportOnSphere L' eN
  have h_top_eq : h_top = supportOnSphere L v₀ := by
    rw [show h_top = supportFn L' (northPoleVec m) from rfl,
      show supportOnSphere L v₀ = supportFn L v₀.1 from rfl, ← hQ]
    rw [supportFn, supportFn]; congr 1; ext t
    simp only [Set.mem_image]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, by simpa using (Q.symm.inner_map_map x (Q (northPoleVec m))).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨Q.symm x, ⟨x, hx, rfl⟩, by simpa using Q.symm.inner_map_map x (Q (northPoleVec m))⟩
  set q₁ : E (m + 1) := Q.symm p₁
  set q₂ : E (m + 1) := Q.symm p₂
  have hq₁L : q₁ ∈ L' := ⟨p₁, hp₁, rfl⟩
  have hq₂L : q₂ ∈ L' := ⟨p₂, hp₂, rfl⟩
  have hq_last : ∀ {p : E (m + 1)}, ⟪p, v₀.1⟫ = supportOnSphere L v₀ → (Q.symm p) (Fin.last m) = h_top :=
    fun {p} hp => by
      have hcoord : (Q.symm p) (Fin.last m) = ⟪Q.symm p, northPoleVec m⟫ := by
        rw [PiLp.inner_apply, Fin.sum_univ_castSucc]; simp
      rw [hcoord, ← Q.inner_map_map, Q.apply_symm_apply, hQ, hp, h_top_eq]
  have hq₁_last : q₁ (Fin.last m) = h_top := hq_last h1
  have hq₂_last : q₂ (Fin.last m) = h_top := hq_last h2
  -- Define `U = interior (π '' L')` and the top face `F = {q ∈ L' | q (Fin.last m) = h_top}`.
  let P_set : Set (E m) := gnomonicProj m '' (L' : Set (E (m + 1)))
  let U : Set (E m) := interior P_set
  let F : Set (E (m + 1)) := {q ∈ (L' : Set (E (m + 1))) | q (Fin.last m) = h_top}
  let F' : Set (E m) := gnomonicProj m '' F
  have hP_conv : Convex ℝ P_set := L'.convex.linear_image (gnomonicProj m)
  have hU_open : IsOpen U := isOpen_interior
  have hU_conv : Convex ℝ U := hP_conv.interior
  have hU_ne : U.Nonempty := by
    obtain ⟨ε₀, hε₀_pos, hε₀_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hL'_int)
    refine ⟨0, mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨ε₀, hε₀_pos, fun y hy => ?_⟩)⟩
    refine ⟨gnomonicEmbed m y, hε₀_sub ?_, gnomonicProj_gnomonicEmbed y⟩
    rwa [mem_ball_zero_iff, (gnomonicEmbed m).norm_map, ← mem_ball_zero_iff]
  -- By Part A (`unique_outerNormal_of_hasCurvatureFn`), `F' ⊆ U`!
  have hF'_sub_U : F' ⊆ U := by
    rintro x' ⟨q, ⟨hqL', hq_top⟩, rfl⟩
    by_contra hnotU
    obtain ⟨ℓ, hℓ_lt⟩ := geometric_hahn_banach_open_point hU_conv hU_open hnotU
    set w0 : E m := (InnerProductSpace.toDual ℝ (E m)).symm ℓ
    have hw0_apply : ∀ y : E m, ⟪y, w0⟫ = ℓ y := fun y => by
      rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
    have hw0_ne : w0 ≠ 0 := by
      intro h0
      obtain ⟨y₀, hy₀⟩ := hU_ne
      have hlt := hℓ_lt y₀ hy₀
      rw [← hw0_apply, ← hw0_apply, h0, inner_zero_right, inner_zero_right] at hlt
      exact lt_irrefl _ hlt
    have hw0_le : ∀ y ∈ P_set, ⟪y, w0⟫ ≤ ⟪gnomonicProj m q, w0⟫ := fun y hy => by
      have h0U : (0 : E m) ∈ U := by
        obtain ⟨ε₀, hε₀_pos, hε₀_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hL'_int)
        refine mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨ε₀, hε₀_pos, fun z hz => ?_⟩)
        exact ⟨gnomonicEmbed m z, hε₀_sub (by rwa [mem_ball_zero_iff, (gnomonicEmbed m).norm_map, ← mem_ball_zero_iff]),
          gnomonicProj_gnomonicEmbed z⟩
      rw [hw0_apply, hw0_apply]
      exact apply_le_of_lt_on_interior hP_conv h0U hℓ_lt hy
    -- Lift `w0` to a horizontal unit normal `ξ_sph` of `L` at `Q q ∈ L`, distinct from `v₀`!
    set ξ_dir : E (m + 1) := ‖w0‖⁻¹ • gnomonicEmbed m w0
    have hξ_norm : ‖ξ_dir‖ = 1 := by
      rw [norm_smul, (gnomonicEmbed m).norm_map, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w0)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0_ne)]
    set ξ_sph : Sphere (m + 1) := ⟨Q ξ_dir, by rw [mem_sphere_zero_iff_norm, Q.norm_map, hξ_norm]⟩
    have hQqL : Q q ∈ L := by
      rcases hqL' with ⟨p, hp, rfl⟩
      simpa using hp
    have hsup_v₀ : ⟪Q q, v₀.1⟫ = supportOnSphere L v₀ := by
      rw [← hQ, Q.inner_map_map]
      have hcoord : ⟪q, northPoleVec m⟫ = q (Fin.last m) := by
        rw [PiLp.inner_apply, Fin.sum_univ_castSucc]; simp
      rw [hcoord, hq_top, h_top_eq]
    have hsup_ξ : ⟪Q q, ξ_sph.1⟫ = supportOnSphere L ξ_sph := by
      apply le_antisymm (inner_le_supportFn hQqL _)
      obtain ⟨p, hp, hpeq⟩ := exists_mem_supportFn_eq L ξ_sph.1
      rw [← hpeq]
      change ⟪p, Q ξ_dir⟫ ≤ ⟪Q q, Q ξ_dir⟫
      rw [Q.inner_map_map, ← Q.symm.inner_map_map, Q.symm_apply_apply]
      dsimp only [ξ_dir]
      rw [real_inner_smul_right, real_inner_smul_right, inner_gnomonicEmbed_right, inner_gnomonicEmbed_right]
      exact mul_le_mul_of_nonneg_left (hw0_le _ ⟨Q.symm p, ⟨p, hp, rfl⟩, rfl⟩)
        (inv_nonneg.mpr (norm_nonneg w0))
    have heq_sph : v₀ = ξ_sph :=
      unique_outerNormal_of_hasCurvatureFn hm hL hfL hQqL hsup_v₀ hsup_ξ
    have hcontra : (northPoleVec m) (Fin.last m) = ξ_dir (Fin.last m) := by
      have h1 : Q (northPoleVec m) = Q ξ_dir := by rw [hQ]; exact congrArg Subtype.val heq_sph
      exact congrArg (fun z : E (m + 1) => z (Fin.last m)) (Q.injective h1)
    simp [ξ_dir, PiLp.smul_apply] at hcontra
  -- `F'` is compact and convex inside open convex `U`, so a small open thickening `Ω` has `closure Ω ⊆ U`.
  have hF_closed : IsClosed F :=
    L'.isClosed.inter (isClosed_eq (PiLp.continuous_apply 2 _ (Fin.last m)) continuous_const)
  have hF_comp : IsCompact F := L'.isCompact.of_isClosed_subset hF_closed (fun _ hx => hx.1)
  have hF_conv : Convex ℝ F := by
    intro a ha b hb s t hs ht hst
    refine ⟨L'.convex ha.1 hb.1 hs ht hst, ?_⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ha.2, hb.2]
    rw [← add_mul, hst, one_mul]
  have hF'_comp : IsCompact F' := hF_comp.image (gnomonicProj m).continuous_of_finiteDimensional
  have hF'_conv : Convex ℝ F' := hF_conv.linear_image (gnomonicProj m)
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := hF'_comp.exists_cthickening_subset_open hU_open hF'_sub_U
  let Ω : Set (E m) := Metric.thickening (δ / 2) F'
  have hΩ_open : IsOpen Ω := Metric.isOpen_thickening
  have hΩ_bdd : Bornology.IsBounded Ω := hF'_comp.isBounded.thickening
  have hΩ_conv : Convex ℝ Ω := by
    -- `thickening r F' = F' + ball 0 r`, which is convex!
    have hsum : Ω = F' + Metric.ball (0 : E m) (δ / 2) := by
      ext z; simp only [Ω, Metric.mem_thickening_iff, Set.mem_add, mem_ball_zero_iff]
      constructor
      · rintro ⟨a, ha, hda⟩
        exact ⟨a, ha, z - a, by simpa [dist_eq_norm] using hda, by abel⟩
      · rintro ⟨a, ha, b, hb, rfl⟩
        exact ⟨a, ha, by simpa [dist_eq_norm] using hb⟩
    rw [hsum]
    exact hF'_conv.add (convex_ball (0 : E m) (δ / 2))
  have hclΩ_sub_U : closure Ω ⊆ U := by
    calc closure Ω ⊆ Metric.cthickening (δ / 2) F' :=
          Metric.isClosed_cthickening.closure_subset_iff.mpr (Metric.thickening_subset_cthickening _ _)
      _ ⊆ Metric.cthickening δ F' := Metric.cthickening_mono (half_le_self hδ_pos.le) F'
      _ ⊆ U := hδ_sub
  -- Every `x' ∈ U` lies in `{x | u^*(x) ≠ ⊤}`, so `closure Ω ⊆ interior (dom u^*)`.
  let fstar : E m → EReal := TauCeti.fenchelConjugate (innerₗ (E m)) (fun y => (u y : EReal))
  have hU_sub_dom : U ⊆ {x | fstar x ≠ ⊤} := fun x hx => by
    obtain ⟨t_max, _, _, hval⟩ := fenchelConjugate_gnomonicSupportFn_eq hL'_int hx
    change fstar x ≠ ⊤
    dsimp only [fstar, u]
    rw [hval]; exact EReal.coe_ne_top _
  have hclΩ_sub_int : closure Ω ⊆ interior {x | fstar x ≠ ⊤} :=
    hclΩ_sub_U.trans (interior_maximal hU_sub_dom hU_open)
  -- Define `ψ(x') = (fstar x').toReal + h_top` on `closure Ω`.
  let ψ : E m → ℝ := fun x => (fstar x).toReal + h_top
  have hfstar_conv : Convex ℝ {p : E m × ℝ | fstar p.1 ≤ p.2} :=
    TauCeti.convex_epigraph_fenchelConjugate (innerₗ (E m)) _
  have hfstar_bot : ∀ x, fstar x ≠ ⊥ :=
    TauCeti.fenchelConjugate_ne_bot (innerₗ (E m)) (EReal.coe_ne_top (u 0))
  have htoReal_conv : ConvexOn ℝ {x | fstar x ≠ ⊤} (fun x => (fstar x).toReal) :=
    TauCeti.convexOn_toReal hfstar_conv hfstar_bot
  have hψ_conv : ConvexOn ℝ Ω ψ := by
    refine ⟨hΩ_conv, fun x hx y hy a b ha hb hab => ?_⟩
    have h1 := htoReal_conv.2 (hU_sub_dom (hclΩ_sub_U (subset_closure hx)))
      (hU_sub_dom (hclΩ_sub_U (subset_closure hy))) ha hb hab
    simp only [ψ, smul_eq_mul] at h1 ⊢
    have : h_top = a * h_top + b * h_top := by rw [← add_mul, hab, one_mul]
    linarith
  have hψ_cont : ContinuousOn ψ (closure Ω) :=
    (htoReal_conv.continuousOn_interior.mono hclΩ_sub_int).add continuousOn_const
  have hψ_nn : ∀ x ∈ closure Ω, 0 ≤ ψ x := fun x hx => by
    obtain ⟨t_max, ht_mem, _, hval⟩ := fenchelConjugate_gnomonicSupportFn_eq hL'_int (hclΩ_sub_U hx)
    have hle : t_max ≤ h_top := by
      have h1 := inner_le_supportFn ht_mem (northPoleVec m)
      have h2 : ⟪gnomonicEmbed m x + t_max • northPoleVec m, northPoleVec m⟫ = t_max := by
        rw [inner_add_left, inner_gnomonicEmbed_northPoleVec, zero_add, real_inner_smul_left,
          real_inner_self_eq_norm_sq, norm_northPoleVec]; ring
      rw [h2] at h1; exact h1
    dsimp only [ψ]; rw [show fstar x = ((-t_max : ℝ) : EReal) from hval, EReal.toReal_coe]; linarith
  have hψ_zero_iff : ∀ x ∈ closure Ω, ψ x = 0 ↔ x ∈ F' := fun x hx => by
    obtain ⟨t_max, ht_mem, ht_le, hval⟩ := fenchelConjugate_gnomonicSupportFn_eq hL'_int (hclΩ_sub_U hx)
    have hψ_eq : ψ x = h_top - t_max := by
      dsimp only [ψ]; rw [show fstar x = ((-t_max : ℝ) : EReal) from hval, EReal.toReal_coe]; ring
    rw [hψ_eq, sub_eq_zero]
    constructor
    · intro heq
      refine ⟨gnomonicEmbed m x + t_max • northPoleVec m, ⟨ht_mem, ?_⟩, ?_⟩
      · simp [heq]
      · ext j; simp [gnomonicProj, Fin.init]
    · rintro ⟨q, ⟨hqL', hq_top⟩, rfl⟩
      have hq_eq : q = gnomonicEmbed m (gnomonicProj m q) + h_top • northPoleVec m := by
        ext i; refine Fin.lastCases ?_ (fun j => ?_) i
        · simp [hq_top]
        · simp [gnomonicProj, Fin.init]
      have hge : h_top ≤ t_max := ht_le h_top (hq_eq ▸ hqL')
      have hle : t_max ≤ h_top := by
        have h1 := inner_le_supportFn ht_mem (northPoleVec m)
        have h2 : ⟪gnomonicEmbed m (gnomonicProj m q) + t_max • northPoleVec m, northPoleVec m⟫ = t_max := by
          rw [inner_add_left, inner_gnomonicEmbed_northPoleVec, zero_add, real_inner_smul_left,
            real_inner_self_eq_norm_sq, norm_northPoleVec]; ring
        rw [h2] at h1; exact h1
      exact le_antisymm hge hle
  have hψ_fr : ∀ x ∈ frontier Ω, 0 < ψ x := fun x hx => by
    have hnn := hψ_nn x hx.1
    rcases hnn.eq_or_lt with heq | hlt
    · exfalso
      have hxF' : x ∈ F' := (hψ_zero_iff x hx.1).mp heq.symm
      have hxΩ : x ∈ Ω := Metric.self_subset_thickening (half_pos hδ_pos) F' hxF'
      exact hx.2 (hΩ_open.interior_eq.symm ▸ hxΩ)
    · exact hlt
  -- Get two-sided Monge–Ampère bounds for `ψ` on `Ω` from `mongeAmpereMeasure_fenchelConjugate_bounds`.
  obtain ⟨lam', Lam', hlam', hLam', hlo', hhi'⟩ :=
    mongeAmpereMeasure_fenchelConjugate_bounds (convexOn_gnomonicSupportFn L' _)
      (continuous_gnomonicSupportFn L' _) hw_cont hw_pos hMA hΩ_open hΩ_bdd hΩ_conv hclΩ_sub_int
  have hMA_ψ : TauCeti.mongeAmpereMeasure (volume : Measure (E m))
      (fun x => if x ∈ Ω then (ψ x : EReal) else ⊤) =
      TauCeti.mongeAmpereMeasure (volume : Measure (E m))
      (fun x => if x ∈ Ω then ((fstar x).toReal : EReal) else ⊤) := by
    have heq : (fun x : E m => if x ∈ Ω then (ψ x : EReal) else ⊤) =
        (fun x : E m => if x ∈ Ω then (((fstar x).toReal + (0 : E m →ₗ[ℝ] ℝ) x + h_top : ℝ) : EReal) else ⊤) := by
      funext x; by_cases hx : x ∈ Ω
      · simp [hx, ψ]
      · simp [hx]
    rw [heq, TauCeti.mongeAmpereMeasure_ite_add_linearMap]
  -- Apply Caffarelli's strict convexity theorem to `ψ` on `Ω`!
  have hq₁F' : gnomonicProj m q₁ ∈ F' := ⟨q₁, ⟨hq₁L, hq₁_last⟩, rfl⟩
  have hq₂F' : gnomonicProj m q₂ ∈ F' := ⟨q₂, ⟨hq₂L, hq₂_last⟩, rfl⟩
  have hq₁Ω : gnomonicProj m q₁ ∈ Ω := Metric.self_subset_thickening (half_pos hδ_pos) F' hq₁F'
  have hq₂Ω : gnomonicProj m q₂ ∈ Ω := Metric.self_subset_thickening (half_pos hδ_pos) F' hq₂F'
  have hproj_eq : gnomonicProj m q₁ = gnomonicProj m q₂ :=
    subsingleton_zeroSet_of_mongeAmpereMeasure_bounds hΩ_open hΩ_bdd hΩ_conv
      hψ_conv hψ_cont hψ_nn hψ_fr hlam' hLam' (hMA_ψ.symm ▸ hlo') (hMA_ψ.symm ▸ hhi')
      ⟨hq₁Ω, (hψ_zero_iff _ (subset_closure hq₁Ω)).mpr hq₁F'⟩
      ⟨hq₂Ω, (hψ_zero_iff _ (subset_closure hq₂Ω)).mpr hq₂F'⟩
  have hq_eq : q₁ = q₂ := by
    ext i; refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [hq₁_last, hq₂_last]
    · exact congrArg (fun v : E m => v j) hproj_eq
  exact Q.symm.injective hq_eq

/-! ### Part C: `C¹` differentiability, strict convexity, and local `C^{1,α}` regularity -/

/-- Every subgradient of `u_{L, Q}` at `y` is the gnomonic projection of `Q⁻¹ p` for a supporting
point `p ∈ L` in direction `Q (gnomonicSphere y)`. -/
private lemma subdifferential_gnomonicSupportFn_subsingleton {m : ℕ} (hm : 1 ≤ m)
    {L : ConvexBody (E (m + 1))} (hL : HasOriginInInterior L)
    {f_L : PosContSphere (m + 1)}
    (hfL : (mixedVolumeContext (by omega : 2 ≤ m + 1)).HasCurvatureFn L f_L)
    (Q : E (m + 1) ≃ₗᵢ[ℝ] E (m + 1)) (y : E m) :
    (TauCeti.subdifferential (innerₗ (E m)) (fun z => (gnomonicSupportFn L Q z : EReal)) y).Subsingleton := by
  intro g₁ hg₁ g₂ hg₂
  -- For any `g ∈ ∂u_{L, Q}(y)`, define `t = u_{L, Q}(y) - ⟪g, y⟫` and `q = (g, t)`.
  -- We show `Q q ∈ L` and `⟪Q q, Q (gnomonicLift y)⟫ = h_L(Q (gnomonicLift y))`!
  have hmem_L : ∀ g ∈ TauCeti.subdifferential (innerₗ (E m)) (fun z => (gnomonicSupportFn L Q z : EReal)) y,
      ∃ p ∈ L, ⟪p, (sphereHomeomorphOfLinearIsometryEquiv Q (gnomonicSphere y)).1⟫ =
        supportOnSphere L (sphereHomeomorphOfLinearIsometryEquiv Q (gnomonicSphere y)) ∧
        gnomonicProj m (Q.symm p) = g := by
    intro g hg
    have hsub : ∀ z : E m, gnomonicSupportFn L Q y + ⟪z - y, g⟫ ≤ gnomonicSupportFn L Q z := fun z => by
      have h1 := (TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ (E m))
        (fun _ => EReal.coe_ne_bot _) (EReal.coe_ne_top _)).1 hg z (EReal.coe_ne_top _)
      simpa only [EReal.toReal_coe, innerₗ_apply_apply] using h1
    obtain ⟨p₀, hp₀, hp₀_eq⟩ := exists_mem_supportFn_eq L (Q (gnomonicLift y))
    have hnorm_pos := norm_gnomonicLift_pos y
    have hlift_eq : Q (gnomonicLift y) = ‖gnomonicLift y‖ •
        (sphereHomeomorphOfLinearIsometryEquiv Q (gnomonicSphere y)).1 := by
      change Q (gnomonicLift y) = ‖gnomonicLift y‖ • Q (‖gnomonicLift y‖⁻¹ • gnomonicLift y)
      rw [map_smul, smul_smul, mul_inv_cancel₀ hnorm_pos.ne', one_smul]
    have hp₀_sph : ⟪p₀, (sphereHomeomorphOfLinearIsometryEquiv Q (gnomonicSphere y)).1⟫ =
        supportOnSphere L (sphereHomeomorphOfLinearIsometryEquiv Q (gnomonicSphere y)) := by
      rw [hlift_eq, real_inner_smul_right, supportFn_smul_vec L hnorm_pos.le] at hp₀_eq
      exact mul_left_cancel₀ hnorm_pos.ne' hp₀_eq
    refine ⟨p₀, hp₀, hp₀_sph, ?_⟩
    -- Prove `gnomonicProj m (Q.symm p₀) = g` by testing `hsub (y + s • v)` as `s → 0⁺` for every `v : E m`!
    apply ext_inner_left ℝ; intro v
    have hle_dir : ∀ w : E m, ⟪w, g⟫ ≤ ⟪w, gnomonicProj m (Q.symm p₀)⟫ := fun w => by
      by_contra hlt; push Not at hlt
      -- For each `k : ℕ`, let `p_k ∈ L` attain `supportFn L (Q (gnomonicLift (y + (k+1)⁻¹ • w)))`.
      choose pseq hpseq_mem hpseq_eq using fun k : ℕ =>
        exists_mem_supportFn_eq L (Q (gnomonicLift (y + ((k : ℝ) + 1)⁻¹ • w)))
      obtain ⟨p_lim, hp_lim, φ, hφ_mono, hφ_lim⟩ := L.isCompact.tendsto_subseq hpseq_mem
      have hlim_y : Tendsto (fun k : ℕ => y + ((φ k : ℝ) + 1)⁻¹ • w) atTop (𝓝 y) := by
        have h1 : Tendsto (fun k : ℕ => ((φ k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
          (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop).congr fun k => by
            simp [one_div]
        simpa using (tendsto_const_nhds (x := y)).add (h1.smul (tendsto_const_nhds (x := w)))
      have hlim_vec : Tendsto (fun k : ℕ => Q (gnomonicLift (y + ((φ k : ℝ) + 1)⁻¹ • w))) atTop
          (𝓝 (Q (gnomonicLift y))) :=
        (Q.continuous.comp (contDiff_gnomonicLift m).continuous).continuousAt.tendsto.comp hlim_y
      have hp_lim_eq : ⟪p_lim, Q (gnomonicLift y)⟫ = supportFn L (Q (gnomonicLift y)) := by
        have hLHS := hφ_lim.inner (𝕜 := ℝ) hlim_vec
        have hRHS : Tendsto (fun k : ℕ => gnomonicSupportFn L Q (y + ((φ k : ℝ) + 1)⁻¹ • w)) atTop
            (𝓝 (gnomonicSupportFn L Q y)) :=
          (continuous_gnomonicSupportFn L Q).continuousAt.tendsto.comp hlim_y
        exact tendsto_nhds_unique hLHS ((hRHS.congr fun k => (hpseq_eq (φ k)).symm))
      have hp_lim_sph : ⟪p_lim, (sphereHomeomorphOfLinearIsometryEquiv Q (gnomonicSphere y)).1⟫ =
          supportOnSphere L (sphereHomeomorphOfLinearIsometryEquiv Q (gnomonicSphere y)) := by
        rw [hlift_eq, real_inner_smul_right, supportFn_smul_vec L hnorm_pos.le] at hp_lim_eq
        exact mul_left_cancel₀ hnorm_pos.ne' hp_lim_eq
      have hp_lim_eq_p₀ : p_lim = p₀ :=
        unique_supportPoint_of_hasCurvatureFn hm hL hfL _ hp_lim hp₀ hp_lim_sph hp₀_sph
      -- For every `k`, `⟪w, g⟫ ≤ ⟪w, gnomonicProj m (Q⁻¹ (pseq (φ k)))⟫`!
      have hge_k : ∀ k : ℕ, ⟪w, g⟫ ≤ ⟪w, gnomonicProj m (Q.symm (pseq (φ k)))⟫ := fun k => by
        set s : ℝ := ((φ k : ℝ) + 1)⁻¹
        have hs : 0 < s := by positivity
        have h1 := hsub (y + s • w)
        rw [add_sub_cancel_left, real_inner_smul_left] at h1
        have h2 : gnomonicSupportFn L Q (y + s • w) =
            ⟪pseq (φ k), Q (gnomonicLift y)⟫ + s * ⟪w, gnomonicProj m (Q.symm (pseq (φ k)))⟫ := by
          rw [gnomonicSupportFn, ← hpseq_eq (φ k)]
          have hadd : Q (gnomonicLift (y + s • w)) = Q (gnomonicLift y) + s • Q (gnomonicEmbed m w) := by
            rw [← map_smul, ← map_add]; congr 1
            simp only [gnomonicLift, map_add, map_smul]; abel
          rw [hadd, inner_add_right, real_inner_smul_right]
          congr 2
          rw [← Q.symm.inner_map_map, Q.symm_apply_apply, inner_gnomonicEmbed_right, real_inner_comm]
        have h3 : ⟪pseq (φ k), Q (gnomonicLift y)⟫ ≤ gnomonicSupportFn L Q y :=
          inner_le_supportFn (hpseq_mem (φ k)) _
        have h4 : s * ⟪w, g⟫ ≤ s * ⟪w, gnomonicProj m (Q.symm (pseq (φ k)))⟫ := by linarith
        exact le_of_mul_le_mul_left h4 hs
      have hlim_in : Tendsto (fun k : ℕ => ⟪w, gnomonicProj m (Q.symm (pseq (φ k)))⟫) atTop
          (𝓝 ⟪w, gnomonicProj m (Q.symm p₀)⟫) := by
        rw [← hp_lim_eq_p₀]
        exact (continuous_const.inner ((gnomonicProj m).continuous_of_finiteDimensional.comp
          Q.symm.continuous)).continuousAt.tendsto.comp hφ_lim
      exact not_le_of_gt hlt (ge_of_tendsto hlim_in (Eventually.of_forall hge_k))
    have h1 := hle_dir v
    have h2 := hle_dir (-v)
    rw [inner_neg_left, inner_neg_left] at h2
    linarith
  obtain ⟨p₁, hp₁, hs₁, hg₁_eq⟩ := hmem_L g₁ hg₁
  obtain ⟨p₂, hp₂, hs₂, hg₂_eq⟩ := hmem_L g₂ hg₂
  have hp_eq : p₁ = p₂ := unique_supportPoint_of_hasCurvatureFn hm hL hfL _ hp₁ hp₂ hs₁ hs₂
  rw [← hg₁_eq, ← hg₂_eq, hp_eq]

/-- **Global `C¹` regularity of gnomonic support functions**: if `L ∈ 𝒦_o` (`1 ≤ m`) has a
positive continuous curvature function, then `gnomonicSupportFn L Q` is `C¹` on all of `E m`. -/
theorem contDiff_one_gnomonicSupportFn {m : ℕ} (hm : 1 ≤ m)
    {L : ConvexBody (E (m + 1))} (hL : HasOriginInInterior L)
    {f_L : PosContSphere (m + 1)}
    (hfL : (mixedVolumeContext (by omega : 2 ≤ m + 1)).HasCurvatureFn L f_L)
    (Q : E (m + 1) ≃ₗᵢ[ℝ] E (m + 1)) :
    ContDiff ℝ 1 (gnomonicSupportFn L Q) := by
  let u := gnomonicSupportFn L Q
  have hu_conv : ConvexOn ℝ Set.univ u := convexOn_gnomonicSupportFn L Q
  have hf_conv : Convex ℝ {p : E m × ℝ | (u p.1 : EReal) ≤ p.2} := by
    have := TauCeti.convexOn_iff_convex_epigraph_ite.1 hu_conv
    simpa using this
  have hdiff : Differentiable ℝ u := fun y => by
    have hdom : y ∈ interior {z : E m | (u z : EReal) ≠ ⊤} := by
      have : {z : E m | (u z : EReal) ≠ ⊤} = Set.univ := by ext z; simp
      rw [this, interior_univ]; exact mem_univ y
    have h := (TauCeti.differentiableAt_toReal_iff_subsingleton_subdifferential hf_conv
      (fun _ => EReal.coe_ne_bot _) hdom).2 (subdifferential_gnomonicSupportFn_subsingleton hm hL hfL Q y)
    simpa using h
  rw [contDiff_one_iff_fderiv]
  refine ⟨hdiff, ?_⟩
  exact continuousOn_univ.mp (hu_conv.continuousOn_fderiv isOpen_univ hdiff.differentiableOn)

/-- **Strict convexity of `gnomonicSupportFn L Q`**: for any distinct `x ≠ y`, the supporting
hyperplane at `x` lies strictly below `u_{L, Q}(y)`. -/
theorem strict_support_ineq_gnomonicSupportFn {m : ℕ} (hm : 1 ≤ m)
    {L : ConvexBody (E (m + 1))} (hL : HasOriginInInterior L)
    {f_L : PosContSphere (m + 1)}
    (hfL : (mixedVolumeContext (by omega : 2 ≤ m + 1)).HasCurvatureFn L f_L)
    (Q : E (m + 1) ≃ₗᵢ[ℝ] E (m + 1)) {x y : E m} (hxy : x ≠ y) :
    gnomonicSupportFn L Q x + ⟪∇ (gnomonicSupportFn L Q) x, y - x⟫ <
      gnomonicSupportFn L Q y := by
  let u := gnomonicSupportFn L Q
  have hdiff : Differentiable ℝ u := (contDiff_one_gnomonicSupportFn hm hL hfL Q).differentiable one_ne_zero
  have hu_conv : ConvexOn ℝ Set.univ u := convexOn_gnomonicSupportFn L Q
  have hle : u x + ⟪∇ u x, y - x⟫ ≤ u y := by
    have := hu_conv.inner_gradient_sub_le (hdiff x) y
    linarith
  rcases hle.eq_or_lt with heq | hlt
  · exfalso
    -- Construct the supporting point `p ∈ L` in direction `Q (gnomonicSphere x)`.
    obtain ⟨p, hp, hp_eq⟩ := exists_mem_supportFn_eq L (Q (gnomonicLift x))
    -- Show `g := gnomonicProj m (Q⁻¹ p) = ∇ u x` because `g ∈ ∂u(x)`!
    have hg_sub : ∀ z : E m, u x + ⟪z - x, gnomonicProj m (Q.symm p)⟫ ≤ u z := fun z => by
      have h1 : ⟪p, Q (gnomonicLift z)⟫ ≤ u z := inner_le_supportFn hp _
      have h2 : ⟪p, Q (gnomonicLift z)⟫ = u x + ⟪z - x, gnomonicProj m (Q.symm p)⟫ := by
        have hdiff_lift : Q (gnomonicLift z) = Q (gnomonicLift x) + Q (gnomonicEmbed m (z - x)) := by
          rw [← map_add]; congr 1
          simp only [gnomonicLift, map_sub]; abel
        rw [hdiff_lift, inner_add_right, hp_eq, ← Q.symm.inner_map_map, Q.symm_apply_apply,
          inner_gnomonicEmbed_right, real_inner_comm]
        rfl
      linarith
    have hg_eq : gnomonicProj m (Q.symm p) = ∇ u x := by
      have hmem : gnomonicProj m (Q.symm p) ∈ TauCeti.subdifferential (innerₗ (E m)) (fun z => (u z : EReal)) x := by
        rw [TauCeti.mem_subdifferential_iff_forall_toReal_add_le _ (fun _ => EReal.coe_ne_bot _) (EReal.coe_ne_top _)]
        intro z _
        simpa only [EReal.toReal_coe, innerₗ_apply_apply] using hg_sub z
      exact (TauCeti.hasGradientAt_toReal_of_mem_subdifferential hmem
        (Eventually.of_forall fun _ => EReal.coe_ne_top _) (hdiff x)).gradient.symm
    -- Now `⟪p, Q (gnomonicLift y)⟫ = u x + ⟪y - x, ∇ u x⟫ = u y = h_L(Q (gnomonicLift y))`!
    have hp_y : ⟪p, Q (gnomonicLift y)⟫ = supportFn L (Q (gnomonicLift y)) := by
      have hdiff_lift : Q (gnomonicLift y) = Q (gnomonicLift x) + Q (gnomonicEmbed m (y - x)) := by
        rw [← map_add]; congr 1; simp only [gnomonicLift, map_sub]; abel
      conv_lhs => rw [hdiff_lift]
      rw [inner_add_right, hp_eq, ← Q.symm.inner_map_map, Q.symm_apply_apply,
        inner_gnomonicEmbed_right, hg_eq]
      exact heq
    -- So BOTH `Q (gnomonicSphere x)` and `Q (gnomonicSphere y)` are outer unit normals at `p ∈ L`!
    have hnorm_of : ∀ z : E m, ⟪p, Q (gnomonicLift z)⟫ = supportFn L (Q (gnomonicLift z)) →
        ⟪p, (sphereHomeomorphOfLinearIsometryEquiv Q (gnomonicSphere z)).1⟫ =
          supportOnSphere L (sphereHomeomorphOfLinearIsometryEquiv Q (gnomonicSphere z)) := fun z hz => by
      have hpos := norm_gnomonicLift_pos z
      have hvec : Q (gnomonicLift z) = ‖gnomonicLift z‖ •
          (sphereHomeomorphOfLinearIsometryEquiv Q (gnomonicSphere z)).1 := by
        change Q (gnomonicLift z) = ‖gnomonicLift z‖ • Q (‖gnomonicLift z‖⁻¹ • gnomonicLift z)
        rw [map_smul, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
      rw [hvec, real_inner_smul_right, supportFn_smul_vec L hpos.le] at hz
      exact mul_left_cancel₀ hpos.ne' hz
    have hsph_eq := unique_outerNormal_of_hasCurvatureFn hm hL hfL hp
      (hnorm_of x hp_eq) (hnorm_of y hp_y)
    exact hxy (gnomonicSphere_injective m ((sphereHomeomorphOfLinearIsometryEquiv Q).injective hsph_eq))
  · exact hlt

/-- **Uniform compactly contained sections for `gnomonicSupportFn L Q`**: for any radius `R > 0`,
there exists a uniform height `H > 0` such that for every `x ∈ ball 0 R`, the section
`S_u(x, H)` inside `ball 0 (R + 2)` is bounded with `closure (S_u(x, H)) ⊆ ball 0 (R + 2)`. -/
theorem exists_uniform_compact_sections_gnomonicSupportFn {m : ℕ} (hm : 1 ≤ m)
    {L : ConvexBody (E (m + 1))} (hL : HasOriginInInterior L)
    {f_L : PosContSphere (m + 1)}
    (hfL : (mixedVolumeContext (by omega : 2 ≤ m + 1)).HasCurvatureFn L f_L)
    (Q : E (m + 1) ≃ₗᵢ[ℝ] E (m + 1)) {R : ℝ} (hR : 0 < R) :
    ∃ H > 0, ∀ x ∈ Metric.ball (0 : E m) R,
      Bornology.IsBounded (TauCeti.convexSection (Metric.ball (0 : E m) (R + 2))
        (gnomonicSupportFn L Q) x (innerₗ (E m) (∇ (gnomonicSupportFn L Q) x)) H) ∧
      closure (TauCeti.convexSection (Metric.ball (0 : E m) (R + 2))
        (gnomonicSupportFn L Q) x (innerₗ (E m) (∇ (gnomonicSupportFn L Q) x)) H) ⊆
        Metric.ball (0 : E m) (R + 2) := by
  let u := gnomonicSupportFn L Q
  have hu_cd1 : ContDiff ℝ 1 u := contDiff_one_gnomonicSupportFn hm hL hfL Q
  have hu_conv : ConvexOn ℝ Set.univ u := convexOn_gnomonicSupportFn L Q
  have hgrad_cont : Continuous (∇ u) :=
    (InnerProductSpace.toDual ℝ (E m)).symm.continuous.comp (hu_cd1.continuous_fderiv one_ne_zero)
  let D : E m × E m → ℝ := fun p => u p.2 - u p.1 - ⟪∇ u p.1, p.2 - p.1⟫
  have hD_cont : Continuous D :=
    ((hu_cd1.continuous.comp continuous_snd).sub (hu_cd1.continuous.comp continuous_fst)).sub
      ((hgrad_cont.comp continuous_fst).inner (continuous_snd.sub continuous_fst))
  let K : Set (E m × E m) := Metric.closedBall (0 : E m) R ×ˢ Metric.sphere (0 : E m) (R + 1)
  have hK_comp : IsCompact K := (isCompact_closedBall 0 R).prod (isCompact_sphere 0 (R + 1))
  have hK_ne : K.Nonempty := by
    have : Nontrivial (E m) := by
      refine ⟨⟨EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ), 0, fun h => ?_⟩⟩
      have h0 := congrArg (fun v : E m => v ⟨0, by omega⟩) h
      simp at h0
    obtain ⟨e, he⟩ := exists_norm_eq (E := E m) (by positivity : (0 : ℝ) ≤ R + 1)
    exact ⟨(0, e), mem_closedBall_self hR.le, mem_sphere_zero_iff_norm.mpr he⟩
  obtain ⟨p₀, hp₀K, hp₀_min⟩ := hK_comp.exists_isMinOn hK_ne hD_cont.continuousOn
  have hp₀_ne : p₀.1 ≠ p₀.2 := fun heq => by
    have h1 : ‖p₀.1‖ ≤ R := mem_closedBall_zero_iff.mp hp₀K.1
    have h2 : ‖p₀.2‖ = R + 1 := mem_sphere_zero_iff_norm.mp hp₀K.2
    rw [heq] at h1; linarith
  have hD_pos : 0 < D p₀ := by
    dsimp only [D]
    linarith [strict_support_ineq_gnomonicSupportFn hm hL hfL Q hp₀_ne]
  refine ⟨D p₀ / 2, half_pos hD_pos, fun x hx => ?_⟩
  have hsub : TauCeti.convexSection (Metric.ball (0 : E m) (R + 2)) u x (innerₗ (E m) (∇ u x)) (D p₀ / 2) ⊆
      Metric.closedBall (0 : E m) (R + 1) := by
    intro y hy
    obtain ⟨_, hylt⟩ := (TauCeti.mem_convexSection_iff).1 hy
    by_contra hy_gt
    rw [mem_closedBall_zero_iff, not_le] at hy_gt
    -- Intersect the ray from `x` (`‖x‖ < R`) to `y` (`‖y‖ > R + 1`) with the sphere `‖z‖ = R + 1`.
    have hx_lt : ‖x‖ < R := mem_ball_zero_iff.mp hx
    have hcont_t : Continuous (fun t : ℝ => ‖(1 - t) • x + t • y‖) :=
      (((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)).norm
    have h0 : ‖(1 - (0 : ℝ)) • x + (0 : ℝ) • y‖ < R + 1 := by simp; linarith
    have h1 : R + 1 < ‖(1 - (1 : ℝ)) • x + (1 : ℝ) • y‖ := by simp; exact hy_gt
    obtain ⟨t, htIcc, ht_eq⟩ := intermediate_value_Icc zero_le_one hcont_t.continuousOn ⟨h0.le, h1.le⟩
    have ht_pos : 0 < t := by
      rcases htIcc.1.eq_or_lt with rfl | hlt
      · simp at ht_eq; linarith
      · exact hlt
    have ht_le1 : t ≤ 1 := htIcc.2
    set z : E m := (1 - t) • x + t • y
    have hz_sph : z ∈ Metric.sphere (0 : E m) (R + 1) := mem_sphere_zero_iff_norm.mpr ht_eq
    have hDz : D p₀ ≤ D (x, z) := hp₀_min ⟨Metric.ball_subset_closedBall hx, hz_sph⟩
    have hconv_z : D (x, z) ≤ t * D (x, y) := by
      have h1 := hu_conv.2 (mem_univ x) (mem_univ y) (by linarith : 0 ≤ 1 - t) ht_pos.le (by ring)
      have hz_sub : z - x = t • (y - x) := by dsimp only [z]; rw [sub_smul, one_smul, smul_sub]; abel
      dsimp only [D]; rw [hz_sub, real_inner_smul_right]
      simp only [smul_eq_mul] at h1
      linarith
    have hDy_lt : D (x, y) < D p₀ / 2 := by
      change u y - u x - ⟪∇ u x, y - x⟫ < D p₀ / 2
      rw [innerₗ_apply_apply] at hylt
      linarith [real_inner_comm (∇ u x) (y - x)]
    have hD_nn : 0 ≤ D (x, y) := by
      have := (contDiff_one_gnomonicSupportFn hm hL hfL Q).differentiable one_ne_zero
      dsimp only [D]
      linarith [hu_conv.inner_gradient_sub_le (this x) y]
    nlinarith
  refine ⟨(isBounded_closedBall (x := (0 : E m)) (r := R + 1)).subset hsub, ?_⟩
  exact (isClosed_closedBall.closure_subset_iff.mpr hsub).trans (Metric.closedBall_subset_ball (by linarith))

/-- **Local `C^{1,α}` regularity of gnomonic support functions**: for any `L ∈ 𝒦_o` (`1 ≤ m`) with
a positive continuous curvature function `f_L`, any orthogonal `Q`, and any compact `K ⊆ E m`, the
gradient `∇ u_{L, Q}` is Hölder continuous on `K`. -/
theorem exists_holderOnWith_gradient_gnomonicSupportFn {m : ℕ} (hm : 1 ≤ m)
    {L : ConvexBody (E (m + 1))} (hL : HasOriginInInterior L)
    {f_L : PosContSphere (m + 1)}
    (hfL : (mixedVolumeContext (by omega : 2 ≤ m + 1)).HasCurvatureFn L f_L)
    (Q : E (m + 1) ≃ₗᵢ[ℝ] E (m + 1)) {K : Set (E m)} (hK : IsCompact K) :
    ∃ α C : ℝ≥0, 0 < α ∧ α ≤ 1 ∧ HolderOnWith C α (∇ (gnomonicSupportFn L Q)) K := by
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall (0 : E m)
  set R : ℝ := max 1 R₀ + 1
  have hR_pos : 0 < R := by
    have : 0 ≤ max 1 R₀ := le_trans zero_le_one (le_max_left 1 R₀)
    linarith
  have hK_sub : K ⊆ Metric.ball (0 : E m) R :=
    hR₀.trans (Metric.closedBall_subset_ball (by linarith [le_max_right (1 : ℝ) R₀]))
  obtain ⟨Lip, hLip⟩ := lipschitz_gnomonicSupportFn L Q
  obtain ⟨H, hH, hsec⟩ := exists_uniform_compact_sections_gnomonicSupportFn hm hL hfL Q hR_pos
  obtain ⟨lam, Lam, hlam, _, _, hlo, hhi⟩ :=
    exists_mongeAmpereMeasure_bounds_gnomonicSupportFn hm hL hfL Q (by linarith : 0 < R + 2)
  exact TauCeti.exists_holderOnWith_gradient_of_mongeAmpereMeasure_bounds (volume : Measure (E m))
    isOpen_ball (convex_ball 0 (R + 2)) isOpen_ball (Metric.ball_subset_ball (by linarith))
    hK hK_sub (convexOn_gnomonicSupportFn L Q)
    ((contDiff_one_gnomonicSupportFn hm hL hfL Q).differentiable one_ne_zero)
    hLip hH hsec hlam hlo hhi

end

end CurvatureImageIterations

module

public import CurvatureImageIterations.ConvexGeometry.SupportFunction
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

@[expose] public section

/-!
# Volume, Spherical Measure, Polar Bodies, and the Blaschke Selection Theorem

This module builds the measure-theoretic and compactness tools natively in Mathlib:

* Euclidean volume `vol K = volume.real (K : Set (E n))` and spherical Lebesgue measure
  `sphereMeasure n = Measure.toSphere volume`.
* Scaling, translation, linear-image (`det`), and Hausdorff-continuity properties of `vol`.
* **Blaschke selection theorem** (`blaschke_selection`) for uniformly bounded bodies in `𝒦_o`,
  proved directly via Arzelà–Ascoli on support functions.
* **Polar bodies** `polarBody K` and the polar-coordinate volume formula
  `V(K°) = (1/n) ∫_{𝕊ⁿ⁻¹} h_K(u)^{-n} dσ(u)`, proved directly from
  `Measure.measurePreserving_homeomorphUnitSphereProd`.
* **Antipodal invariance** of `sphereMeasure n`, implying the centroid integral condition (3.2)
  holds automatically for even `φ` and origin-symmetric `K`.
* **Uniqueness of translation** satisfying the centroid integral condition (3.2) for any `p ≠ 1`,
  proved elementarily without external axioms.
* **Limit preservation** of the integral condition (3.2) and the topological full-sequence
  convergence criterion `tendsto_of_subseq_tendsto_eq`.
-/

open scoped RealInnerProductSpace Pointwise Topology ENNReal NNReal BoundedContinuousFunction
open Set Metric Filter MeasureTheory

namespace CurvatureImageIterations

noncomputable section

/-! ### Spherical Lebesgue measure and Euclidean volume -/

/-- Spherical Lebesgue measure `σ` on `𝕊ⁿ⁻¹ ⊂ ℝⁿ`. -/
def sphereMeasure (n : ℕ) : Measure (Sphere n) :=
  Measure.toSphere (volume : Measure (E n))

/-- The `n`-dimensional Euclidean volume `V(K)` of a convex body `K ⊂ ℝⁿ`. -/
def vol {n : ℕ} (K : ConvexBody (E n)) : ℝ :=
  (volume : Measure (E n)).real (K : Set (E n))

lemma nontrivial_E_of_pos {n : ℕ} (hn : 0 < n) : Nontrivial (E n) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine ⟨⟨EuclideanSpace.single ⟨0, hn⟩ 1, 0, ?_⟩⟩
  intro h
  have h0 : (EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ) : E n) ⟨0, hn⟩ = (0 : E n) ⟨0, hn⟩ :=
    congrArg (fun v => v ⟨0, hn⟩) h
  simp at h0

instance instIsFiniteMeasure_sphereMeasure (n : ℕ) : IsFiniteMeasure (sphereMeasure n) := by
  unfold sphereMeasure
  infer_instance

instance instIsOpenPosMeasure_sphereMeasure (n : ℕ) :
    (sphereMeasure n).IsOpenPosMeasure := by
  unfold sphereMeasure
  infer_instance

theorem sphereMeasure_real_univ {n : ℕ} (hn : 0 < n) :
    (sphereMeasure n).real Set.univ = (n : ℝ) * vol (unitBall n) := by
  have : Nontrivial (E n) := nontrivial_E_of_pos hn
  rw [sphereMeasure, Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin, vol, coe_unitBall,
    Measure.addHaar_real_closedBall_eq_addHaar_real_ball]

theorem vol_nonneg {n : ℕ} (K : ConvexBody (E n)) : 0 ≤ vol K :=
  measureReal_nonneg

theorem vol_mono {n : ℕ} {K L : ConvexBody (E n)} (hKL : K ≤ L) : vol K ≤ vol L :=
  measureReal_mono hKL L.isCompact.measure_lt_top.ne

theorem vol_pos_of_hasOriginInInterior {n : ℕ} {K : ConvexBody (E n)}
    (hK : HasOriginInInterior K) : 0 < vol K := by
  obtain ⟨r, hr, hsub⟩ := closedBall_subset_of_hasOriginInInterior hK
  have hball : Metric.ball (0 : E n) r ⊆ (K : Set (E n)) :=
    Metric.ball_subset_closedBall.trans hsub
  have hpos : 0 < (volume : Measure (E n)).real (Metric.ball (0 : E n) r) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 hr).ne' measure_ball_lt_top.ne
  exact hpos.trans_le (measureReal_mono hball K.isCompact.measure_lt_top.ne)

theorem vol_unitBall_pos (n : ℕ) : 0 < vol (unitBall n) :=
  vol_pos_of_hasOriginInInterior (hasOriginInInterior_unitBall n)

theorem sphereMeasure_real_univ_pos {n : ℕ} (hn : 0 < n) :
    0 < (sphereMeasure n).real Set.univ := by
  rw [sphereMeasure_real_univ hn]
  exact mul_pos (Nat.cast_pos.mpr hn) (vol_unitBall_pos n)

theorem vol_translate {n : ℕ} (K : ConvexBody (E n)) (x : E n) :
    vol (translate K x) = vol K := by
  rw [vol, vol, measureReal_def, measureReal_def]
  change ((volume : Measure (E n)) ((fun y => y + x) '' (K : Set (E n)))).toReal = _
  rw [Set.image_add_right, measure_preimage_add_right]

theorem vol_smul {n : ℕ} (c : ℝ) (K : ConvexBody (E n)) :
    vol (c • K) = |c| ^ n * vol K := by
  rw [vol, vol, ConvexBody.coe_smul, measureReal_def, measureReal_def,
    Measure.addHaar_smul, finrank_euclideanSpace_fin, abs_pow,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg (abs_nonneg c) n)]

theorem vol_smul_of_nonneg {n : ℕ} {c : ℝ} (hc : 0 ≤ c) (K : ConvexBody (E n)) :
    vol (c • K) = c ^ n * vol K := by
  rw [vol_smul, abs_of_nonneg hc]

theorem vol_linearImage {n : ℕ} (A : E n →ₗ[ℝ] E n) (K : ConvexBody (E n)) :
    vol (linearImage A K) = |LinearMap.det A| * vol K := by
  rw [vol, vol, coe_linearImage, measureReal_def, measureReal_def,
    Measure.addHaar_image_linearMap, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _)]

theorem vol_linearImage_of_det_eq_one {n : ℕ} {A : E n →ₗ[ℝ] E n}
    (hdet : LinearMap.det A = 1) (K : ConvexBody (E n)) :
    vol (linearImage A K) = vol K := by
  rw [vol_linearImage, hdet, abs_one, one_mul]

/-- Volume is continuous with respect to the Hausdorff distance on `𝒦_o`. -/
theorem tendsto_vol_of_tendsto {n : ℕ} {K : ℕ → ConvexBody (E n)} {L : ConvexBody (E n)}
    (hL : HasOriginInInterior L) (hlim : Tendsto K atTop (𝓝 L)) :
    Tendsto (fun i => vol (K i)) atTop (𝓝 (vol L)) := by
  obtain ⟨a, _, ha, hbounds⟩ := exists_bounds_supportOnSphere hL
  have hVpos : 0 < vol L := vol_pos_of_hasOriginInInterior hL
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Choose δ ∈ (0, 1) such that max(1 - (1 - δ)^n, (1 + δ)^n - 1) * vol L < ε.
  have h1 : Tendsto (fun t : ℝ => (1 + t) ^ n * vol L) (𝓝 0) (𝓝 (vol L)) := by
    have hc : Continuous (fun t : ℝ => (1 + t) ^ n * vol L) :=
      (((continuous_const : Continuous fun _ : ℝ => (1 : ℝ)).add continuous_id).pow n).mul
        continuous_const
    simpa using hc.tendsto 0
  have h2 : Tendsto (fun t : ℝ => (1 - t) ^ n * vol L) (𝓝 0) (𝓝 (vol L)) := by
    have hc : Continuous (fun t : ℝ => (1 - t) ^ n * vol L) :=
      (((continuous_const : Continuous fun _ : ℝ => (1 : ℝ)).sub continuous_id).pow n).mul
        continuous_const
    simpa using hc.tendsto 0
  rw [Metric.tendsto_nhds_nhds] at h1 h2
  obtain ⟨δ₁, hδ₁, h1'⟩ := h1 ε hε
  obtain ⟨δ₂, hδ₂, h2'⟩ := h2 ε hε
  let δ : ℝ := min (min δ₁ δ₂) (1 / 2)
  have hδpos : 0 < δ := lt_min (lt_min hδ₁ hδ₂) (by norm_num)
  have hδ1 : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hδ_lt1 : δ / 2 < δ₁ :=
    lt_of_lt_of_le (half_lt_self hδpos) ((min_le_left _ _).trans (min_le_left _ _))
  have hδ_lt2 : δ / 2 < δ₂ :=
    lt_of_lt_of_le (half_lt_self hδpos) ((min_le_left _ _).trans (min_le_right _ _))
  let η : ℝ := δ / 2
  have hηpos : 0 < η := half_pos hδpos
  have hη1 : η < 1 := (half_lt_self hδpos).trans hδ1
  have hU : |(1 + η) ^ n * vol L - vol L| < ε := by
    have := h1' (x := η) (by simpa [Real.dist_eq, abs_of_pos hηpos] using hδ_lt1)
    simpa [Real.dist_eq] using this
  have hD : |(1 - η) ^ n * vol L - vol L| < ε := by
    have := h2' (x := η) (by simpa [Real.dist_eq, abs_of_pos hηpos] using hδ_lt2)
    simpa [Real.dist_eq] using this
  obtain ⟨N, hN⟩ := tendsto_iff_uniform_supportOnSphere.mp hlim (η * a) (mul_pos hηpos ha)
  refine ⟨N, fun i hi => ?_⟩
  have hle_sub : (1 - η) • L ≤ K i := by
    rw [le_iff_supportOnSphere_le]
    intro u
    rw [supportOnSphere_smul_body L (by linarith)]
    have hdiff := (abs_lt.mp (hN i hi u)).1
    have hau := (hbounds u).1
    nlinarith
  have hle_sup : K i ≤ (1 + η) • L := by
    rw [le_iff_supportOnSphere_le]
    intro u
    rw [supportOnSphere_smul_body L (by linarith)]
    have hdiff := (abs_lt.mp (hN i hi u)).2
    have hau := (hbounds u).1
    nlinarith
  have hv_lo : (1 - η) ^ n * vol L ≤ vol (K i) := by
    rw [← vol_smul_of_nonneg (by linarith) L]; exact vol_mono hle_sub
  have hv_hi : vol (K i) ≤ (1 + η) ^ n * vol L := by
    rw [← vol_smul_of_nonneg (by linarith) L]; exact vol_mono hle_sup
  rw [Real.dist_eq, abs_lt]
  constructor
  · linarith [(abs_lt.mp hD).1]
  · linarith [(abs_lt.mp hU).2]

/-! ### Blaschke selection theorem (via Arzelà–Ascoli) -/

/-- **Blaschke Selection Theorem** on uniformly bounded convex bodies in `𝒦_o`:
every sequence `K_i` satisfying `0 < a ≤ h_{K_i} ≤ b` has a subsequence converging in
the Hausdorff metric to a convex body `L ∈ 𝒦_o` with `a ≤ h_L ≤ b`. -/
theorem blaschke_selection {n : ℕ} {K : ℕ → ConvexBody (E n)} {a b : ℝ}
    (ha : 0 < a) (hb : a ≤ b)
    (hbounds : ∀ i (u : Sphere n), a ≤ supportOnSphere (K i) u ∧ supportOnSphere (K i) u ≤ b) :
    ∃ (φ : ℕ → ℕ) (L : ConvexBody (E n)),
      StrictMono φ ∧
      (∀ u : Sphere n, a ≤ supportOnSphere L u ∧ supportOnSphere L u ≤ b) ∧
      Tendsto (K ∘ φ) atTop (𝓝 L) := by
  have hb0 : 0 ≤ b := ha.le.trans hb
  have : CompactSpace (Sphere n) := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  let f : ℕ → (Sphere n →ᵇ ℝ) := fun i =>
    BoundedContinuousFunction.mkOfCompact
      ⟨supportOnSphere (K i), continuous_supportOnSphere (K i)⟩
  have hlip : ∀ i, LipschitzWith ⟨b, hb0⟩ (f i) := by
    intro i
    refine LipschitzWith.of_dist_le_mul fun u v => ?_
    change |supportOnSphere (K i) u - supportOnSphere (K i) v| ≤ b * dist u v
    have hKi_sub : (K i : Set (E n)) ⊆ Metric.closedBall 0 b :=
      (subset_closedBall_iff_supportOnSphere_le hb0).mpr fun w => (hbounds i w).2
    have hnorm : ∀ x ∈ K i, ‖x‖ ≤ b := fun x hx => by
      have := hKi_sub hx; rwa [Metric.mem_closedBall, dist_zero_right] at this
    simpa [supportOnSphere, Subtype.dist_eq, dist_eq_norm] using abs_supportFn_sub_le hnorm u.1 v.1
  have hequi : Equicontinuous (fun (g : Set.range f) => (g.1 : Sphere n → ℝ)) := by
    intro u
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    refine ⟨ε / (b + 1), div_pos hε (by linarith), fun v hv ⟨g, hg⟩ => ?_⟩
    obtain ⟨i, rfl⟩ := hg
    have hdist : dist (f i u) (f i v) ≤ b * dist v u := by
      rw [dist_comm v u]
      exact (hlip i).dist_le_mul u v
    have h1 : b * dist v u < (b + 1) * (ε / (b + 1)) := by
      calc b * dist v u ≤ (b + 1) * dist v u :=
            mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
        _ < (b + 1) * (ε / (b + 1)) := mul_lt_mul_of_pos_left hv (by linarith)
    rw [mul_div_cancel₀ ε (by linarith : b + 1 ≠ 0)] at h1
    exact hdist.trans_lt h1
  have hcomp : IsCompact (closure (Set.range f)) :=
    BoundedContinuousFunction.arzela_ascoli (Set.Icc a b) isCompact_Icc (Set.range f)
      (by rintro _ u ⟨i, rfl⟩; exact hbounds i u) hequi
  obtain ⟨g, _, φ, hφ_mono, hg_lim⟩ :=
    hcomp.tendsto_subseq (fun i => subset_closure (Set.mem_range_self i))
  -- Bounds on the uniform limit `g`.
  have hg_bounds : ∀ u : Sphere n, a ≤ g u ∧ g u ≤ b := by
    intro u
    have hpt : Tendsto (fun j => f (φ j) u) atTop (𝓝 (g u)) := by
      rw [Metric.tendsto_atTop] at hg_lim ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hg_lim ε hε
      exact ⟨N, fun j hj => (BoundedContinuousFunction.dist_coe_le_dist u).trans_lt (hN j hj)⟩
    exact ⟨ge_of_tendsto hpt (Eventually.of_forall fun j => (hbounds (φ j) u).1),
      le_of_tendsto hpt (Eventually.of_forall fun j => (hbounds (φ j) u).2)⟩
  -- Reconstruct the limit body `L = {x | ∀ u ∈ 𝕊ⁿ⁻¹, ⟪x, u⟫ ≤ g u}`.
  let Lset : Set (E n) := { x : E n | ∀ u : Sphere n, ⟪x, u.1⟫ ≤ g u }
  have hL_conv : Convex ℝ Lset := by
    intro x hx y hy s t hs ht hst u
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    calc s * ⟪x, u.1⟫ + t * ⟪y, u.1⟫
        ≤ s * g u + t * g u := add_le_add
          (mul_le_mul_of_nonneg_left (hx u) hs) (mul_le_mul_of_nonneg_left (hy u) ht)
      _ = (s + t) * g u := by ring
      _ = g u := by rw [hst, one_mul]
  have hL_closed : IsClosed Lset := by
    have : Lset = ⋂ u : Sphere n, { x : E n | ⟪x, u.1⟫ ≤ g u } := by ext x; simp [Lset]
    rw [this]
    refine isClosed_iInter fun u => isClosed_le (Continuous.inner (𝕜 := ℝ) continuous_id continuous_const)
      continuous_const
  have hL_sub : Lset ⊆ Metric.closedBall (0 : E n) b := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    by_cases hx0 : x = 0
    · simp [hx0, hb0]
    · have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      let u : Sphere n := ⟨‖x‖⁻¹ • x, by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hxpos), inv_mul_cancel₀ hxpos.ne']⟩
      have h1 := hx u
      have h2 : ⟪x, u.1⟫ = ‖x‖ := by
        simp only [u, real_inner_smul_right, real_inner_self_eq_norm_sq, sq]
        field_simp [hxpos.ne']
      rw [h2] at h1
      exact h1.trans (hg_bounds u).2
  have hL_comp : IsCompact Lset := (isCompact_closedBall (0 : E n) b).of_isClosed_subset hL_closed hL_sub
  have hL_zero : (0 : E n) ∈ Lset := fun u => by
    rw [inner_zero_left]; exact ha.le.trans (hg_bounds u).1
  let L : ConvexBody (E n) := ⟨Lset, hL_conv, hL_comp, ⟨0, hL_zero⟩⟩
  -- Prove `supportOnSphere L u = g u` via compactness of `closedBall 0 b`.
  have hsup_eq : ∀ u : Sphere n, supportOnSphere L u = g u := by
    intro u
    apply le_antisymm
    · rw [supportOnSphere, supportFn_le_iff]; exact fun x hx => hx u
    · -- Pick `x_j ∈ K (φ j)` attaining `h_{K (φ j)}(u)`.
      choose x hx_mem hx_eq using fun j => exists_mem_supportFn_eq (K (φ j)) u.1
      have hx_ball : ∀ j, x j ∈ Metric.closedBall (0 : E n) b := fun j =>
        ((subset_closedBall_iff_supportOnSphere_le hb0).mpr fun w => (hbounds (φ j) w).2) (hx_mem j)
      obtain ⟨x₀, _, ψ, hψ_mono, hx₀_lim⟩ := (isCompact_closedBall (0 : E n) b).tendsto_subseq hx_ball
      have hpt_g : ∀ v : Sphere n, Tendsto (fun k => f (φ (ψ k)) v) atTop (𝓝 (g v)) := by
        intro v
        have hcomp_lim : Tendsto (fun k => f (φ (ψ k))) atTop (𝓝 g) :=
          hg_lim.comp hψ_mono.tendsto_atTop
        rw [Metric.tendsto_atTop] at hcomp_lim ⊢
        intro ε hε
        obtain ⟨N, hN⟩ := hcomp_lim ε hε
        exact ⟨N, fun k hk => (BoundedContinuousFunction.dist_coe_le_dist v).trans_lt (hN k hk)⟩
      have hx₀_L : x₀ ∈ L := by
        intro v
        have h1 : Tendsto (fun k => ⟪x (ψ k), v.1⟫) atTop (𝓝 ⟪x₀, v.1⟫) :=
          ((Continuous.inner (𝕜 := ℝ) continuous_id continuous_const).tendsto x₀).comp hx₀_lim
        exact le_of_tendsto_of_tendsto h1 (hpt_g v)
          (Eventually.of_forall fun k => inner_le_supportFn (hx_mem (ψ k)) v.1)
      have hx₀_eq : ⟪x₀, u.1⟫ = g u := by
        have h1 : Tendsto (fun k => ⟪x (ψ k), u.1⟫) atTop (𝓝 ⟪x₀, u.1⟫) :=
          ((Continuous.inner (𝕜 := ℝ) continuous_id continuous_const).tendsto x₀).comp hx₀_lim
        have h2 : (fun k => ⟪x (ψ k), u.1⟫) = (fun k => f (φ (ψ k)) u) := by
          funext k; exact hx_eq (ψ k)
        rw [h2] at h1
        exact tendsto_nhds_unique h1 (hpt_g u)
      rw [← hx₀_eq]
      exact inner_le_supportFn hx₀_L u.1
  refine ⟨φ, L, hφ_mono, fun u => by rw [hsup_eq u]; exact hg_bounds u, ?_⟩
  rw [tendsto_iff_uniform_supportOnSphere]
  rw [Metric.tendsto_atTop] at hg_lim
  intro ε hε
  obtain ⟨N, hN⟩ := hg_lim ε hε
  refine ⟨N, fun j hj u => ?_⟩
  rw [hsup_eq u]
  exact (BoundedContinuousFunction.dist_coe_le_dist u).trans_lt (hN j hj)

/-! ### Polar bodies and polar-coordinate volume formula -/

/-- The polar body `K° = {y ∈ ℝⁿ | ∀ x ∈ K, ⟪x, y⟫ ≤ 1}` of `K ∈ 𝒦_o`. -/
def polarBody {n : ℕ} (K : ConvexBody (E n)) (hK : HasOriginInInterior K) : ConvexBody (E n) where
  carrier := { y : E n | ∀ x ∈ K, ⟪x, y⟫ ≤ 1 }
  convex' := by
    intro y₁ hy₁ y₂ hy₂ s t hs ht hst x hx
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    calc s * ⟪x, y₁⟫ + t * ⟪x, y₂⟫ ≤ s * 1 + t * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left (hy₁ x hx) hs)
            (mul_le_mul_of_nonneg_left (hy₂ x hx) ht)
      _ = 1 := by linarith
  isCompact' := by
    obtain ⟨a, _, ha, hbounds⟩ := exists_bounds_supportOnSphere hK
    have hclosed : IsClosed { y : E n | ∀ x ∈ K, ⟪x, y⟫ ≤ 1 } := by
      have : { y : E n | ∀ x ∈ K, ⟪x, y⟫ ≤ 1 } = ⋂ x ∈ (K : Set (E n)), { y : E n | ⟪x, y⟫ ≤ 1 } := by
        ext y; simp
      rw [this]
      refine isClosed_biInter fun x _ =>
        isClosed_le (Continuous.inner (𝕜 := ℝ) continuous_const continuous_id) continuous_const
    have hsub : { y : E n | ∀ x ∈ K, ⟪x, y⟫ ≤ 1 } ⊆ Metric.closedBall (0 : E n) a⁻¹ := by
      intro y hy
      rw [Metric.mem_closedBall, dist_zero_right]
      by_cases hy0 : y = 0
      · simp [hy0, inv_nonneg.mpr ha.le]
      · have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
        have hball : Metric.closedBall (0 : E n) a ⊆ (K : Set (E n)) :=
          (closedBall_subset_iff_le_supportOnSphere ha.le).mpr fun u => (hbounds u).1
        let x : E n := (a * ‖y‖⁻¹) • y
        have hxK : x ∈ K := hball (by
          rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
            abs_of_pos (mul_pos ha (inv_pos.mpr hypos)), mul_assoc, inv_mul_cancel₀ hypos.ne',
            mul_one])
        have hle := hy x hxK
        simp only [x, real_inner_smul_left, real_inner_self_eq_norm_sq, sq] at hle
        have hprod : a * ‖y‖ ≤ 1 := by
          have : a * ‖y‖⁻¹ * (‖y‖ * ‖y‖) = a * ‖y‖ := by field_simp [hypos.ne']
          linarith
        rw [← one_div, le_div_iff₀ ha]
        linarith
    exact (isCompact_closedBall (0 : E n) a⁻¹).of_isClosed_subset hclosed hsub
  nonempty' := ⟨0, fun x _ => by simp⟩

@[simp]
theorem mem_polarBody {n : ℕ} {K : ConvexBody (E n)} {hK : HasOriginInInterior K} {y : E n} :
    y ∈ polarBody K hK ↔ ∀ x ∈ K, ⟪x, y⟫ ≤ 1 := Iff.rfl

theorem mem_polarBody_iff_supportFn_le_one {n : ℕ} {K : ConvexBody (E n)}
    {hK : HasOriginInInterior K} {y : E n} :
    y ∈ polarBody K hK ↔ supportFn K y ≤ 1 := by
  rw [mem_polarBody, supportFn_le_iff]

theorem hasOriginInInterior_polarBody {n : ℕ} {K : ConvexBody (E n)}
    (hK : HasOriginInInterior K) :
    HasOriginInInterior (polarBody K hK) := by
  obtain ⟨C, hCpos, hCbdd⟩ := K.isBounded.exists_pos_norm_le
  refine hasOriginInInterior_of_closedBall_subset (inv_pos.mpr hCpos) fun y hy x hx => ?_
  rw [Metric.mem_closedBall, dist_zero_right] at hy
  calc ⟪x, y⟫ ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
    _ ≤ C * C⁻¹ := mul_le_mul (hCbdd x hx) hy (norm_nonneg y) hCpos.le
    _ = 1 := mul_inv_cancel₀ hCpos.ne'

/-- **Polar volume formula**: for `n > 0` and `K ∈ 𝒦_o`,
`V(K°) = (1/n) ∫_{𝕊ⁿ⁻¹} h_K(u)^{-n} dσ(u)`. -/
theorem vol_polarBody {n : ℕ} (hn : 0 < n) {K : ConvexBody (E n)}
    (hK : HasOriginInInterior K) :
    vol (polarBody K hK) =
      (1 / (n : ℝ)) * ∫ u : Sphere n, (supportOnSphere K u) ^ (-(n : ℝ)) ∂(sphereMeasure n) := by
  have : Nontrivial (E n) := nontrivial_E_of_pos hn
  have hdim : Module.finrank ℝ (E n) = n := finrank_euclideanSpace_fin
  let P := polarBody K hK
  let e := homeomorphUnitSphereProd (E n)
  let S : Set (Sphere n × Set.Ioi (0 : ℝ)) :=
    { p | p.2.1 ≤ (supportOnSphere K p.1)⁻¹ }
  have hS_meas : MeasurableSet S := by
    refine IsClosed.measurableSet ?_
    exact isClosed_le (continuous_subtypeVal.comp continuous_snd)
      ((continuous_supportOnSphere K).comp continuous_fst |>.inv₀
        fun p => (supportOnSphere_pos_of_hasOriginInInterior hK p.1).ne')
  have hpre : (Subtype.val : ({(0 : E n)}ᶜ : Set (E n)) → E n) ⁻¹' (P : Set (E n)) = e ⁻¹' S := by
    ext ⟨y, hy⟩
    simp only [Set.mem_preimage, SetLike.mem_coe, S, Set.mem_ofPred_eq, e]
    change y ∈ polarBody K hK ↔ _
    rw [mem_polarBody_iff_supportFn_le_one]
    have hy0 : y ≠ 0 := by simpa using hy
    have hynorm : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    have hpos : 0 < supportOnSphere K (homeomorphUnitSphereProd (E n) ⟨y, hy⟩).1 :=
      supportOnSphere_pos_of_hasOriginInInterior hK _
    have hy_eq : y = ‖y‖ • ((homeomorphUnitSphereProd (E n) ⟨y, hy⟩).1 : E n) := by
      simp [homeomorphUnitSphereProd, smul_smul, mul_inv_cancel₀ hynorm.ne']
    have hsup : supportFn K y = ‖y‖ * supportOnSphere K (homeomorphUnitSphereProd (E n) ⟨y, hy⟩).1 := by
      conv_lhs => rw [hy_eq]
      exact supportFn_smul_vec K hynorm.le _
    rw [hsup, homeomorphUnitSphereProd_apply_snd_coe, ← one_div, le_div_iff₀ hpos]
  have hmeas_eq : (volume : Measure (E n)) (P : Set (E n)) =
      ((sphereMeasure n).prod (Measure.volumeIoiPow (n - 1))) S := by
    have hmp := Measure.measurePreserving_homeomorphUnitSphereProd (volume : Measure (E n))
    rw [hdim] at hmp
    have h1 := hmp.measure_preimage hS_meas.nullMeasurableSet
    rw [← hpre, comap_subtypeVal_apply (measurableSet_singleton (0 : E n)).compl] at h1
    have h2 : Subtype.val '' ((Subtype.val : ({(0 : E n)}ᶜ : Set (E n)) → E n) ⁻¹' (P : Set (E n))) =
        (P : Set (E n)) \ {0} := by
      ext z; simp [and_comm]
    rw [h2, measure_sdiff_null (measure_singleton (0 : E n))] at h1
    exact h1
  have hprod : ((sphereMeasure n).prod (Measure.volumeIoiPow (n - 1))) S =
      ∫⁻ u : Sphere n, ENNReal.ofReal ((1 / (n : ℝ)) * (supportOnSphere K u) ^ (-(n : ℝ)))
        ∂(sphereMeasure n) := by
    rw [Measure.prod_apply hS_meas]
    refine lintegral_congr fun u => ?_
    let r : Set.Ioi (0 : ℝ) := ⟨(supportOnSphere K u)⁻¹,
      inv_pos.mpr (supportOnSphere_pos_of_hasOriginInInterior hK u)⟩
    have hsec : Prod.mk u ⁻¹' S = Set.Iic r := by
      ext t; rfl
    rw [hsec]
    have hIic : Set.Iic r = Set.Iio r ∪ {r} := Set.Iio_union_right.symm
    have hsing : Measure.volumeIoiPow (n - 1) ({r} : Set (Set.Ioi (0 : ℝ))) = 0 := by
      rw [Measure.volumeIoiPow, withDensity_apply _ (measurableSet_singleton r)]
      have h0 : (Measure.comap (Subtype.val : Set.Ioi (0 : ℝ) → ℝ) volume) ({r} : Set (Set.Ioi (0 : ℝ))) = 0 := by
        rw [comap_subtypeVal_apply measurableSet_Ioi, Set.image_singleton, measure_singleton]
      rw [Measure.restrict_eq_zero.mpr h0, lintegral_zero_measure]
    have hIic_eq : Measure.volumeIoiPow (n - 1) (Set.Iic r) = Measure.volumeIoiPow (n - 1) (Set.Iio r) := by
      rw [hIic]
      exact le_antisymm ((measure_union_le _ _).trans_eq (by rw [hsing, add_zero]))
        (measure_mono Set.subset_union_left)
    rw [hIic_eq, Measure.volumeIoiPow_apply_Iio, Nat.sub_add_cancel hn]
    congr 1
    have hpos : 0 < supportOnSphere K u := supportOnSphere_pos_of_hasOriginInInterior hK u
    have hn1 : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
      rw [Nat.cast_sub hn]; push_cast; ring
    rw [show r.1 = (supportOnSphere K u)⁻¹ from rfl, inv_pow,
      Real.rpow_neg hpos.le, Real.rpow_natCast, hn1]
    ring
  rw [vol, measureReal_def, hmeas_eq, hprod]
  have : CompactSpace (Sphere n) := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have hcont : Continuous (fun u : Sphere n => (1 / (n : ℝ)) * (supportOnSphere K u) ^ (-(n : ℝ))) :=
    continuous_const.mul ((continuous_supportOnSphere K).rpow_const fun u =>
      Or.inl (supportOnSphere_pos_of_hasOriginInInterior hK u).ne')
  have hint : Integrable (fun u : Sphere n => (1 / (n : ℝ)) * (supportOnSphere K u) ^ (-(n : ℝ)))
      (sphereMeasure n) := hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun u => mul_nonneg (by positivity)
      (Real.rpow_nonneg (supportOnSphere_pos_of_hasOriginInInterior hK u).le _)),
    ENNReal.toReal_ofReal (integral_nonneg fun u => mul_nonneg (by positivity)
      (Real.rpow_nonneg (supportOnSphere_pos_of_hasOriginInInterior hK u).le _)),
    integral_const_mul]

/-! ### Antipodal invariance and centroid integral condition (3.2) -/

/-- Antipodal map `u ↦ -u` on the unit sphere `𝕊ⁿ⁻¹`. -/
def antipode (n : ℕ) : Sphere n ≃ₜ Sphere n where
  toFun u := ⟨-u.1, by simp⟩
  invFun u := ⟨-u.1, by simp⟩
  left_inv u := by ext; simp
  right_inv u := by ext; simp
  continuous_toFun := continuous_subtypeVal.neg.subtype_mk _
  continuous_invFun := continuous_subtypeVal.neg.subtype_mk _

/-- Spherical Lebesgue measure `σ` is invariant under the antipodal map `u ↦ -u`. -/
theorem measurePreserving_antipode (n : ℕ) :
    MeasurePreserving (antipode n) (sphereMeasure n) (sphereMeasure n) := by
  refine ⟨(antipode n).continuous.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (antipode n).continuous.measurable hs, sphereMeasure,
    Measure.toSphere_apply' _ ((antipode n).continuous.measurable hs),
    Measure.toSphere_apply' _ hs]
  congr 1
  have hset : Set.Ioo (0 : ℝ) 1 • (Subtype.val '' (antipode n ⁻¹' s)) =
      (-1 : ℝ) • (Set.Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
    ext x
    simp only [Set.mem_smul_set, Set.mem_image, Set.mem_preimage, Set.mem_smul]
    constructor
    · rintro ⟨t, ht, _, ⟨u, hu, rfl⟩, rfl⟩
      refine ⟨-(t • u.1), ⟨t, ht, -u.1, ⟨antipode n u, hu, rfl⟩, by simp [smul_neg]⟩, by simp⟩
    · rintro ⟨_, ⟨t, ht, _, ⟨u, hu, rfl⟩, rfl⟩, rfl⟩
      refine ⟨t, ht, -u.1, ⟨antipode n u, ?_, rfl⟩, by simp [smul_neg]⟩
      simpa [antipode] using hu
  rw [hset, Measure.addHaar_smul, abs_pow, abs_neg, abs_one, one_pow, ENNReal.ofReal_one, one_mul]

/-- The centroid / integral normalization condition (3.2):
`∫_{𝕊ⁿ⁻¹} (φ(u) h_K(u)^{1-p})^{-1} u dσ(u) = 0`. -/
def SatisfiesCentroidCond {n : ℕ} (p : ℝ) (φ : Sphere n → ℝ) (K : ConvexBody (E n)) : Prop :=
  ∫ u : Sphere n, (φ u * (supportOnSphere K u) ^ (1 - p))⁻¹ • u.1 ∂(sphereMeasure n) = 0

/-- If `φ` is even and `K ∈ 𝒦_e`, then `K` automatically satisfies the integral condition (3.2). -/
theorem satisfiesCentroidCond_of_even_symmetric {n : ℕ} (p : ℝ) {φ : Sphere n → ℝ}
    (hφ_even : ∀ u : Sphere n, φ (antipode n u) = φ u)
    {K : ConvexBody (E n)} (hK_sym : IsOriginSymmetric K) :
    SatisfiesCentroidCond p φ K := by
  let g : Sphere n → E n := fun u => (φ u * (supportOnSphere K u) ^ (1 - p))⁻¹ • u.1
  have hodd : ∀ u : Sphere n, g (antipode n u) = -g u := by
    intro u
    simp only [g, hφ_even u]
    have hh : supportOnSphere K (antipode n u) = supportOnSphere K u :=
      supportFn_neg_of_symmetric hK_sym u.1
    rw [hh]
    change _ • (-u.1) = -(_ • u.1)
    rw [smul_neg]
  have heq : ∫ u : Sphere n, g u ∂(sphereMeasure n) =
      ∫ u : Sphere n, g (antipode n u) ∂(sphereMeasure n) :=
    ((measurePreserving_antipode n).integral_comp (antipode n).measurableEmbedding g).symm
  have hneg : ∫ u : Sphere n, g (antipode n u) ∂(sphereMeasure n) =
      -(∫ u : Sphere n, g u ∂(sphereMeasure n)) := by
    simp_rw [hodd, integral_neg]
  have h2 : (2 : ℝ) • (∫ u : Sphere n, g u ∂(sphereMeasure n)) = 0 := by
    rw [two_smul]
    have : ∫ u : Sphere n, g u ∂(sphereMeasure n) = -(∫ u : Sphere n, g u ∂(sphereMeasure n)) :=
      heq.trans hneg
    nth_rw 2 [this]
    exact add_neg_cancel _
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

/-- **Uniqueness of the translation satisfying (3.2)** for every `p ≠ 1`:
if both `K ∈ 𝒦_o` and `K + x₀ ∈ 𝒦_o` satisfy `∫ (φ h^{1-p})^{-1} u dσ = 0`, then `x₀ = 0`. -/
theorem unique_translation_integral_zero {n : ℕ} {p : ℝ} (hp : p ≠ 1)
    {φ : Sphere n → ℝ} (hφ_cont : Continuous φ) (hφ_pos : ∀ u, 0 < φ u)
    {K : ConvexBody (E n)} (hK : HasOriginInInterior K)
    {x₀ : E n} (hKx : HasOriginInInterior (translate K x₀))
    (hc1 : SatisfiesCentroidCond p φ K)
    (hc2 : SatisfiesCentroidCond p φ (translate K x₀)) :
    x₀ = 0 := by
  by_contra hx₀
  have : CompactSpace (Sphere n) := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  let g₁ : Sphere n → E n := fun u => (φ u * (supportOnSphere K u) ^ (1 - p))⁻¹ • u.1
  let g₂ : Sphere n → E n :=
    fun u => (φ u * (supportOnSphere (translate K x₀) u) ^ (1 - p))⁻¹ • u.1
  have hg₁_cont : Continuous g₁ :=
    ((hφ_cont.mul ((continuous_supportOnSphere K).rpow_const fun u =>
      Or.inl (supportOnSphere_pos_of_hasOriginInInterior hK u).ne')).inv₀ fun u =>
        mul_ne_zero (hφ_pos u).ne'
          (Real.rpow_pos_of_pos (supportOnSphere_pos_of_hasOriginInInterior hK u) _).ne').smul
      (continuous_subtypeVal : Continuous fun u : Sphere n => u.1)
  have hg₂_cont : Continuous g₂ :=
    ((hφ_cont.mul ((continuous_supportOnSphere (translate K x₀)).rpow_const fun u =>
      Or.inl (supportOnSphere_pos_of_hasOriginInInterior hKx u).ne')).inv₀ fun u =>
        mul_ne_zero (hφ_pos u).ne'
          (Real.rpow_pos_of_pos (supportOnSphere_pos_of_hasOriginInInterior hKx u) _).ne').smul
      (continuous_subtypeVal : Continuous fun u : Sphere n => u.1)
  have hg₁_int : Integrable g₁ (sphereMeasure n) :=
    hg₁_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hg₂_int : Integrable g₂ (sphereMeasure n) :=
    hg₂_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let Lx : E n →L[ℝ] ℝ := innerSL ℝ x₀
  have hI1 : ∫ u : Sphere n, ⟪x₀, g₁ u⟫ ∂(sphereMeasure n) = 0 := by
    change ∫ u : Sphere n, Lx (g₁ u) ∂(sphereMeasure n) = 0
    rw [ContinuousLinearMap.integral_comp_comm Lx hg₁_int]
    change ⟪x₀, ∫ u : Sphere n, g₁ u ∂(sphereMeasure n)⟫ = 0
    rw [hc1, inner_zero_right]
  have hI2 : ∫ u : Sphere n, ⟪x₀, g₂ u⟫ ∂(sphereMeasure n) = 0 := by
    change ∫ u : Sphere n, Lx (g₂ u) ∂(sphereMeasure n) = 0
    rw [ContinuousLinearMap.integral_comp_comm Lx hg₂_int]
    change ⟪x₀, ∫ u : Sphere n, g₂ u ∂(sphereMeasure n)⟫ = 0
    rw [hc2, inner_zero_right]
  let F : Sphere n → ℝ := fun u => ⟪x₀, g₁ u⟫ - ⟪x₀, g₂ u⟫
  have hF_zero : ∫ u : Sphere n, F u ∂(sphereMeasure n) = 0 := by
    have h1 : Integrable (fun u => ⟪x₀, g₁ u⟫) (sphereMeasure n) := Lx.integrable_comp hg₁_int
    have h2 : Integrable (fun u => ⟪x₀, g₂ u⟫) (sphereMeasure n) := Lx.integrable_comp hg₂_int
    rw [integral_sub h1 h2, hI1, hI2, sub_self]
  have hF_eq : ∀ u : Sphere n, F u =
      (φ u)⁻¹ * (⟪x₀, u.1⟫ * ((supportOnSphere K u) ^ (p - 1) -
        (supportOnSphere K u + ⟪x₀, u.1⟫) ^ (p - 1))) := by
    intro u
    have htr : supportOnSphere (translate K x₀) u = supportOnSphere K u + ⟪x₀, u.1⟫ :=
      supportFn_translate K x₀ u.1
    have h1 : 0 < supportOnSphere K u := supportOnSphere_pos_of_hasOriginInInterior hK u
    have h2 : 0 < supportOnSphere K u + ⟪x₀, u.1⟫ := by
      rw [← htr]; exact supportOnSphere_pos_of_hasOriginInInterior hKx u
    simp only [F, g₁, g₂, real_inner_smul_right, htr, mul_inv]
    rw [← Real.rpow_neg h1.le, ← Real.rpow_neg h2.le]
    have hexp : -(1 - p) = p - 1 := by ring
    rw [hexp]
    ring
  have hF_cont : Continuous F :=
    (Lx.continuous.comp hg₁_cont).sub (Lx.continuous.comp hg₂_cont)
  have hx₀_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀
  let u₀ : Sphere n := ⟨‖x₀‖⁻¹ • x₀, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hx₀_pos), inv_mul_cancel₀ hx₀_pos.ne']⟩
  have hu₀_inner : ⟪x₀, u₀.1⟫ = ‖x₀‖ := by
    simp only [u₀, real_inner_smul_right, real_inner_self_eq_norm_sq, sq]
    field_simp [hx₀_pos.ne']
  -- Helper: a continuous nonnegative function with a positive value has strictly positive integral.
  have hpos_int : ∀ (H : Sphere n → ℝ), Continuous H → (∀ u, 0 ≤ H u) → 0 < H u₀ →
      0 < ∫ u : Sphere n, H u ∂(sphereMeasure n) := by
    intro H hHc hHnn hHu₀
    let U : Set (Sphere n) := { u | H u₀ / 2 < H u }
    have hUo : IsOpen U := isOpen_lt continuous_const hHc
    have hUne : U.Nonempty := ⟨u₀, half_lt_self hHu₀⟩
    have hUpos : 0 < (sphereMeasure n).real U := by
      rw [measureReal_def]
      exact ENNReal.toReal_pos (hUo.measure_ne_zero (sphereMeasure n) hUne) (measure_ne_top _ _)
    have hHint : Integrable H (sphereMeasure n) :=
      hHc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hle1 : (H u₀ / 2) * (sphereMeasure n).real U ≤ ∫ u in U, H u ∂(sphereMeasure n) := by
      have hconst : (H u₀ / 2) * (sphereMeasure n).real U =
          ∫ _ in U, (H u₀ / 2) ∂(sphereMeasure n) := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
      rw [hconst]
      refine setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ _))
        hHint.integrableOn hUo.measurableSet fun u hu => (le_of_lt hu)
    have hle2 : ∫ u in U, H u ∂(sphereMeasure n) ≤ ∫ u, H u ∂(sphereMeasure n) :=
      setIntegral_le_integral hHint (Eventually.of_forall hHnn)
    exact (mul_pos (half_pos hHu₀) hUpos).trans_le (hle1.trans hle2)
  rcases lt_or_gt_of_ne hp with hlt | hgt
  · -- Case p < 1: p - 1 < 0, so F ≥ 0 and F u₀ > 0.
    have hFnn : ∀ u : Sphere n, 0 ≤ F u := by
      intro u
      rw [hF_eq u]
      refine mul_nonneg (inv_nonneg.mpr (hφ_pos u).le) ?_
      have h1 : 0 < supportOnSphere K u := supportOnSphere_pos_of_hasOriginInInterior hK u
      have h2 : 0 < supportOnSphere K u + ⟪x₀, u.1⟫ := by
        change 0 < supportFn K u.1 + ⟪x₀, u.1⟫
        rw [← supportFn_translate K x₀ u.1]
        exact supportOnSphere_pos_of_hasOriginInInterior hKx u
      rcases le_total 0 ⟪x₀, u.1⟫ with hge | hle
      · refine mul_nonneg hge (sub_nonneg.mpr ?_)
        exact Real.rpow_le_rpow_of_nonpos h1 (by linarith) (by linarith)
      · refine mul_nonneg_of_nonpos_of_nonpos hle (sub_nonpos.mpr ?_)
        exact Real.rpow_le_rpow_of_nonpos h2 (by linarith) (by linarith)
    have hFu₀ : 0 < F u₀ := by
      rw [hF_eq u₀, hu₀_inner]
      have h1 : 0 < supportOnSphere K u₀ := supportOnSphere_pos_of_hasOriginInInterior hK u₀
      refine mul_pos (inv_pos.mpr (hφ_pos u₀)) (mul_pos hx₀_pos (sub_pos.mpr ?_))
      exact Real.rpow_lt_rpow_of_neg h1 (by linarith) (by linarith)
    exact (hpos_int F hF_cont hFnn hFu₀).ne' hF_zero
  · -- Case p > 1: p - 1 > 0, so -F ≥ 0 and (-F) u₀ > 0.
    have hFnn : ∀ u : Sphere n, 0 ≤ -F u := by
      intro u
      rw [hF_eq u]
      have : -((φ u)⁻¹ * (⟪x₀, u.1⟫ * ((supportOnSphere K u) ^ (p - 1) -
          (supportOnSphere K u + ⟪x₀, u.1⟫) ^ (p - 1)))) =
          (φ u)⁻¹ * (⟪x₀, u.1⟫ * ((supportOnSphere K u + ⟪x₀, u.1⟫) ^ (p - 1) -
            (supportOnSphere K u) ^ (p - 1))) := by ring
      rw [this]
      refine mul_nonneg (inv_nonneg.mpr (hφ_pos u).le) ?_
      have h1 : 0 < supportOnSphere K u := supportOnSphere_pos_of_hasOriginInInterior hK u
      have h2 : 0 < supportOnSphere K u + ⟪x₀, u.1⟫ := by
        change 0 < supportFn K u.1 + ⟪x₀, u.1⟫
        rw [← supportFn_translate K x₀ u.1]
        exact supportOnSphere_pos_of_hasOriginInInterior hKx u
      rcases le_total 0 ⟪x₀, u.1⟫ with hge | hle
      · refine mul_nonneg hge (sub_nonneg.mpr ?_)
        exact Real.rpow_le_rpow h1.le (by linarith) (by linarith)
      · refine mul_nonneg_of_nonpos_of_nonpos hle (sub_nonpos.mpr ?_)
        exact Real.rpow_le_rpow h2.le (by linarith) (by linarith)
    have hFu₀ : 0 < -F u₀ := by
      rw [hF_eq u₀, hu₀_inner]
      have : -((φ u₀)⁻¹ * (‖x₀‖ * ((supportOnSphere K u₀) ^ (p - 1) -
          (supportOnSphere K u₀ + ‖x₀‖) ^ (p - 1)))) =
          (φ u₀)⁻¹ * (‖x₀‖ * ((supportOnSphere K u₀ + ‖x₀‖) ^ (p - 1) -
            (supportOnSphere K u₀) ^ (p - 1))) := by ring
      rw [this]
      have h1 : 0 < supportOnSphere K u₀ := supportOnSphere_pos_of_hasOriginInInterior hK u₀
      refine mul_pos (inv_pos.mpr (hφ_pos u₀)) (mul_pos hx₀_pos (sub_pos.mpr ?_))
      exact Real.rpow_lt_rpow h1.le (by linarith) (by linarith)
    have hneg_zero : ∫ u : Sphere n, (-F u) ∂(sphereMeasure n) = 0 := by
      rw [integral_neg, hF_zero, neg_zero]
    exact (hpos_int (fun u => -F u) hF_cont.neg hFnn hFu₀).ne' hneg_zero

/-- The integral condition (3.2) is preserved under Hausdorff limits in `𝒦_o`. -/
theorem satisfiesCentroidCond_of_tendsto {n : ℕ} (p : ℝ)
    {φ : Sphere n → ℝ} (hφ_cont : Continuous φ) (hφ_pos : ∀ u, 0 < φ u)
    {K : ℕ → ConvexBody (E n)} {L : ConvexBody (E n)}
    (hL : HasOriginInInterior L)
    (hlim : Tendsto K atTop (𝓝 L))
    (hcond : ∀ i, SatisfiesCentroidCond p φ (K i)) :
    SatisfiesCentroidCond p φ L := by
  have : CompactSpace (Sphere n) := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  obtain ⟨a, b, ha, hLbounds⟩ := exists_bounds_supportOnSphere hL
  obtain ⟨N₀, hN₀⟩ := tendsto_iff_uniform_supportOnSphere.mp hlim (a / 2) (half_pos ha)
  -- Uniform lower bound on φ on the compact sphere.
  by_cases hne : (Set.univ : Set (Sphere n)).Nonempty
  · obtain ⟨u_min, _, hu_min⟩ := isCompact_univ.exists_isMinOn hne hφ_cont.continuousOn
    let m : ℝ := φ u_min
    have hm : 0 < m := hφ_pos u_min
    have hφ_ge : ∀ u : Sphere n, m ≤ φ u := fun u => hu_min (Set.mem_univ u)
    let f : ℕ → Sphere n → E n :=
      fun i u => (φ u * (supportOnSphere (K (i + N₀)) u) ^ (1 - p))⁻¹ • u.1
    let flim : Sphere n → E n :=
      fun u => (φ u * (supportOnSphere L u) ^ (1 - p))⁻¹ • u.1
    have hbound_K : ∀ i (u : Sphere n),
        a / 2 ≤ supportOnSphere (K (i + N₀)) u ∧ supportOnSphere (K (i + N₀)) u ≤ b + a / 2 := by
      intro i u
      have hd := abs_lt.mp (hN₀ (i + N₀) (Nat.le_add_left N₀ i) u)
      exact ⟨by linarith [(hLbounds u).1], by linarith [(hLbounds u).2]⟩
    -- Uniform dominating constant for `‖f i u‖`.
    let C : ℝ := m⁻¹ * max ((a / 2) ^ (p - 1)) ((b + a / 2) ^ (p - 1))
    have hdom : ∀ i (u : Sphere n), ‖f i u‖ ≤ C := by
      intro i u
      have hu1 : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
      have hpos : 0 < supportOnSphere (K (i + N₀)) u := (half_pos ha).trans_le (hbound_K i u).1
      rw [norm_smul, hu1, mul_one, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (mul_pos (hφ_pos u) (Real.rpow_pos_of_pos hpos _))),
        mul_inv, ← Real.rpow_neg hpos.le, show -(1 - p) = p - 1 by ring]
      refine mul_le_mul (inv_anti₀ hm (hφ_ge u)) ?_ (Real.rpow_nonneg hpos.le _) (inv_nonneg.mpr hm.le)
      rcases le_or_gt 0 (p - 1) with hp0 | hp0
      · exact (Real.rpow_le_rpow hpos.le (hbound_K i u).2 hp0).trans (le_max_right _ _)
      · exact (Real.rpow_le_rpow_of_nonpos (half_pos ha) (hbound_K i u).1 hp0.le).trans
          (le_max_left _ _)
    have hpt : ∀ u : Sphere n, Tendsto (fun i => f i u) atTop (𝓝 (flim u)) := by
      intro u
      have hh : Tendsto (fun i => supportOnSphere (K (i + N₀)) u) atTop (𝓝 (supportOnSphere L u)) := by
        rw [Metric.tendsto_atTop] at hlim ⊢
        intro ε hε
        obtain ⟨N, hN⟩ := hlim ε hε
        exact ⟨N, fun i hi => by
          rw [Real.dist_eq]
          exact (abs_supportOnSphere_sub_le_dist _ _ u).trans_lt (hN (i + N₀) (le_trans hi (Nat.le_add_right i N₀)))⟩
      have hpow : Tendsto (fun i => (supportOnSphere (K (i + N₀)) u) ^ (1 - p)) atTop
          (𝓝 ((supportOnSphere L u) ^ (1 - p))) :=
        (Real.continuousAt_rpow_const _ _ (Or.inl (supportOnSphere_pos_of_hasOriginInInterior hL u).ne')).tendsto.comp hh
      have hinv : Tendsto (fun i => (φ u * (supportOnSphere (K (i + N₀)) u) ^ (1 - p))⁻¹) atTop
          (𝓝 ((φ u * (supportOnSphere L u) ^ (1 - p))⁻¹)) :=
        (tendsto_const_nhds.mul hpow).inv₀
          (mul_ne_zero (hφ_pos u).ne'
            (Real.rpow_pos_of_pos (supportOnSphere_pos_of_hasOriginInInterior hL u) _).ne')
      exact hinv.smul tendsto_const_nhds
    have hmeas : ∀ i, AEStronglyMeasurable (f i) (sphereMeasure n) := by
      intro i
      exact (((hφ_cont.mul ((continuous_supportOnSphere (K (i + N₀))).rpow_const fun u =>
        Or.inl ((half_pos ha).trans_le (hbound_K i u).1).ne')).inv₀ fun u =>
          mul_ne_zero (hφ_pos u).ne'
            (Real.rpow_pos_of_pos ((half_pos ha).trans_le (hbound_K i u).1) _).ne').smul
        (continuous_subtypeVal : Continuous fun u : Sphere n => u.1)).aestronglyMeasurable
    have htend := tendsto_integral_of_dominated_convergence (fun _ => C) hmeas
      (integrable_const C) (fun i => Eventually.of_forall (hdom i)) (Eventually.of_forall hpt)
    have hzero : (fun i => ∫ u : Sphere n, f i u ∂(sphereMeasure n)) = fun _ => 0 := by
      funext i; exact hcond (i + N₀)
    rw [hzero] at htend
    exact tendsto_nhds_unique htend tendsto_const_nhds
  · -- Empty sphere (n = 0): integral over empty space is 0.
    rw [Set.not_nonempty_iff_eq_empty] at hne
    have : IsEmpty (Sphere n) := ⟨fun u => by
      have : u ∈ (∅ : Set (Sphere n)) := hne ▸ Set.mem_univ u
      exact this⟩
    rw [SatisfiesCentroidCond, Measure.eq_zero_of_isEmpty (sphereMeasure n), integral_zero_measure]

/-! ### Topological full-sequence convergence criterion -/

/-- If every subsequence of `x : ℕ → X` has a further subsequence converging to `L`,
then the full sequence `x` converges to `L`. -/
theorem tendsto_of_subseq_tendsto_eq {X : Type*} [PseudoMetricSpace X]
    {x : ℕ → X} {L : X}
    (h : ∀ φ : ℕ → ℕ, StrictMono φ →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (x ∘ φ ∘ ψ) atTop (𝓝 L)) :
    Tendsto x atTop (𝓝 L) := by
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  -- Build a strictly increasing subsequence staying at distance ≥ ε from L.
  have hstep : ∀ k : ℕ, ∃ m ≥ k, ε ≤ dist (x m) L := hfreq
  let φ : ℕ → ℕ := Nat.rec (Classical.choose (hstep 0))
    (fun _ prev => Classical.choose (hstep (prev + 1)))
  have hφ_mono : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun k => ?_
    exact Nat.lt_of_succ_le (Classical.choose_spec (hstep (φ k + 1))).1
  have hφ_dist : ∀ k, ε ≤ dist (x (φ k)) L := by
    intro k
    cases k with
    | zero => exact (Classical.choose_spec (hstep 0)).2
    | succ k => exact (Classical.choose_spec (hstep (φ k + 1))).2
  obtain ⟨ψ, _, hlim⟩ := h φ hφ_mono
  rw [Metric.tendsto_atTop] at hlim
  obtain ⟨N, hN⟩ := hlim ε hε
  exact (hN N le_rfl).not_ge (hφ_dist (ψ N))

end

end CurvatureImageIterations

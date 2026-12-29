module
public import UnifiedFlow.BoundsPolar

@[expose] public section
noncomputable section

open Set Filter Topology MeasureTheory Metric
open scoped RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow
open RadiiFlow.Entropy

namespace UnifiedFlow
namespace Bounds

variable {n : ℕ} {p a b : ℝ} {K : ConvexBody (Ambient n)} {s φ : Profile n}

/-- The equator perpendicular to any fixed direction is null. -/
theorem ae_inner_ne (v : Sphere n) : ∀ᵐ u : Sphere n ∂dω n, ⟪v.val,u.val⟫ ≠ 0 := by
  let L := (ℝ ∙ v.val)ᗮ
  have hL : L ≠ ⊤ := by
    intro he
    have hh : v.val ∈ L := by rw [he]; exact Submodule.mem_top
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right,real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere,one_pow] at hh
    exact one_ne_zero hh
  rw [ae_iff]
  change (volume : Measure (Ambient n)).toSphere {u | ¬ ⟪v.val,u.val⟫ ≠ 0} = 0
  simp only [not_not]
  rw [Measure.toSphere_apply' _ (isClosed_eq (continuous_const.inner continuous_subtypeVal)
    continuous_const).measurableSet]
  apply mul_eq_zero_of_right
  apply measure_mono_null _ (Measure.addHaar_submodule _ L hL)
  rintro _ ⟨r,_,_,⟨u,hu,rfl⟩,rfl⟩
  exact L.smul_mem r (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hu)

private def strip (p δ R : ℝ) (v u : Sphere n) := ((δ + R * |⟪v.val,u.val⟫|) / 2) ^ p

private theorem strip_cont {δ R : ℝ} (hd : 0 < δ) (hr : 0 ≤ R) (v : Sphere n) :
    Continuous (strip p δ R v) := by
  have h : Continuous (fun u : Sphere n => (δ + R * |⟪v.val,u.val⟫|) / 2) :=
    (continuous_const.add
      (continuous_const.mul (continuous_const.inner continuous_subtypeVal).abs)).div_const _
  exact h.rpow_const (fun _ => Or.inl (by positivity))

private theorem strip_small {δ : ℝ} (n : ℕ) (hd : 0 < δ) (hp : p < 0) (ha : 0 < a) :
    ∃ R : ℝ, 0 < R ∧ ∀ v : Sphere n, (∫ u, strip p δ R v u ∂dω n) < a := by
  obtain ⟨v⟩ := directions_nonempty n
  have hm : Tendsto (fun m : ℕ => ∫ u, strip p δ m v u ∂dω n) atTop (𝓝 0) := by
    have hlim : ∀ᵐ u ∂dω n, Tendsto (fun m : ℕ => strip p δ m v u) atTop (𝓝 0) := by
      filter_upwards [ae_inner_ne v] with u hu
      have hh := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const (abs_pos.mpr hu)
      have hdv := (tendsto_atTop_add_const_left _ δ hh).atTop_div_const (by norm_num : (0:ℝ) < 2)
      simpa only [neg_neg,strip,Function.comp_def] using
        (tendsto_rpow_neg_atTop (neg_pos.mpr hp)).comp hdv
    have hdct := tendsto_integral_of_dominated_convergence (μ := dω n)
      (F := fun m : ℕ => strip p δ m v) (f := fun _ => 0)
      (fun _ => (δ / 2) ^ p)
      (fun m => (strip_cont hd (Nat.cast_nonneg _) v).aestronglyMeasurable)
      (integrable_const _) (by
        intro m
        filter_upwards with u
        unfold strip
        rw [Real.norm_of_nonneg (by positivity)]
        exact Real.rpow_le_rpow_of_nonpos (by positivity)
          (by gcongr; exact le_add_of_nonneg_right (by positivity)) hp.le) hlim
    simpa using hdct
  obtain ⟨m,hm₁,hm₂⟩ := ((hm.eventually (gt_mem_nhds ha)).and (eventually_gt_atTop 0)).exists
  refine ⟨m,Nat.cast_pos.mpr hm₂,fun w => ?_⟩
  let R := (ℝ ∙ (v.val - w.val))ᗮ.reflection
  have he : R v.val = w.val := Submodule.reflection_sub (by simp [norm_eq_of_mem_sphere])
  rw [← (Newton.sphereIso_preserving R).integral_comp
    (Newton.sphereIso R).measurableEmbedding (strip p δ m w)]
  have heq : (fun u => strip p δ m w (Newton.sphereIso R u)) = strip p δ m v := by
    funext u
    change ((δ + (m:ℝ) * |⟪w.val,R u.val⟫|) / 2) ^ p = _
    rw [← he, R.inner_map_map]
    rfl
  rw [heq]
  exact hm₁

theorem width_pos (hs : ∀ u, 0 < s u) (u : Sphere n) : 0 < Support.width s u :=
  add_pos (hs _) (hs _)

theorem width_cont (hs : Continuous s) : Continuous (Support.width s) :=
  hs.add (hs.comp continuous_neg)

/-- Diameter bound in the negative range. The power of the width is uniformly
integrable since the polar integral has exponent −(n+1). A long segment
forces that power to be small off a narrow equatorial strip. -/
theorem negative_diameter {q C : ℝ} (hq : q < 0) (hqd : -((n:ℝ)+1) < q)
    (ha : 0 < a) : ∃ R : ℝ, 0 < R ∧
    ∀ (K : ConvexBody (Ambient n)) (s : Profile n), Support.IsSupport K s →
      (∀ u, 0 < s u) → (∫ u, Support.width s u ^ (-((n:ℝ)+1)) ∂dω n) ≤ C →
      a ≤ (∫ u, Support.width s u ^ q ∂dω n) → ∀ u, s u ≤ R := by
  have he : 0 < ((n:ℝ)+1) + q := by linarith
  obtain ⟨δ,hδ,hd⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ^ (((n:ℝ)+1) + q) * C < a/2 := by
    have ht : Tendsto (fun x : ℝ => x ^ (((n:ℝ)+1) + q) * C) (𝓝[>] 0) (𝓝 0) := by
      simpa [Real.zero_rpow he.ne'] using
        ((show Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).rpow_const (Or.inr he.le)).mul_const C
    exact (eventually_mem_nhdsWithin.and (ht.eventually (gt_mem_nhds (half_pos ha)))).exists
  obtain ⟨R,hR,hr⟩ := strip_small n hδ hq (half_pos ha)
  refine ⟨R,hR,?_⟩
  intro K s hs hs₀ hC hl u
  by_contra! hR'
  obtain ⟨x,hx,hxu⟩ := (hs u).1
  have hxR : R < ‖x‖ := hR'.trans_le (by
    rw [← hxu]; simpa [norm_eq_of_mem_sphere] using real_inner_le_norm x u.val)
  have hn := hR.trans hxR
  let v : Sphere n := ⟨‖x‖⁻¹ • x, by simp [norm_smul, hn.ne']⟩
  have heq : x = ‖x‖ • v.val := by simp [v,smul_smul,hn.ne']
  have hvw (y : Sphere n) : R * |⟪v.val,y.val⟫| ≤ Support.width s y := by
    refine le_trans (mul_le_mul_of_nonneg_right hxR.le (abs_nonneg _)) ?_
    rw [← abs_of_nonneg (norm_nonneg x),← abs_mul,← real_inner_smul_left,← heq]
    have hneg := hs.inner_le hx (-y)
    rw [coe_neg_sphere,inner_neg_right] at hneg
    unfold Support.width
    exact abs_le.mpr ⟨by linarith [hs₀ y],by linarith [hs.inner_le hx y,hs₀ (-y)]⟩
  have hi (r : ℝ) : Integrable (fun y => Support.width s y ^ r) (dω n) :=
    int_of_cont ((width_cont (hs.continuous K.isCompact)).rpow_const
      (fun y => Or.inl (width_pos hs₀ y).ne'))
  have hle : (∫ y, Support.width s y ^ q ∂dω n) ≤
      (∫ y, δ ^ (((n:ℝ)+1) + q) * Support.width s y ^ (-((n:ℝ)+1)) +
        strip q δ R v y ∂dω n) := by
    refine integral_mono (hi q) (((hi _).const_mul _).add (int_of_cont (strip_cont hδ hR.le v)))
      (fun y => ?_)
    have hy := width_pos hs₀ y
    rcases le_total (Support.width s y) δ with h|h
    · refine le_add_of_le_of_nonneg ?_ (by unfold strip; positivity)
      apply le_trans _ (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hy.le h he.le)
        (Real.rpow_nonneg hy.le (-((n:ℝ)+1))))
      rw [← Real.rpow_add hy, show (n:ℝ)+1+q + -(↑n+1) = q by ring]
    · refine le_add_of_nonneg_of_le (by positivity) ?_
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [hvw y]) hq.le
  rw [integral_add ((hi _).const_mul _) (int_of_cont (strip_cont hδ hR.le v)),
    integral_const_mul] at hle
  linarith [hr v,mul_le_mul_of_nonneg_left hC (Real.rpow_nonneg hδ.le (((n:ℝ)+1) + q))]


/-- For positive exponents it suffices to integrate on a cap about a farthest point. -/
theorem positive_diameter (hp : 0 < p) (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u) :
    ∃ R : ℝ, 0 < R ∧ ∀ (K : ConvexBody (Ambient n)) (s : Profile n),
      Support.IsSupport K s → (∀ u, 0 < s u) →
      moment (dω n) φ p s = mass (dω n) φ → ∀ u, s u ≤ R := by
  let : Nonempty (Sphere n) := directions_nonempty n
  obtain ⟨y,_,hy⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hφ.continuousOn
  let c := Support.capBound (volume : Measure (Ambient n))
  have hc : 0 < c := Support.capBound_pos _
  let M := φ y * mass (dω n) φ
  have hm : 0 < M := mul_pos (hφ₀ y) (mass_pos _ hφ hφ₀)
  refine ⟨2 * (M/c) ^ p⁻¹,by positivity,?_⟩
  intro K s hs hs₀ hnorm u
  obtain ⟨x,hx,hxu⟩ := (hs u).1
  have hr : s u ≤ ‖x‖ := by
    rw [← hxu]; simpa [norm_eq_of_mem_sphere] using real_inner_le_norm x u.val
  obtain ⟨v,hv⟩ := Support.exists_cap hs hx (norm_pos_iff.mp ((hs₀ u).trans_le hr))
  have hsc := hs.continuous K.isCompact
  have hi : Integrable (fun w => s w ^ p) (dω n) :=
    int_of_cont (hsc.rpow_const (fun w => Or.inl (hs₀ w).ne'))
  have hle : c * (‖x‖ / 2) ^ p ≤ M := by
    calc
      _ ≤ (dω n).real (ball v (1 / 2)) * (‖x‖ / 2) ^ p :=
        mul_le_mul_of_nonneg_right (Support.capBound_le _ v) (by positivity)
      _ = ∫ _ in ball v (1 / 2), (‖x‖ / 2) ^ p ∂dω n := by
        rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ w in ball v (1 / 2), s w ^ p ∂dω n := by
        refine setIntegral_mono_on (integrable_const _).integrableOn hi.integrableOn
          measurableSet_ball fun w hw => ?_
        exact Real.rpow_le_rpow (by positivity) (hv w hw) hp.le
      _ ≤ ∫ w, s w ^ p ∂dω n := setIntegral_le_integral hi
        (Eventually.of_forall fun w => Real.rpow_nonneg (hs₀ w).le _)
      _ ≤ M := by
        simpa [M,hnorm] using weighted_integral_le (μ := dω n) (p := p) hφ hφ₀ hsc hs₀
          (fun w => hy (mem_univ w))
  have hb := Real.rpow_le_rpow (by positivity) ((le_div_iff₀' hc).mpr hle)
    (inv_nonneg.mpr hp.le)
  rw [Real.rpow_rpow_inv (by positivity) hp.ne'] at hb
  linarith

end Bounds
end UnifiedFlow

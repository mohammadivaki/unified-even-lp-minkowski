module
public import UnifiedFlow.BoundsDiameter

@[expose] public section
noncomputable section

open Set Filter Topology MeasureTheory Metric
open scoped RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow
open RadiiFlow.Entropy

namespace UnifiedFlow
namespace Bounds

variable {n : ℕ} {p a b : ℝ} {K : ConvexBody (Ambient n)} {s φ : Profile n}

open scoped Pointwise
set_option maxHeartbeats 600000

/-- After translation by the centroid the support function bounds the width
from below, up to a dimension-dependent factor. -/
theorem centroid_width (hK : (0 : Ambient n) ∈ interior (K : Set (Ambient n)))
    (hs : Support.IsSupport K s) (u : Sphere n) :
    Support.width s u ≤ ((n:ℝ)+2) * (s u - ⟪u.val,centroid (K : Set (Ambient n))⟫) := by
  let J := (fun x => x - centroid (K : Set (Ambient n))) '' (K : Set (Ambient n))
  have hJ : IsCompact J := K.isCompact.image (continuous_id.sub continuous_const)
  have hc : Convex ℝ J := by
    simpa only [J,sub_eq_add_neg,add_comm] using K.convex.translate (-centroid (K : Set (Ambient n)))
  have hi : (interior (K : Set (Ambient n))).Nonempty := ⟨_,hK⟩
  have hJi : (interior J).Nonempty := by
    change (interior ((Homeomorph.subRight (centroid (K : Set (Ambient n)))) '' (K : Set (Ambient n)))).Nonempty
    rw [← Homeomorph.image_interior]
    exact hi.image _
  have h := (centroid_support_bounds hJ hc hJi (centroid_sub_centroid K.isCompact hi)
    (support_sub_centroid hs) u).1
  simp only [Support.width,coe_neg_sphere,inner_neg_right] at h
  rw [div_le_iff₀' (by positivity)] at h
  rw [real_inner_comm]
  unfold Support.width
  linarith

theorem width_int (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u)
    (hsc : Continuous s) (hs₀ : ∀ u, 0 < s u) (p : ℝ) :
    Integrable (fun u => Support.width s u * (s u ^ (p-1) / φ u)) (dω n) :=
  int_of_cont ((width_cont hsc).mul (weight_cont hφ hφ₀ hsc hs₀ (p-1)))

/-- The moment condition cancels the translation term. -/
theorem width_moment (hK : (0 : Ambient n) ∈ interior (K : Set (Ambient n)))
    (hs : Support.IsSupport K s) (hs₀ : ∀ u, 0 < s u)
    (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u)
    (hm : moment (dω n) φ p s = mass (dω n) φ) (hc : Centered p φ s) :
    (∫ u, Support.width s u * (s u ^ (p-1) / φ u) ∂dω n) ≤
      ((n:ℝ)+2) * mass (dω n) φ := by
  have hsc := hs.continuous K.isCompact
  let z := centroid (K : Set (Ambient n))
  have h₁ : Integrable _ (dω n) := int_of_cont (weight_cont hφ hφ₀ hsc hs₀ p)
  have h₂ : Integrable (fun u => ⟪u.val,z⟫ * (s u ^ (p-1) / φ u)) (dω n) :=
    int_of_cont ((continuous_subtypeVal.inner continuous_const).mul
      (weight_cont hφ hφ₀ hsc hs₀ (p-1)))
  calc
    _ ≤ ∫ u, ((n:ℝ)+2) * (s u ^ p / φ u - ⟪u.val,z⟫ * (s u ^ (p-1) / φ u)) ∂dω n := by
      refine integral_mono (width_int hφ hφ₀ hsc hs₀ p) ((h₁.sub h₂).const_mul _) fun u => ?_
      have hb := mul_le_mul_of_nonneg_right (centroid_width hK hs u)
        (div_nonneg (Real.rpow_nonneg (hs₀ u).le (p-1)) (hφ₀ u).le)
      have he : s u * (s u ^ (p-1) / φ u) = s u ^ p / φ u := by
        rw [← mul_div_assoc,Real.rpow_sub_one (hs₀ u).ne',mul_div_cancel₀ _ (hs₀ u).ne']
      rw [mul_assoc,sub_mul,he] at hb
      exact hb
    _ = _ := by
      rw [integral_const_mul,integral_sub h₁ h₂,hc z,sub_zero]
      exact congrArg (((n:ℝ)+2) * ·) hm

private theorem negative_pointwise {x y d : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hd : 0 < d) (hp : p < 0) :
    d * x ^ p ≤ y * x ^ (p-1) + (d * (1/d) ^ p) * y ^ p := by
  rcases le_total (d*x) y with h|h
  · apply le_add_of_le_of_nonneg _ (by positivity)
    apply le_trans _ (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hx.le (p-1)))
    rw [mul_assoc,Real.rpow_sub_one hx.ne',mul_div_cancel₀ _ hx.ne']
  · apply le_add_of_nonneg_of_le (by positivity)
    rw [mul_assoc,← Real.mul_rpow (by positivity) hy.le]
    apply mul_le_mul_of_nonneg_left _ hd.le
    apply Real.rpow_le_rpow_of_nonpos (by positivity) _ hp.le
    rwa [one_div, inv_mul_le_iff₀ hd]

private theorem logarithmic_pointwise {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (d : ℝ) :
    d+1 - Real.log x ≤ y * x ^ ((0:ℝ)-1) + Real.exp d * y ^ (-(1:ℝ)) := by
  have h₁ := Real.log_le_sub_one_of_pos (div_pos hy hx)
  have h₂ := Real.log_le_sub_one_of_pos (div_pos (Real.exp_pos d) hy)
  rw [Real.log_div hy.ne' hx.ne'] at h₁
  rw [Real.log_div (Real.exp_pos d).ne' hy.ne',Real.log_exp] at h₂
  rw [zero_sub,Real.rpow_neg_one,Real.rpow_neg_one,← div_eq_mul_inv,← div_eq_mul_inv]
  linarith


theorem power_lower (hp : p < 0) (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u)
    (hsc : Continuous s) (hs₀ : ∀ u, 0 < s u)
    (hw : (∫ u, Support.width s u * (s u ^ (p-1) / φ u) ∂dω n) ≤
      ((n:ℝ)+2) * mass (dω n) φ)
    (hm : moment (dω n) φ p s = mass (dω n) φ) :
    mass (dω n) φ / (((n:ℝ)+3) * (1/((n:ℝ)+3)) ^ p) ≤
      moment (dω n) φ p (Support.width s) := by
  let d := (n:ℝ)+3
  have hd : 0 < d := by unfold d; positivity
  let C := d * (1/d) ^ p
  have hc : 0 < C := by unfold C; positivity
  have h₁ := width_int hφ hφ₀ hsc hs₀ p
  have h₂ : Integrable _ (dω n) :=
    (int_of_cont (weight_cont hφ hφ₀ (width_cont hsc) (width_pos hs₀) p)).const_mul C
  have hi : d * moment (dω n) φ p s ≤
      (∫ u, Support.width s u * (s u ^ (p-1) / φ u) ∂dω n) +
      C * moment (dω n) φ p (Support.width s) := by
    unfold moment
    rw [← integral_const_mul,← integral_const_mul,← integral_add h₁ h₂]
    refine integral_mono ((int_of_cont (weight_cont hφ hφ₀ hsc hs₀ p)).const_mul d)
      (h₁.add h₂) fun u => ?_
    dsimp only
    rw [← mul_div_assoc,← mul_div_assoc,← mul_div_assoc,← add_div]
    exact div_le_div_of_nonneg_right (negative_pointwise (hs₀ u) (width_pos hs₀ u) hd hp) (hφ₀ u).le
  rw [hm] at hi
  apply (div_le_iff₀' hc).mpr
  unfold d at hi
  linarith

theorem logarithmic_lower (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u)
    (hsc : Continuous s) (hs₀ : ∀ u, 0 < s u)
    (hw : (∫ u, Support.width s u * (s u ^ ((0:ℝ)-1) / φ u) ∂dω n) ≤
      ((n:ℝ)+2) * mass (dω n) φ) (hl : logMoment (dω n) φ s = 0) :
    mass (dω n) φ / Real.exp ((n:ℝ)+2) ≤
      moment (dω n) φ (-1) (Support.width s) := by
  let d := (n:ℝ)+2
  have h₁ := width_int hφ hφ₀ hsc hs₀ 0
  have h₂ : Integrable _ (dω n) :=
    (int_of_cont (weight_cont hφ hφ₀ (width_cont hsc) (width_pos hs₀) (-1))).const_mul (Real.exp d)
  have h₃ : Integrable (fun u => (d+1) * (1/φ u)) (dω n) :=
    (int_of_cont (continuous_const.div hφ (fun u => (hφ₀ u).ne'))).const_mul _
  have h₄ : Integrable _ (dω n) := int_of_cont (logWeight_cont hφ hφ₀ hsc hs₀)
  have hi : (d+1) * mass (dω n) φ - logMoment (dω n) φ s ≤
      (∫ u, Support.width s u * (s u ^ ((0:ℝ)-1) / φ u) ∂dω n) +
      Real.exp d * moment (dω n) φ (-1) (Support.width s) := by
    unfold mass logMoment moment
    rw [← integral_const_mul,← integral_const_mul,← integral_add h₁ h₂,← integral_sub h₃ h₄]
    refine integral_mono (h₃.sub h₄) (h₁.add h₂) fun u => ?_
    dsimp only
    rw [← mul_div_assoc,mul_one,← sub_div,← mul_div_assoc,← mul_div_assoc,← add_div]
    exact div_le_div_of_nonneg_right
      (logarithmic_pointwise (hs₀ u) (width_pos hs₀ u) d) (hφ₀ u).le
  rw [hl] at hi
  apply (div_le_iff₀' (Real.exp_pos _)).mpr
  unfold d at hi
  linarith


/-- The properties of each time slice used in the proof of (4-1). -/
structure Slice (p a : ℝ) (φ : Profile n) (K : ConvexBody (Ambient n)) (s : Profile n) :
    Prop where
  interior : (0 : Ambient n) ∈ _root_.interior (K : Set (Ambient n))
  vol : a ≤ volume.real (K : Set (Ambient n))
  supp : Support.IsSupport K s
  pos : ∀ u, 0 < s u
  center : Centered p φ s
  norm : moment (dω n) φ p s = mass (dω n) φ
  log : p = 0 → logMoment (dω n) φ s = 0

theorem Slice.cont (H : Slice p a φ K s) : Continuous s := H.supp.continuous K.isCompact

theorem Slice.bound (H : Slice p a φ K s) (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u) :
    (∫ u, Support.width s u * (s u ^ (p-1) / φ u) ∂dω n) ≤
      ((n:ℝ)+2) * mass (dω n) φ :=
  width_moment H.interior H.supp H.pos hφ hφ₀ H.norm H.center

theorem strip_diameter {q : ℝ} (ha : 0 < a) (hq : q < 0) (hqd : -((n:ℝ)+1) < q)
    (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u)
    (hb : 0 < b) (h : ∀ K s, Slice p a φ K s → b ≤ moment (dω n) φ q (Support.width s)) :
    ∃ R : ℝ, 0 < R ∧ ∀ K s, Slice p a φ K s → ∀ u, s u ≤ R := by
  let : Nonempty (Sphere n) := directions_nonempty n
  obtain ⟨y,_,hy⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hφ.continuousOn
  obtain ⟨R,hR,hr⟩ := negative_diameter (C := polarBound n a) hq hqd (mul_pos (hφ₀ y) hb)
  refine ⟨R,hR,fun K s H => hr K s H.supp H.pos
    (width_polar_bound ha H.vol H.interior H.supp) ?_⟩
  apply le_trans (mul_le_mul_of_nonneg_left (h K s H) (hφ₀ y).le)
  unfold moment
  rw [← integral_const_mul]
  have hw := width_cont H.cont
  have hw₀ := width_pos H.pos
  refine integral_mono ((int_of_cont (weight_cont hφ hφ₀ hw hw₀ q)).const_mul _)
    (int_of_cont (hw.rpow_const (fun u => Or.inl (hw₀ u).ne'))) (fun u => ?_)
  dsimp only
  rw [← mul_div_assoc,div_le_iff₀' (hφ₀ u)]
  exact mul_le_mul_of_nonneg_right (hy (mem_univ _)) (Real.rpow_nonneg (hw₀ u).le _)

/-- The upper bound for the support function in (4-1), before volume dilation. -/
theorem diameter (hn : 0 < n) (hp : -(n:ℝ)-1 < p) (ha : 0 < a)
    (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u) :
    ∃ R : ℝ, 0 < R ∧ ∀ K s, Slice p a φ K s → ∀ u, s u ≤ R := by
  let : Nonempty (Sphere n) := directions_nonempty n
  have hM := mass_pos (dω n) hφ hφ₀
  rcases lt_trichotomy p 0 with h|rfl|h
  · have hd : -((n:ℝ)+1) < p := by linarith
    refine strip_diameter ha h hd hφ hφ₀
      (div_pos hM (by positivity : 0 < ((n:ℝ)+3) * (1/((n:ℝ)+3)) ^ p)) ?_
    exact fun _ _ H => power_lower h hφ hφ₀ H.cont H.pos (H.bound hφ hφ₀) H.norm
  · have hd : -((n:ℝ)+1) < -1 := by linarith [Nat.cast_pos (α := ℝ) |>.mpr hn]
    refine strip_diameter ha neg_one_lt_zero hd hφ hφ₀
      (div_pos hM (Real.exp_pos ((n:ℝ)+2))) ?_
    exact fun _ _ H => logarithmic_lower hφ hφ₀ H.cont H.pos (H.bound hφ hφ₀) (H.log rfl)
  · obtain ⟨R,hR,hr⟩ := positive_diameter h hφ hφ₀
    exact ⟨R,hR,fun K s H => hr K s H.supp H.pos H.norm⟩

end Bounds
end UnifiedFlow

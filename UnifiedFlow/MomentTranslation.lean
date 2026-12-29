module
public import UnifiedFlow.MomentMinimum

@[expose] public section
noncomputable section

open Set Filter Topology MeasureTheory Metric
open scoped RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow
open RadiiFlow.Entropy

namespace UnifiedFlow
namespace Center
open Bounds
set_option maxHeartbeats 600000

variable {n : ℕ} {p a b : ℝ} {K : ConvexBody (Ambient n)} {s φ : Profile n}

variable {δ r R : ℝ} {y z : Ambient n}

theorem radius (K : ConvexBody (Ambient n)) :
    ∃ R : ℝ, 0 < R ∧ ∀ y ∈ K, ∀ u, gap K y u ≤ R := by
  obtain ⟨B,hB⟩ := K.isCompact.bddAbove_image continuous_norm.continuousOn
  refine ⟨2 * max 1 B,by positivity,?_⟩
  intro y hy u
  obtain ⟨x,hx,hxu⟩ := ((profile_support K) u).1
  unfold gap
  rw [← hxu,← inner_sub_left]
  apply le_trans (real_inner_le_norm _ _)
  rw [norm_eq_of_mem_sphere,mul_one]
  have hxB : ‖x‖ ≤ B := hB ⟨x,hx,rfl⟩
  have hyB : ‖y‖ ≤ B := hB ⟨y,hy,rfl⟩
  linarith [le_max_right (1:ℝ) B,norm_sub_le x y]

/-- Every constrained minimum lies a fixed distance from the boundary.
This bound is independent of the constraint. -/
theorem minimum_lower (hp : p < 0) (hpn : p ≤ -(n:ℝ)) (hφ : Continuous φ)
    (hφ₀ : ∀ u, 0 < φ u) (hz : z ∈ core K r) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ δ ∈ Ioc (0:ℝ) r, ∀ y ∈ core K δ,
      IsMinOn (energy K p φ) (core K δ) y → y ∈ core K ρ := by
  let : Nonempty (Sphere n) := directions_nonempty n
  obtain ⟨R,hR,hu⟩ := radius K
  obtain ⟨w,_,hw⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hφ.continuousOn
  let q := -((n:ℝ)+1) - (p-1)
  have hq : 0 ≤ q := by unfold q; linarith
  obtain ⟨ρ,hρ,h⟩ := inverse_lower n hR (R^q * (φ w * (energy K p φ z / r)))
  refine ⟨ρ,hρ,?_⟩
  intro δ hδ y hy hm
  have hpos (u) : 0 < gap K y u := hδ.1.trans_le (hy u)
  have hub := hu y (core_subset hδ.1.le hy)
  have hsc := gap_cont K y
  have hs : Support.IsSupport ((-y) +ᵥ K : ConvexBody (Ambient n)) (gap K y) := by
    rw [gap_eq]
    exact profile_support _
  refine h (gap K y) hsc hpos (supp_lip hR hs hub) ?_
  have h₁ := derivative_bound hp hφ hφ₀ hδ.1 hδ.2 hy hz hm
  have h₂ := weighted_integral_le (μ := dω n) (p := p-1) hφ hφ₀ hsc hpos (fun u => hw (mem_univ u))
  have h₃ := h₂.trans (mul_le_mul_of_nonneg_left h₁ (hφ₀ _).le)
  apply le_trans _ (mul_le_mul_of_nonneg_left h₃ (Real.rpow_nonneg hR.le q))
  rw [← integral_const_mul]
  have hi (e : ℝ) : Integrable (fun u => gap K y u ^ e) (dω n) :=
    int_of_cont (hsc.rpow_const (fun u => Or.inl (hpos u).ne'))
  refine integral_mono (hi _) ((hi _).const_mul _) fun u => ?_
  dsimp only
  rw [show -((n:ℝ)+1) = q + (p-1) by unfold q; ring,Real.rpow_add (hpos u)]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (hpos u).le (hub u) hq)
    (Real.rpow_nonneg (hpos u).le _)


theorem exists_center (hn : 0 < n) (hp : p ≤ -(n:ℝ)) (hφ : Continuous φ)
    (hφ₀ : ∀ u, 0 < φ u) (hi : (interior (K : Set (Ambient n))).Nonempty) :
    ∃ y ∈ interior (K : Set (Ambient n)), (∀ u, 0 < gap K y u) ∧ Centered p φ (gap K y) := by
  have hp₀ : p < 0 := hp.trans_lt (neg_neg_of_pos (Nat.cast_pos.mpr hn))
  obtain ⟨z,r,hr,hz⟩ := exists_core hi
  obtain ⟨ρ,hρ,h⟩ := minimum_lower hp₀ hp hφ hφ₀ hz
  let δ := min r (ρ/2)
  have hδ : 0 < δ := lt_min hr (half_pos hρ)
  have hδr : δ ≤ r := min_le_left _ _
  have hδρ : δ < ρ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hρ)
  have hz' : z ∈ core K δ := fun u => hδr.trans (hz u)
  obtain ⟨y,hy,hm⟩ := (core_compact K hδ.le).exists_isMinOn ⟨z,hz'⟩ (energy_cont K p hφ hφ₀ hδ)
  have hyρ := h δ ⟨hδ,hδr⟩ y hy hm
  refine ⟨y,?_,fun u => hδ.trans_le (hy u),center_of_minimum hp₀ hφ hφ₀ hδ hδρ hyρ hm⟩
  exact mem_interior_iff_mem_nhds.mpr
    (Filter.mem_of_superset (core_nhds hδρ hyρ) (core_subset hδ.le))

end Center

/-- The assertion following Theorem 2. For every convex body with nonempty
interior the required translate exists. Only the upper endpoint of the
range of p is needed in this argument. -/
theorem theorem_2_translation {n : ℕ} {K : ConvexBody (Ambient n)} {φ : Profile n} {p : ℝ}
    (hn : 0 < n) (hp : p ≤ -(n:ℝ)) (hφ : Continuous φ) (hφ₀ : ∀ u, 0 < φ u)
    (hi : (interior (K : Set (Ambient n))).Nonempty) :
    ∃ v : Ambient n, (0 : Ambient n) ∈ interior ((v +ᵥ K : ConvexBody (Ambient n)) : Set (Ambient n)) ∧
      (∀ u : Sphere n, 0 < (v +ᵥ K : ConvexBody (Ambient n)).innerSupportFun u.val) ∧
      (∫ u : Sphere n, (1 / (φ u *
        (v +ᵥ K : ConvexBody (Ambient n)).innerSupportFun u.val ^ (1-p))) • u.val ∂dω n) = 0 := by
  obtain ⟨y,hy,hpos,hc⟩ := Center.exists_center hn hp hφ hφ₀ hi
  have hm := (centered_iff hφ hφ₀ (Center.gap_cont K y) hpos).mp hc
  rw [Center.gap_eq] at hpos hm
  refine ⟨-y,?_,hpos,hm⟩
  have ht : Continuous (fun x : Ambient n => y + x) := continuous_const.add continuous_id
  apply mem_interior_iff_mem_nhds.mpr
  have he : (K : Set (Ambient n)) ∈ 𝓝 (y + 0) := by
    rw [add_zero]
    exact mem_interior_iff_mem_nhds.mp hy
  filter_upwards [ht.continuousAt.preimage_mem_nhds he] with x hx
  rw [SetLike.mem_coe,ConvexBody.mem_vadd,neg_neg]
  exact hx

end UnifiedFlow

module
public import UnifiedFlow.BoundsReflection

@[expose] public section
noncomputable section

open Set Filter Topology MeasureTheory Metric
open scoped RealInnerProductSpace
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow
open RadiiFlow.Entropy

namespace UnifiedFlow
namespace Bounds

variable {n : ℕ} {p a b : ℝ} {K : ConvexBody (Ambient n)} {s φ : Profile n}

set_option maxHeartbeats 600000

variable {F : Set (ConvexBody (Ambient n))} {g : ℝ → ℝ}

/-- Passage to a Hausdorff limit in the moment condition. Only the truncated
integral is passed to the limit, including when the power is singular. -/
theorem center_interior (hg : ContinuousOn g (Ioi 0)) (hmono : StrictAntiOn g (Ioi 0))
    (hf : ∀ L ∈ F, (∀ u, 0 < profile L u) ∧
      ∀ v : Sphere n, (∫ u : Sphere n, ⟪u.val,v.val⟫ * g (profile L u) ∂dω n) = 0)
    (hK : K ∈ closure F) (hi : (interior (K : Set (Ambient n))).Nonempty)
    (w : Sphere n) : 0 < profile K w := by
  by_contra! h
  obtain ⟨v,δ,hδ,hv,hl⟩ := separating_normal hi h
  have hopp : δ < profile K (-v) := by
    have hh := hl (-v) (by simp [coe_neg_sphere,inner_neg_left,norm_eq_of_mem_sphere])
    linarith
  have hp := reflected_test_pos hv hδ hopp hg hmono
  have ht := (test_integral_cont v hδ hg).continuousAt (x := K)
  have he : ∀ᶠ L in 𝓝 K, 0 < ∫ u, test v δ g (profile L) u ∂dω n :=
    ht.eventually (lt_mem_nhds hp)
  obtain ⟨L,hL,hpos,hclose⟩ := ((mem_closure_iff_frequently.mp hK).and_eventually
    (he.and (Metric.ball_mem_nhds K hδ))).exists
  obtain ⟨hs,hm⟩ := hf L hL
  apply hpos.not_ge
  refine centered_test_nonpos hδ hg hmono (profile_cont _) hs (hm v) ?_
  intro u hu
  have hh : |profile L u - profile K u| ≤ dist L K :=
    L.abs_innerSupportFun_sub_le_dist K (y := u.val) (by simp [norm_eq_of_mem_sphere])
  linarith [(abs_le.mp hh).1,hl u hu,mem_ball.mp hclose]

theorem center_uniform (ha : 0 < a) {R : ℝ}
    (hg : ContinuousOn g (Ioi 0)) (hmono : StrictAntiOn g (Ioi 0))
    (hf : ∀ L ∈ F, (∀ u, 0 < profile L u) ∧
      ∀ v : Sphere n, (∫ u : Sphere n, ⟪u.val,v.val⟫ * g (profile L u) ∂dω n) = 0)
    (hb : ∀ L ∈ F, (L : Set (Ambient n)) ⊆ closedBall 0 R)
    (hvol : ∀ L ∈ F, a ≤ volume.real (L : Set (Ambient n))) :
    ∃ r : ℝ, 0 < r ∧ ∀ L ∈ F, ∀ u, r ≤ profile L u := by
  let : Nonempty (Sphere n) := directions_nonempty n
  by_cases hem : F.Nonempty
  · have hc : IsCompact (closure F) :=
      (ConvexBody.isCompact_setOf_subset (isCompact_closedBall (0 : Ambient n) R)).closure_of_subset
        (fun L hL => hb L hL)
    have hcl : IsClosed {L : ConvexBody (Ambient n) | a ≤ volume.real (L : Set (Ambient n))} :=
      isClosed_le continuous_const Convex.continuous_volumeReal_convexBody
    obtain ⟨⟨L,u⟩,⟨hL,_⟩,hu⟩ := (hc.prod (isCompact_univ (X := Sphere n))).exists_isMinOn
      (hem.closure.prod univ_nonempty) (profile_joint _).continuousOn
    have hv : a ≤ volume.real (L : Set (Ambient n)) :=
      closure_minimal (fun K hK => hvol K hK) hcl hL
    have hi : (interior (L : Set (Ambient n))).Nonempty := by
      apply (L.convex.addHaar_pos_iff_interior_nonempty (μ := volume)).mp
      exact pos_iff_ne_zero.mpr fun h => by simpa [Measure.real,h] using ha.trans_le hv
    refine ⟨profile L u,center_interior hg hmono hf hL hi u,?_⟩
    exact fun K hK v => hu (a := (K,v)) ⟨subset_closure hK,mem_univ _⟩
  · exact ⟨1,one_pos,fun L hL => (hem ⟨L,hL⟩).elim⟩

/-- Blaschke selection and the continuity of the entropy point for constant
density, as in the noneven case of the cited compactness argument. -/
theorem constant_center_lower (n : ℕ) {R : ℝ} (hR : 0 < R) (ha : 0 < a) (hp : p ≠ 1) :
    ∃ r : ℝ, 0 < r ∧ ∀ (K : ConvexBody (Ambient n)) (s : Profile n),
      Slice p a (fun _ => 1) K s → (∀ u, s u ≤ R) → ∀ u, r ≤ s u := by
  let F : Set (ConvexBody (Ambient n)) :=
    {K | Slice p a (fun _ => 1) K (profile K) ∧ ∀ u, profile K u ≤ R}
  have hw : ∃ c : ℝ, StrictAntiOn (fun x : ℝ => c * x ^ (p-1)) (Ioi 0) := by
    rcases lt_or_gt_of_ne hp with h|h
    · refine ⟨1,fun x hx y _ hxy => ?_⟩
      simp only [one_mul]
      exact Real.rpow_lt_rpow_of_neg hx hxy (sub_neg.mpr h)
    · refine ⟨-1,fun x hx y _ hxy => ?_⟩
      simp only [neg_one_mul,neg_lt_neg_iff]
      exact Real.rpow_lt_rpow (le_of_lt hx) hxy (sub_pos.mpr h)
  obtain ⟨c,hmono⟩ := hw
  have hg : ContinuousOn (fun x : ℝ => c * x ^ (p-1)) (Ioi 0) :=
    continuousOn_const.mul (continuousOn_id.rpow_const (fun _ hx => Or.inl (ne_of_gt hx)))
  have hb (L) (hL : L ∈ F) : (L : Set (Ambient n)) ⊆ closedBall 0 R :=
    hL.1.supp.subset_ball hR.le hL.2
  have hf : ∀ L ∈ F, (∀ u, 0 < profile L u) ∧
      ∀ v : Sphere n, (∫ u : Sphere n, ⟪u.val,v.val⟫ * (c * profile L u ^ (p-1)) ∂dω n) = 0 := by
    intro L hL
    refine ⟨hL.1.pos,fun v => ?_⟩
    have h := hL.1.center v.val
    simp only [div_one] at h
    simp_rw [mul_left_comm _ c,integral_const_mul,h,mul_zero]
  obtain ⟨r,hr,h⟩ := center_uniform ha hg hmono hf hb (fun _ hL => hL.1.vol)
  refine ⟨r,hr,?_⟩
  intro K s H hu
  rw [← profile_eq H.supp] at hu ⊢
  exact h K ⟨by rwa [profile_eq H.supp],hu⟩

end Bounds
end UnifiedFlow

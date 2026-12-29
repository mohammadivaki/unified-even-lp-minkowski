module

public import UnifiedFlow.Balls
public import UnifiedFlow.Path

@[expose] public section
noncomputable section
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

open RadiiFlow
namespace UnifiedFlow
open Motion
variable {n : ℕ} {p q x b : ℝ} {D : Set ℝ} {φ : Profile n} {H S : ℝ → Profile n}
    {X : ℝ → Surface n} {ν : ℝ → Sphere n → Sphere n} {Z : Surface n}
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 150000

theorem increasing (hD : Lifetime D) (hf : ExpandsOn n p φ D H S) (hp : ∀ u, 0 < φ u)
    (u : Sphere n) : MonotoneOn (fun t => H t u) D := by
  have hc : Convex ℝ D := by
    rcases hD with rfl|⟨T,_,rfl⟩
    · exact convex_Ici _
    · exact convex_Ico _ _
  have hd (t) (ht : t ∈ interior D) := ((hf t (interior_subset ht)).2 u).2.hasDerivAt
    (mem_interior_iff_mem_nhds.mp ht)
  apply monotoneOn_of_deriv_nonneg hc
    (fun t ht => ((hf t ht).2 u).2.continuousWithinAt)
    (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
  intro t ht
  rw [(hd t ht).deriv]
  have h := hf t (interior_subset ht)
  exact (mul_pos (mul_pos (hp _) (Real.rpow_pos_of_pos (h.2 u).1 _)) (h.1.pos le_rfl _)).le

/-- An outer sphere stays bounded up to every finite time for p ≥ n + 1. -/
theorem infinite_of_outer (hD : Lifetime D) (hf : ExpandsOn n p φ D H S)
    (cp : Continuous φ) (hp : ∀ u, 0 < φ u)
    (ch : ContinuousOn H.uncurry (D ×ˢ univ)) (cs : ContinuousOn S.uncurry (D ×ˢ univ))
    (hu : ∀ M : ℝ, ∃ t ∈ D, ∀ u, M < H t u) (h : (n:ℝ)+1 ≤ p) :
    D = Ici 0 := by
  rcases hD with e|⟨T,hT,rfl⟩
  · exact e
  exfalso
  obtain ⟨v⟩ := directions_nonempty n
  have h₀ : (0:ℝ) ∈ Ico (0:ℝ) T := ⟨le_rfl,hT⟩
  have hc : Continuous (H 0) := Entropy.slice_cont ch h₀
  obtain ⟨x,hx⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  obtain ⟨b,hb⟩ := isCompact_univ.exists_bound_of_continuousOn cp.continuousOn
  have hx' (u) : H 0 u ≤ x := (Real.le_norm_self _).trans (hx _ (mem_univ _))
  have hb' (u) : φ u ≤ b := (Real.le_norm_self _).trans (hb _ (mem_univ _))
  have hxp := ((hf 0 h₀).2 v).1.trans_le (hx' v)
  have hbp := (hp v).trans_le (hb' v)
  let q := p-(n:ℝ)-1
  have hq : 0 ≤ q := by unfold q; linarith
  have ht (t : ℝ) (ht : t ∈ Icc 0 T) : 0 < x^q + t*q*b := by
    have := ht.1
    positivity
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (radius_cont hxp ht)
  obtain ⟨s,hs,hh⟩ := hu M
  have hd : Lifetime (Ico 0 T) := Or.inr ⟨T,hT,rfl⟩
  have hsub := (hd.slab hs).2.trans Ico_subset_Icc_self
  exact (hh v).not_ge ((outer_ball hb' hp cp hxp hf ch cs hx' hd hs
    (fun t h => ht t (hsub h)) rfl v).trans
    ((Real.le_norm_self _).trans (hM s (Ico_subset_Icc_self hs))))


theorem reaches (hx : 0 < x) (hb : 0 < b) (hq : 0 ≤ q) (M : ℝ) :
    ∃ t : ℝ, 0 ≤ t ∧ M < radius q x b t := by
  rcases hq.eq_or_lt with h|h
  · subst q
    obtain ⟨t,ht,ht'⟩ := exists_gt (max 0 (M/x/b)) |>.imp fun _ h => max_lt_iff.mp h
    refine ⟨t,ht.le,?_⟩
    rw [radius,ite_eq_left rfl,← div_lt_iff₀ hx]
    linarith [(div_lt_iff₀ hb).mp ht', Real.add_one_le_exp (t*b)]
  obtain ⟨Y,hY',hY⟩ := exists_gt (max M 0) |>.imp fun _ h => max_lt_iff.mp h
  obtain ⟨t,ht,ht'⟩ := exists_gt (max 0 (Y^q/b/q)) |>.imp fun _ h => max_lt_iff.mp h
  have H := (div_lt_iff₀ hb).mp ((div_lt_iff₀ h).mp ht')
  refine ⟨t,ht.le,hY'.trans ?_⟩
  rw [radius,ite_eq_right h.ne']
  have hn := Real.rpow_pos_of_pos hx q
  exact (Real.rpow_rpow_inv hY.le h.ne' ▸
    Real.rpow_lt_rpow (Real.rpow_pos_of_pos hY q).le (show Y^q < x^q+t*q*b by linarith)
      (inv_pos.mpr h) : Y < (x^q+t*q*b)^q⁻¹)

theorem expands_by_balls (hf : ExpandsOn n p φ (Ici 0) H S)
    (cp : Continuous φ) (hp : ∀ u, 0 < φ u)
    (ch : ContinuousOn H.uncurry (Ici 0 ×ˢ univ)) (h : (n:ℝ)+1 ≤ p) :
    ∀ M : ℝ, ∃ t ∈ Ici (0:ℝ), ∀ u, M < H t u := by
  have hc : Continuous (H 0) := Entropy.slice_cont ch le_rfl
  obtain ⟨x,hx,hx'⟩ := isCompact_univ.exists_forall_le' hc.continuousOn
    (fun u _ => ((hf 0 le_rfl).2 u).1)
  obtain ⟨b,hb,hb'⟩ := isCompact_univ.exists_forall_le' cp.continuousOn (fun u _ => hp u)
  have hq : 0 ≤ p-(n:ℝ)-1 := by linarith
  intro M
  obtain ⟨t,ht,hM⟩ := reaches hx hb hq M
  refine ⟨t,ht,fun u => hM.trans_le (inner_ball (fun u => hb' u (mem_univ _)) hb hx
    hf ch (fun u => hx' u (mem_univ _)) (Or.inl rfl) ht ?_ rfl u)⟩
  intro r hr
  have := hr.1
  positivity

/-- Proposition 9. In fact the minimum of the support function tends
to infinity as the original time approaches the end of its lifetime. -/
theorem proposition_9 (F : MaximalMotion n p φ Z D X ν)
    (cp : Continuous φ) (hp : ∀ u, 0 < φ u) :
    ∀ M : ℝ, ∀ᶠ t : D in atTop, ∀ u, M < Motion.support X t.val u := by
  obtain ⟨S,hf,ch,cs⟩ := F.flow.support_flow F.domain.window le_rfl
  have hex : ∀ M : ℝ, ∃ t ∈ D, ∀ u, M < Motion.support X t u := by
    rcases lt_or_ge p ((n:ℝ)+1) with h|h
    · exact F.expansion
    have he := infinite_of_outer F.domain hf cp hp ch cs F.expansion h
    subst D
    exact expands_by_balls hf cp hp ch h
  intro M
  obtain ⟨s,hs,h⟩ := hex M
  filter_upwards [eventually_ge_atTop (⟨s,hs⟩ : D)] with t ht
  exact fun u => (h u).trans_le (increasing F.domain hf hp u hs t.prop ht)

end UnifiedFlow

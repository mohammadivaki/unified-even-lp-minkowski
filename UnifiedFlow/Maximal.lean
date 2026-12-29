module

public import UnifiedFlow.MaximalContinuation

@[expose] public section
noncomputable section
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

open RadiiFlow
namespace UnifiedFlow
open Motion Parabolic
variable {n : ℕ} {p a b t T c m M : ℝ} {D E : Set ℝ} {φ s : Ambient n → ℝ}
    {X Y : ℝ → Surface n} {ν μ : ℝ → Sphere n → Sphere n}
    {z : ℝ → Spherical.Space n} {H S : ℝ → Profile n}
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 180000

namespace Nonextendible

/-- Only uniqueness and the absence of an extension are needed from the
maximal motion constructed for Theorems 1–3. -/
theorem of_maximalMotion {g : Profile n} {Z : Surface n} (G : MaximalMotion n p g Z D X ν) :
    Nonextendible p g D X ν := by
  refine ⟨G.domain,G.flow,fun {_ _ _} hJ hY _ h _ => ?_⟩
  exact (G.unique hJ ((h G.domain.initial).symm.trans G.initial) hY).1

/-- An inscribed sphere reaches arbitrarily large radii in finite time
when p is below the critical exponent. -/
theorem finite {g : Profile n} (F : Nonextendible p g D X ν)
    (cp : Continuous g) (hp : ∀ u, 0 < g u) (h : p < (n:ℝ)+1) :
    ∃ T : ℝ, 0 < T ∧ D = Ico 0 T := by
  rcases F.domain with rfl|hf
  · exfalso
    obtain ⟨S,hf,ch,_⟩ := F.flow.support_flow F.domain.window le_rfl
    have hc : Continuous (Motion.support X 0) := Entropy.slice_cont ch le_rfl
    obtain ⟨x,hx,hx'⟩ := isCompact_univ.exists_forall_le' hc.continuousOn
      (fun u _ => F.flow.positive _ le_rfl u)
    obtain ⟨b,hb,hb'⟩ := isCompact_univ.exists_forall_le' cp.continuousOn (fun u _ => hp u)
    let q := p-(n:ℝ)-1
    have hq : q < 0 := by unfold q; linarith
    have hqb := mul_neg_of_neg_of_pos hq hb
    let T := x^q / -(q*b)
    have hT : 0 < T := div_pos (Real.rpow_pos_of_pos hx _) (neg_pos.mpr hqb)
    obtain ⟨v⟩ := directions_nonempty n
    obtain ⟨Y,hY',hY⟩ := exists_gt (max (Motion.support X T v) x) |>.imp fun _ h => max_lt_iff.mp h
    let t := (x^q-Y^q) / -(q*b)
    have ht : 0 ≤ t := div_nonneg
      (sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos hx hY.le hq.le)) (neg_pos.mpr hqb).le
    have hY₀ := hx.trans hY
    have hy := Real.rpow_pos_of_pos hY₀ q
    have ht' : t ≤ T := div_le_div_of_nonneg_right (sub_le_self _ hy.le) (neg_pos.mpr hqb).le
    have he : x^q + t*q*b = Y^q := by
      have hh : t * -(q*b) = x^q-Y^q := div_mul_cancel₀ _ (neg_pos.mpr hqb).ne'
      rw [mul_neg,← mul_assoc] at hh
      linarith
    have hi (s) (hs : s ∈ Icc 0 t) : 0 < x^q + s*q*b := by
      have h' := mul_le_mul_of_nonpos_right hs.2 hqb.le
      rw [← mul_assoc,← mul_assoc] at h'
      linarith
    have hu := inner_ball (fun u => hb' u (mem_univ _)) hb hx hf ch
      (fun u => hx' u (mem_univ _)) F.domain ht hi rfl v
    rw [radius,ite_eq_right hq.ne,he,Real.rpow_rpow_inv hY₀.le hq.ne] at hu
    exact hY'.not_ge (hu.trans (increasing F.domain hf hp v ht hT.le ht'))
  · exact hf

/-- The outer sphere stays bounded up to every finite time for
p ≥ n+1, so the support estimate excludes a finite maximal lifetime. -/
theorem infinite (F : Nonextendible p (restrictSphere φ) D X ν)
    (hn : 0 < n) (hφ : Newton.Smooth φ) (hp : ∀ u : Sphere n, 0 < φ u.val)
    (h : (n:ℝ)+1 ≤ p) : D = Ici 0 := by
  rcases F.domain with he|⟨T,hT,rfl⟩
  · exact he
  exfalso
  obtain ⟨S,hf,ch,cs⟩ := F.flow.support_flow F.domain.window le_rfl
  obtain ⟨v⟩ := directions_nonempty n
  have h₀ := F.domain.initial
  have hc := Entropy.slice_cont ch h₀
  obtain ⟨x,hx⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  obtain ⟨b,hb⟩ := isCompact_univ.exists_bound_of_continuousOn hφ.cont.continuousOn
  have hx' (u) : Motion.support X 0 u ≤ x := (Real.le_norm_self _).trans (hx _ (mem_univ _))
  have hb' (u : Sphere n) : φ u.val ≤ b := (Real.le_norm_self _).trans (hb u (mem_univ _))
  have hxp := (F.flow.positive _ h₀ v).trans_le (hx' v)
  have hbp := (hp v).trans_le (hb' v)
  let q := p-(n:ℝ)-1
  have hq : 0 ≤ q := by unfold q; linarith
  have ht (t : ℝ) (ht : t ∈ Icc 0 T) : 0 < x^q + t*q*b := by
    have := ht.1
    positivity
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (radius_cont hxp ht)
  obtain ⟨s,hs,u,hh⟩ := F.unbounded hn hφ hp M
  have hsub := (F.domain.slab hs).2.trans Ico_subset_Icc_self
  exact hh.not_ge ((outer_ball hb' hp hφ.cont hxp hf ch cs hx' F.domain hs
    (fun t h => ht t (hsub h)) rfl u).trans
    ((Real.le_norm_self _).trans (hM s (Ico_subset_Icc_self hs))))

theorem end_support (F : Nonextendible p (restrictSphere φ) D X ν)
    (hn : 0 < n) (hφ : Newton.Smooth φ) (hp : ∀ u : Sphere n, 0 < φ u.val) :
    Tendsto (fun t : D => ⨆ u, Motion.support X t.val u) atTop atTop := by
  obtain ⟨S,hf,_,_⟩ := F.flow.support_flow F.domain.window le_rfl
  apply tendsto_atTop.2
  intro M
  obtain ⟨s,hs,u,hu⟩ := F.unbounded hn hφ hp M
  filter_upwards [eventually_ge_atTop (⟨s,hs⟩ : D)] with t ht
  have hc : Continuous (Motion.support X t.val) := (Embedding.support (X t.val)).continuous
  exact (hu.le.trans (increasing F.domain hf hp u hs t.prop ht)).trans
    (le_ciSup (isCompact_range hc).bddAbove u)

end Nonextendible

/-- Proposition 9 for arbitrary initial data and all real p. At and above
the critical exponent, comparison with an inner sphere gives divergence
in every direction. -/
theorem proposition_9_maximal (hn : 0 < n) (hφ : Newton.Smooth φ)
    (hp : ∀ u : Sphere n, 0 < φ u.val) (F : Nonextendible p (restrictSphere φ) D X ν) :
    Tendsto (fun t : D => ⨆ u, Motion.support X t.val u) atTop atTop ∧
    (p < (n:ℝ)+1 → ∃ T : ℝ, 0 < T ∧ D = Ico 0 T) ∧
    ((n:ℝ)+1 ≤ p → D = Ici 0 ∧ ∀ M : ℝ, ∀ᶠ t : D in atTop,
      ∀ u, M < Motion.support X t.val u) := by
  refine ⟨F.end_support hn hφ hp,F.finite hφ.cont hp,fun h => ?_⟩
  have hd := F.infinite hn hφ hp h
  subst D
  obtain ⟨S,hf,ch,_⟩ := F.flow.support_flow F.domain.window le_rfl
  refine ⟨rfl,fun M => ?_⟩
  obtain ⟨s,hs,h⟩ := expands_by_balls hf hφ.cont hp ch h M
  filter_upwards [eventually_ge_atTop (⟨s,hs⟩ : Ici (0:ℝ))] with t ht
  exact fun u => (h u).trans_le (increasing F.domain hf hp u hs t.prop ht)

end UnifiedFlow

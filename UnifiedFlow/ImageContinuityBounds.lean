module

public import UnifiedFlow.ImageExistenceMinkowski

/-! # Compactness for prescribed area measures

Once the densities lie between half and twice the limiting density,
Minkowski's first inequality bounds the volume from above and away from zero.
Integration of the positive part of a linear function then bounds the
diameter. We translate by interior points before applying Blaschke's theorem.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
open CurvatureImageIterations

namespace UnifiedFlow.Image

variable {n : ℕ} {K L : ConvexBody (E (n+1))} {f g : PosContSphere (n+1)}

private theorem mixed_comparison (hn : 0 < n)
    (hK : HasOriginInInterior K) (hL : HasOriginInInterior L)
    (hf : (mixedVolumeContext (by omega : 2 ≤ n+1)).HasCurvatureFn K f)
    (hg : (mixedVolumeContext (by omega : 2 ≤ n+1)).HasCurvatureFn L g)
    (h : ∀ u, f u ≤ 2 * g u) :
    vol K ^ n ≤ 2 ^ (n + 1) * vol L ^ n := by
  let ctx := mixedVolumeContext (by omega : 2 ≤ n+1)
  have he : ctx.V₁ L L = vol L := by
    simpa using ctx.V₁_self_translate (x := 0) hL
  have hpos : ∀ u, 0 ≤ supportOnSphere L u :=
    fun u => (supportOnSphere_pos_of_hasOriginInInterior hL u).le
  have hnon : 0 ≤ ctx.V₁ K L := by
    rw [hf L hL]
    exact mul_nonneg (by positivity) (integral_nonneg fun u => mul_nonneg (hpos u) (f.nonneg u))
  have hm : ctx.V₁ K L ≤ 2 * vol L := by
    rw [← he, hf L hL, hg L hL, mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← integral_const_mul]
    refine integral_mono ?_ ?_ ?_
    · exact integrable_of_continuous_sphere ((continuous_supportOnSphere L).mul f.continuous)
    · exact integrable_of_continuous_sphere
        (continuous_const.mul ((continuous_supportOnSphere L).mul g.continuous))
    · intro u
      dsimp only
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (h u) (hpos u)
  have hh := (ctx.minkowski_ineq hK hL).trans (pow_le_pow_left₀ hnon hm (n+1))
  rw [mul_pow, pow_succ (vol L), ← mul_assoc] at hh
  exact le_of_mul_le_mul_right hh (vol_pos_of_hasOriginInInterior hL)

private theorem comparison_eventually (hn : 0 < n) {F : ℕ → PosContSphere (n+1)}
    (hlim : TendstoUniformly (fun i u => F i u) (fun u => f u) atTop) :
    ∃ m : ℝ, 0 < m ∧ ∀ᶠ i in atTop, ∀ u, m ≤ F i u ∧ f u ≤ 2 * F i u ∧ F i u ≤ 2 * f u := by
  obtain ⟨a,_,ha,hb⟩ := f.exists_bounds (by omega)
  refine ⟨a / 2,half_pos ha,?_⟩
  filter_upwards [Metric.tendstoUniformly_iff.mp hlim _ (half_pos ha)] with i hi
  intro u
  have hu := hi u
  rw [Real.dist_eq, abs_lt] at hu
  exact ⟨by linarith [(hb u).1], by linarith [(hb u).1], by linarith [(hb u).1]⟩

theorem precompact (hn : 0 < n) {B : ℕ → ConvexBody (E (n+1))}
    {F : ℕ → PosContSphere (n+1)}
    (hK : HasOriginInInterior K) (hB : ∀ i, HasOriginInInterior (B i))
    (hf : (mixedVolumeContext (by omega : 2 ≤ n+1)).HasCurvatureFn K f)
    (hF : ∀ i, (mixedVolumeContext (by omega : 2 ≤ n+1)).HasCurvatureFn (B i) (F i))
    (hlim : TendstoUniformly (fun i u => F i u) (fun u => f u) atTop) :
    ∃ L : ConvexBody (E (n+1)), (interior (L : Set (E (n+1)))).Nonempty ∧
      ∃ σ : ℕ → ℕ, StrictMono σ ∧ Tendsto (B ∘ σ) atTop (𝓝 L) := by
  obtain ⟨m,hm,hcomp⟩ := comparison_eventually hn (F := F) (f := f) hlim
  let V := max 1 (2 ^ (n+1) * vol K ^ n)
  let R := ((↑(n+1) : ℝ) * V) / (m * ConvexBody.unitBallVol n)
  let S := {M : ConvexBody (E (n+1)) | (M : Set (E (n+1))) ⊆ closedBall 0 R}
  have hS : IsCompact S := ConvexBody.isCompact_setOf_subset (isCompact_closedBall _ _)
  have hmem : ∀ᶠ i in atTop, B i ∈ S := by
    filter_upwards [hcomp] with i hi
    have hu := mixed_comparison hn (hB i) hK (hF i) hf (fun u => (hi u).2.2)
    have hV : vol (B i) ≤ V := by
      rcases le_total (vol (B i)) 1 with h | h
      · exact le_max_of_le_left h
      · exact le_max_of_le_right ((le_self_pow₀ h hn.ne').trans hu)
    have he := (mixedVolumeContext (by omega : 2 ≤ n+1)).integral_support_mul_curvatureFn
      (Nat.succ_pos n) (x := 0) (hB i) (hF i)
    simp only [neg_zero, translate_zero] at he
    exact subset_closedBall_of_zero_mem_integral_le (g := F i) hm (fun u => (hi u).1)
      (interior_subset (hB i)) (he.le.trans (mul_le_mul_of_nonneg_left hV (by positivity)))
  obtain ⟨L,_,σ,hσ,hL⟩ := hS.tendsto_subseq' hmem.frequently
  refine ⟨L,?_,σ,hσ,hL⟩
  have hv : Continuous (vol (n := n+1)) := ConvexBody.continuous_volume_real
  have hlow : vol K ^ n ≤ 2 ^ (n+1) * vol L ^ n := by
    apply ge_of_tendsto (((hv.continuousAt.tendsto.comp hL).pow n).const_mul _)
    filter_upwards [hσ.tendsto_atTop.eventually hcomp] with j hj
    exact mixed_comparison hn hK (hB (σ j)) hf (hF (σ j)) (fun u => (hj u).2.1)
  have hpos : 0 < volume (L : Set (E (n+1))) := by
    by_contra! hz
    have hzero : vol L = 0 := by
      rw [vol, measureReal_def, le_antisymm hz bot_le, ENNReal.toReal_zero]
    rw [hzero,zero_pow hn.ne', mul_zero] at hlow
    exact (pow_pos (vol_pos_of_hasOriginInInterior hK) n).not_ge hlow
  exact L.convex.addHaar_pos_iff_interior_nonempty.mp hpos

end UnifiedFlow.Image

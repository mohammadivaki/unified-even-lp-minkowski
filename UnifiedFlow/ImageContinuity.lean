module

public import UnifiedFlow.ImageExistence
public import UnifiedFlow.ImageContinuityBounds

/-! # Continuity of the curvature image with centroid normalization

We use Blaschke's selection theorem after translation. Weak continuity of
the surface area measure determines the measure of the limit. The limit
has positive volume by Minkowski's first inequality, so the centroids
converge as well. This gives the continuity assertion of Theorem 7.6.
-/

@[expose] public section
noncomputable section

open Set Metric Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff Pointwise ENNReal
open ChristoffelMinkowski ChristoffelMinkowski.Spherical RadiiFlow

namespace UnifiedFlow.Image

variable {n : ℕ} {K L : ConvexBody (Ambient n)}

open CurvatureImageIterations (PosContSphere mixedVolumeContext continuous_supportOnSphere
  supportOnSphere sphereMeasure translate translate_eq_vadd hasOriginInInterior_translate_neg
  areaMeasure_eq_withDensity_of_hasCurvatureFn hasCurvatureFn_of_areaMeasure_eq)

private theorem uniform_subseq {α : Type*} {f : α → ℝ} {F : ℕ → α → ℝ}
    (hu : TendstoUniformly F f atTop) {σ : ℕ → ℕ} (hσ : StrictMono σ) :
    TendstoUniformly (F ∘ σ) f atTop :=
  Metric.tendstoUniformly_iff.mpr fun ε hε =>
    hσ.tendsto_atTop.eventually (Metric.tendstoUniformly_iff.mp hu ε hε)

/-- We retain the factor 1/(n+1) in the two mixed volume integrals.
In the notation of Ivaki (2016), this is the factor 1/n of §2,
common to both limits on p. 2153. -/
private theorem limit_curv (hn : 0 < n) {f : PosContSphere (n+1)}
    {F : ℕ → PosContSphere (n+1)} {B : ℕ → ConvexBody (Ambient n)}
    (hB : Tendsto B atTop (𝓝 L))
    (hF : ∀ i, (mixedVolumeContext (by omega : 2 ≤ n+1)).HasCurvatureFn (B i) (F i))
    (hlim : TendstoUniformly (fun i u => F i u) (fun u => f u) atTop) :
    (mixedVolumeContext (by omega : 2 ≤ n+1)).HasCurvatureFn L f := by
  intro Q hQ
  let ctx := mixedVolumeContext (by omega : 2 ≤ n+1)
  have hl : Tendsto (fun i => ctx.V₁ (B i) Q) atTop (𝓝 (ctx.V₁ L Q)) := by
    change Tendsto (fun i => ConvexBody.mixedQuermassintegral 0 (B i) Q) atTop
      (𝓝 (ConvexBody.mixedQuermassintegral 0 L Q))
    simp_rw [CurvatureImageIterations.V₁_eq_inv_mul_integral_areaMeasure (Nat.succ_pos n)]
    exact (CurvatureImageIterations.tendsto_integral_areaMeasure
      (continuous_supportOnSphere Q) hB).const_mul _
  have hr : Tendsto (fun i => ∫ u, supportOnSphere Q u * F i u ∂sphereMeasure (n+1))
      atTop (𝓝 (∫ u, supportOnSphere Q u * f u ∂sphereMeasure (n+1))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun u => |supportOnSphere Q u| * (f u + 1)) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun i =>
        ((continuous_supportOnSphere Q).mul (F i).continuous).aestronglyMeasurable
    · filter_upwards [Metric.tendstoUniformly_iff.mp hlim 1 one_pos] with i hi
      refine Eventually.of_forall fun u => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos ((F i).pos u)]
      have h := hi u
      rw [Real.dist_eq, abs_lt] at h
      exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    · exact CurvatureImageIterations.integrable_of_continuous_sphere
        ((continuous_supportOnSphere Q).abs.mul (f.continuous.add continuous_const))
    · exact Eventually.of_forall fun u => (hlim.tendsto_at u).const_mul _
  have he : (fun i => ctx.V₁ (B i) Q) = fun i =>
      (1 / (↑(n+1) : ℝ)) * ∫ u, supportOnSphere Q u * F i u ∂sphereMeasure (n+1) :=
    funext fun i => hF i Q hQ
  rw [he] at hl
  exact tendsto_nhds_unique hl (hr.const_mul _)

set_option maxHeartbeats 650000 in
theorem tendsto (hn : 0 < n) {f : Sphere n → ℝ} {F : ℕ → Sphere n → ℝ}
    {B : ℕ → ConvexBody (Ambient n)}
    (hf : Continuous f) (hp : ∀ u, 0 < f u)
    (hfi : ∀ i, Continuous (F i)) (hpi : ∀ i u, 0 < F i u)
    (hconv : TendstoUniformly F f atTop)
    (hK : (interior (K : Set (Ambient n))).Nonempty)
    (hKi : ∀ i, (interior (B i : Set (Ambient n))).Nonempty)
    (harea : ConvexBody.areaMeasure n K = (dω n).withDensity (fun u => ENNReal.ofReal (f u)))
    (hareai : ∀ i, ConvexBody.areaMeasure n (B i) =
      (dω n).withDensity (fun u => ENNReal.ofReal (F i u)))
    (hcenter : Tendsto (fun i => center (B i)) atTop (𝓝 (center K))) :
    Tendsto B atTop (𝓝 K) := by
  have hn₂ : 2 ≤ n+1 := by omega
  let g : PosContSphere (n+1) := ⟨f,hf,hp⟩
  let G : ℕ → PosContSphere (n+1) := fun i => ⟨F i,hfi i,hpi i⟩
  obtain ⟨x,hx⟩ := hK
  have hK' : (interior (K : Set (Ambient n))).Nonempty := ⟨x,hx⟩
  choose y hy using hKi
  let N := fun i => translate (B i) (-y i)
  have hN : ∀ i, CurvatureImageIterations.HasOriginInInterior (N i) :=
    fun i => hasOriginInInterior_translate_neg (hy i)
  have hG : ∀ i, (mixedVolumeContext hn₂).HasCurvatureFn (N i) (G i) := by
    intro i
    apply hasCurvatureFn_of_areaMeasure_eq
    rw [show N i = -y i +ᵥ B i from translate_eq_vadd _ _,ConvexBody.areaMeasure_vadd]
    exact hareai i
  have hg : (mixedVolumeContext hn₂).HasCurvatureFn (translate K (-x)) g := by
    apply hasCurvatureFn_of_areaMeasure_eq
    rw [translate_eq_vadd, ConvexBody.areaMeasure_vadd]
    exact harea
  apply CurvatureImageIterations.tendsto_of_subseq_tendsto_eq
  intro σ hσ
  obtain ⟨M,hM,τ,hτ,ht⟩ := precompact hn (B := N ∘ σ) (F := G ∘ σ)
    (hasOriginInInterior_translate_neg hx) (fun i => hN (σ i)) hg
    (fun i => hG (σ i)) (uniform_subseq hconv hσ)
  let ρ := σ ∘ τ
  have hρ : StrictMono ρ := hσ.comp hτ
  have ht' : Tendsto (N ∘ ρ) atTop (𝓝 M) := ht
  have hcurv : (mixedVolumeContext hn₂).HasCurvatureFn M g :=
    limit_curv hn (F := G ∘ ρ) ht' (fun i => hG (ρ i)) (uniform_subseq hconv hρ)
  let v := center K - center M
  have he : v +ᵥ M = K := by
    refine unique hn (interior_translate hM v) hK' ?_ ?_
    · rw [ConvexBody.areaMeasure_vadd,harea]
      simpa only [Nat.add_sub_cancel,CurvatureImageIterations.sphereMeasure, g,
        PosContSphere.coe_mk] using areaMeasure_eq_withDensity_of_hasCurvatureFn hn₂ hcurv
    · rw [center_translate hM]
      dsimp only [v]
      abel
  have hw : Tendsto (fun i => y (ρ i)) atTop (𝓝 v) := by
    have hu := (hcenter.comp hρ.tendsto_atTop).sub (center_tendsto hM ht')
    refine hu.congr' (Eventually.of_forall fun i => ?_)
    change center (B (ρ i)) - center (N (ρ i)) = y (ρ i)
    rw [show N (ρ i) = -y (ρ i) +ᵥ B (ρ i) from translate_eq_vadd _ _,
      center_translate ⟨_,hy (ρ i)⟩]
    abel
  have hr := translate_tendsto hw ht'
  rw [he] at hr
  refine ⟨τ,hτ,hr.congr' (Eventually.of_forall fun i => ?_)⟩
  change y (ρ i) +ᵥ translate (B (ρ i)) (-y (ρ i)) = B (ρ i)
  rw [translate_eq_vadd, vadd_neg_vadd]

/-- Along the flow, positivity and the prescribed density are needed
only for the tail of the family. -/
theorem tendsto_of_eventually (hn : 0 < n) {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {f : Sphere n → ℝ} {F : ι → Sphere n → ℝ}
    {B : ι → ConvexBody (Ambient n)}
    (hf : Continuous f) (hp : ∀ u, 0 < f u)
    (hconv : TendstoUniformly F f l)
    (hK : (interior (K : Set (Ambient n))).Nonempty)
    (harea : ConvexBody.areaMeasure n K = (dω n).withDensity (fun u => ENNReal.ofReal (f u)))
    (hdata : ∀ᶠ i in l, Continuous (F i) ∧ (∀ u, 0 < F i u) ∧
      (interior (B i : Set (Ambient n))).Nonempty ∧
      ConvexBody.areaMeasure n (B i) = (dω n).withDensity (fun u => ENNReal.ofReal (F i u)))
    (hcenter : Tendsto (fun i => center (B i)) l (𝓝 (center K))) :
    Tendsto B l (𝓝 K) := by
  apply tendsto_iff_seq_tendsto.mpr
  intro σ hσ
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hσ.eventually hdata)
  rw [← tendsto_add_atTop_iff_nat N]
  let τ := fun i : ℕ => σ (i + N)
  have ht : Tendsto τ atTop l := hσ.comp (tendsto_add_atTop_nat N)
  have hu : TendstoUniformly (F ∘ τ) f atTop := Metric.tendstoUniformly_iff.mpr fun ε hε =>
    ht.eventually (Metric.tendstoUniformly_iff.mp hconv ε hε)
  exact tendsto hn (B := B ∘ τ) hf hp (fun i => (hN _ (Nat.le_add_left N i)).1)
    (fun i => (hN _ (Nat.le_add_left N i)).2.1) hu hK
    (fun i => (hN _ (Nat.le_add_left N i)).2.2.1) harea
    (fun i => (hN _ (Nat.le_add_left N i)).2.2.2) (hcenter.comp ht)

end UnifiedFlow.Image

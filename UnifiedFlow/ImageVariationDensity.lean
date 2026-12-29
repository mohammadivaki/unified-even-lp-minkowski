module

public import UnifiedFlow.ImageVariationScalar
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Integrating the difference quotients of the area density

The support function used for testing may vary with time. For
V₁(J(s),J(t)) the test function is fixed at t. For V₁(J(t),J(s))
we test the same difference of measures against the support of J(s).
-/

@[expose] public section
noncomputable section

open Set Filter Topology MeasureTheory

namespace UnifiedFlow.Image

variable {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] [TopologicalSpace Y] {n : ℕ} {t : ℝ}
    {h : Y → X → ℝ} {f : ℝ → C(X,ℝ)} {f' : C(X,ℝ)} {J : ℝ → Y}

theorem density_quotient (μ : Measure X) [IsFiniteMeasure μ] (d : ℝ)
    (hh : Continuous h.uncurry) (hJ : ContinuousAt J t) (hf : HasDerivAt f f' t) :
    Tendsto (fun s => ((∫ u, h (J s) u * f s u ∂μ) / d -
        (∫ u, h (J s) u * f t u ∂μ) / d) / (s-t))
      (𝓝[≠] t) (𝓝 ((∫ u, h (J t) u * f' u ∂μ) / d)) := by
  let G (q : Y × C(X,ℝ)) (u : X) := h q.1 u * q.2 u
  have hc : Continuous G.uncurry :=
    (hh.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).mul
      ((continuous_snd.comp continuous_fst).eval continuous_snd)
  have hi : Continuous (fun q => (∫ u, G q u ∂μ) / d) := by
    refine Continuous.div_const ?_ d
    rw [← continuousOn_univ]
    exact continuousOn_integral_of_compact_support isCompact_univ hc.continuousOn
      (fun _ x _ hx => (hx (mem_univ x)).elim)
  have he := (hJ.continuousWithinAt (s:={t}ᶜ)).tendsto.prodMk_nhds
    (hasDerivAt_iff_tendsto_slope.mp hf)
  refine (hi.continuousAt.tendsto.comp he).congr' (Eventually.of_forall fun s => ?_)
  have hg (b : ℝ) : Integrable (fun u => h (J s) u * f b u) μ :=
    ((hh.comp (continuous_const.prodMk continuous_id)).mul
      (f b).continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change (∫ u, h (J s) u * slope f t s u ∂μ) / d = _
  dsimp only
  rw [← sub_div,← integral_sub (hg s) (hg t)]
  have heq : (fun u => h (J s) u * slope f t s u) =
      fun u => (s-t)⁻¹ * (h (J s) u * f s u - h (J s) u * f t u) := by
    funext u
    rw [slope_def_module,smul_apply,sub_apply,smul_eq_mul]
    ring
  rw [heq,integral_const_mul]
  ring


/-- First variation for a continuous mixed volume with its integral formula. -/
theorem derivative_of_density (μ : Measure X) [IsFiniteMeasure μ] (hn : 0 < n)
    (hh : Continuous h.uncurry) {V : Y → ℝ} {M : Y → Y → ℝ}
    (cM : Continuous M.uncurry) (hM : ∀ y, M y y = V y)
    (hm : ∀ y z, V y ^ n * V z ≤ M y z ^ (n+1)) (hJ : ContinuousAt J t)
    (h₀ : 0 < V (J t))
    (ha : ∀ᶠ s in 𝓝 t, ∀ L, M (J s) L = (∫ u, h L u * f s u ∂μ) / ((n:ℝ)+1))
    (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s => V (J s)) ((∫ u, h (J t) u * f' u ∂μ) / (n:ℝ)) t := by
  have hj : Tendsto J (𝓝 t) (𝓝 (J t)) := hJ
  have hc {U W : ℝ → Y} (hu : Tendsto U (𝓝 t) (𝓝 (J t)))
      (hw : Tendsto W (𝓝 t) (𝓝 (J t))) :
      Tendsto (fun s => M (U s) (W s)) (𝓝 t) (𝓝 (V (J t))) := by
    rw [← hM]
    exact cM.continuousAt.tendsto.comp (hu.prodMk_nhds hw)
  have hv : ContinuousAt (fun s => V (J s)) t :=
    (hc hj hj).congr' (Eventually.of_forall fun s => hM _)
  refine squeeze_volume hn hv h₀ (hc hj tendsto_const_nhds) (hc tendsto_const_nhds hj)
    (fun s => hm _ _) (fun s => hm _ _) ?_ ?_
  · refine (density_quotient μ ((n:ℝ)+1) hh (J:=fun _ => J t) continuousAt_const hf).congr' ?_
    filter_upwards [ha.filter_mono nhdsWithin_le_nhds] with s hs
    rw [← hM,hs,ha.self_of_nhds]
  · refine (density_quotient μ ((n:ℝ)+1) hh hJ hf).congr' ?_
    filter_upwards [ha.filter_mono nhdsWithin_le_nhds] with s hs
    rw [← hM,hs,ha.self_of_nhds]

/-- Evaluate the volume variation when the derivative of the density is
a linear combination of the densities of the two bodies. -/
theorem density_linear (μ : Measure X) [IsFiniteMeasure μ]
    {g q b b' : X → ℝ} {a d : ℝ} (n : ℕ) (hg : Continuous g) (hq : Continuous q)
    (hb : Continuous b) (hd : ∀ u, b' u = a * b u + d * (q u - b u)) :
    (∫ u, g u * b' u ∂μ) / (n:ℝ) = ((n:ℝ)+1) / n *
      (a * ((∫ u, g u * b u ∂μ) / ((n:ℝ)+1)) +
        d * ((∫ u, g u * q u ∂μ) / ((n:ℝ)+1) - (∫ u, g u * b u ∂μ) / ((n:ℝ)+1))) := by
  have h₁ : Integrable (fun u => g u * b u) μ :=
    (hg.mul hb).integrable_of_hasCompactSupport (μ:=μ) (HasCompactSupport.of_compactSpace _)
  have h₂ : Integrable (fun u => g u * q u) μ :=
    (hg.mul hq).integrable_of_hasCompactSupport (μ:=μ) (HasCompactSupport.of_compactSpace _)
  have he : (fun u => g u * b' u) =
      fun u => a * (g u * b u) + d * (g u * q u - g u * b u) := by
    funext u
    rw [hd]
    ring
  have h₃ : Integrable (fun u => g u * q u - g u * b u) μ := h₂.sub h₁
  rw [he,integral_add (h₁.const_mul a) (h₃.const_mul d),
    integral_const_mul,integral_const_mul,integral_sub h₂ h₁]
  have hr : ((n:ℝ)+1) ≠ 0 := by positivity
  field_simp

end UnifiedFlow.Image

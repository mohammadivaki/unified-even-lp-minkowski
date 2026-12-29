module
public import UnifiedFlow.BoundsInterior
public import PaperLib.Geometry.Convex.Blaschke
public import PaperLib.Geometry.Convex.SteinerPoint
public import TauCeti.Analysis.Convex.Measure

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

def profile (K : ConvexBody (Ambient n)) : Profile n :=
  fun u => K.innerSupportFun u.val

theorem profile_eq (hs : Support.IsSupport K s) : profile K = s := by
  funext u
  refine le_antisymm (ConvexBody.innerSupportFun_le_iff.mpr (fun x hx => hs.inner_le hx u)) ?_
  obtain ⟨x,hx,he⟩ := (hs u).1
  rw [← he]
  exact ConvexBody.inner_le_innerSupportFun _ hx

theorem profile_cont (K : ConvexBody (Ambient n)) : Continuous (profile K) :=
  K.lipschitzWith_innerSupportFun.continuous.comp continuous_subtypeVal

theorem profile_joint (n : ℕ) :
    Continuous (Function.uncurry (profile (n := n))) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨K,u⟩
  let f := fun z : ConvexBody (Ambient n) × Sphere n => profile z.1 z.2
  let g := fun z : ConvexBody (Ambient n) × Sphere n => profile K z.2
  have ht : Tendsto (fun z => f z - g z) (𝓝 (K,u)) (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    have hh : Tendsto (fun z : ConvexBody (Ambient n) × Sphere n => dist z.1 K)
        (𝓝 (K,u)) (𝓝 0) := by
      simpa using (continuous_fst.dist (continuous_const (y := K))).tendsto (K,u)
    exact squeeze_zero (fun _ => abs_nonneg _) (fun z =>
      z.1.abs_innerSupportFun_sub_le_dist K (y := z.2.val) (by simp [norm_eq_of_mem_sphere])) hh
  have hg : Tendsto g (𝓝 (K,u)) (𝓝 (profile K u)) :=
    ((profile_cont K).comp continuous_snd).tendsto _
  change Tendsto f (𝓝 (K,u)) (𝓝 (profile K u))
  simpa only [sub_add_cancel,zero_add] using ht.add hg

/-- If the origin lies on the boundary, a direction normal there can be
chosen to have positive scalar product with every unit normal there. -/
theorem separating_normal (hi : (interior (K : Set (Ambient n))).Nonempty)
    {w : Sphere n} (hw : profile K w ≤ 0) :
    ∃ (v : Sphere n) (δ : ℝ), 0 < δ ∧ profile K v ≤ 0 ∧
      ∀ u : Sphere n, ⟪u.val,v.val⟫ ≤ 0 → 2*δ ≤ profile K u := by
  obtain ⟨z,hz⟩ := hi
  obtain ⟨r,hr,hB⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (mem_interior_iff_mem_nhds.mp hz)
  let N := {x : Ambient n | K.innerSupportFun x ≤ 0}
  have hn : N.Nonempty := ⟨w.val,hw⟩
  have hclosed : IsClosed N :=
    isClosed_le K.lipschitzWith_innerSupportFun.continuous continuous_const
  have hconv : Convex ℝ N := by
    intro x hx y hy a b ha hb _
    apply le_trans (ConvexBody.innerSupportFun_add_le K _ _)
    rw [K.innerSupportFun_smul_of_nonneg x ha,K.innerSupportFun_smul_of_nonneg y hb]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hx)
      (mul_nonpos_of_nonneg_of_nonpos hb hy)
  obtain ⟨v,hv,he⟩ := exists_norm_eq_iInf_of_complete_convex hn hclosed.isComplete hconv (-z)
  have hpos (u : Sphere n) (hu : profile K u ≤ 0) : 0 < ⟪u.val,v⟫ := by
    have hm : v + u.val ∈ N := (K.innerSupportFun_add_le _ _).trans (add_nonpos hv hu)
    have h := (norm_eq_iInf_iff_real_inner_le_zero hconv hv).mp he _ hm
    rw [add_sub_cancel_left,inner_sub_left,inner_neg_left] at h
    have hz' : z + r • u.val ∈ K := hB (by
      rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,norm_eq_of_mem_sphere,
        Real.norm_eq_abs,abs_of_pos hr,mul_one])
    have hl := (ConvexBody.inner_le_innerSupportFun u.val hz').trans hu
    rw [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere]
      at hl
    rw [real_inner_comm]
    linarith
  have hv₀ : v ≠ 0 := by
    intro h
    have h' := hpos w hw
    simp [h] at h'
  have hvn := norm_pos_iff.mpr hv₀
  let y : Sphere n := ⟨‖v‖⁻¹ • v,by simp [norm_smul,hvn.ne']⟩
  have hy : profile K y ≤ 0 := by
    change K.innerSupportFun (‖v‖⁻¹ • v) ≤ 0
    rw [K.innerSupportFun_smul_of_nonneg v (by positivity)]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hv
  let H := {u : Sphere n | ⟪u.val,y.val⟫ ≤ 0}
  have hc : IsClosed H := isClosed_le (continuous_subtypeVal.inner continuous_const) continuous_const
  have hne : H.Nonempty := ⟨-y,by
    simp [H,coe_neg_sphere,inner_neg_left,norm_eq_of_mem_sphere]⟩
  obtain ⟨u,hu,hm⟩ := hc.isCompact.exists_isMinOn hne (profile_cont K).continuousOn
  have hp : 0 < profile K u := by
    by_contra! h
    change ⟪u.val,‖v‖⁻¹ • v⟫ ≤ 0 at hu
    rw [real_inner_smul_right] at hu
    exact (mul_pos (inv_pos.mpr hvn) (hpos u h)).not_ge hu
  refine ⟨y,profile K u / 2,half_pos hp,hy,fun x hx => ?_⟩
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact hm (show x ∈ H from hx)


variable {v : Sphere n} {δ : ℝ} {g : ℝ → ℝ}

private def refl (v : Sphere n) := (ℝ ∙ v.val)ᗮ.reflection

private def flip (v : Sphere n) := Newton.sphereIso (refl v)

private theorem flip_inner (v u : Sphere n) :
    ⟪(flip v u).val,v.val⟫ = -⟪u.val,v.val⟫ := by
  have he : refl v v.val = -v.val := Submodule.reflection_orthogonalComplement_singleton_eq_neg _
  have h := (refl v).inner_map_map u.val v.val
  rw [he,inner_neg_right] at h
  exact neg_eq_iff_eq_neg.mp h

private theorem flip_le (hv : profile K v ≤ 0) {u : Sphere n} (hu : 0 ≤ ⟪u.val,v.val⟫) :
    profile K u ≤ profile K (flip v u) := by
  have he : (flip v u).val = u.val - (2 * ⟪u.val,v.val⟫) • v.val := by
    change refl v u.val = _
    unfold refl
    rw [Submodule.reflection_orthogonal_apply,Submodule.reflection_singleton_apply,two_smul,
      norm_eq_of_mem_sphere,RCLike.ofReal_real_eq_id,id_eq,one_pow,div_one,real_inner_comm v.val,
      two_mul,add_smul]
    abel
  apply ConvexBody.innerSupportFun_le_iff.mpr
  intro x hx
  have hxv := (ConvexBody.inner_le_innerSupportFun v.val hx).trans hv
  refine le_trans ?_ (ConvexBody.inner_le_innerSupportFun (flip v u).val hx)
  rw [he,inner_sub_right,real_inner_smul_right]
  linarith [mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 2 * ⟪u.val,v.val⟫) hxv]

/-- Test the first moment by a continuous truncation of the power. -/
def test (v : Sphere n) (δ : ℝ) (g : ℝ → ℝ) (s : Profile n) : Profile n :=
  fun u => ⟪u.val,v.val⟫ * g (max δ (s u))

theorem test_cont (v : Sphere n) (hδ : 0 < δ) (hg : ContinuousOn g (Ioi 0))
    (hs : Continuous s) : Continuous (test v δ g s) :=
  (continuous_subtypeVal.inner continuous_const).mul
    (hg.comp_continuous (continuous_const.max hs)
      (fun _ => hδ.trans_le (le_max_left _ _)))

/-- If K has a supporting hyperplane through the origin, the
reflected pair has nonnegative contribution, strictly positive near v. -/
theorem reflected_test_pos (hv : profile K v ≤ 0)
    (hδ : 0 < δ) (hopp : δ < profile K (-v)) (hg : ContinuousOn g (Ioi 0))
    (hmono : StrictAntiOn g (Ioi 0)) :
    0 < ∫ u, test v δ g (profile K) u ∂dω n := by
  let f := test v δ g (profile K)
  have hc : Continuous f := test_cont _ hδ hg (profile_cont _)
  have hc' : Continuous (fun u => f u + f (flip v u)) := hc.add (hc.comp (flip v).continuous)
  have he (u) : f u + f (flip v u) =
      ⟪u.val,v.val⟫ * (g (max δ (profile K u)) - g (max δ (profile K (flip v u)))) := by
    unfold f test
    rw [flip_inner,mul_sub,neg_mul,sub_eq_add_neg]
  have hb (u : Sphere n) (hu : 0 ≤ ⟪u.val,v.val⟫) : 0 ≤ f u + f (flip v u) := by
    rw [he]
    apply mul_nonneg hu
    apply sub_nonneg.mpr
    exact hmono.antitoneOn (hδ.trans_le (le_max_left _ _)) (hδ.trans_le (le_max_left _ _))
      (max_le_max le_rfl (flip_le hv hu))
  have hn (u : Sphere n) : 0 ≤ f u + f (flip v u) := by
    rcases le_total 0 ⟪u.val,v.val⟫ with h|h
    · exact hb u h
    · have h' := hb (flip v u) (by rw [flip_inner]; exact neg_nonneg.mpr h)
      have hi : flip v (flip v u) = u :=
        Subtype.ext (Submodule.reflection_reflection _ _)
      rwa [hi,add_comm] at h'
  have hpos : 0 < f v + f (flip v v) := by
    have hi : flip v v = -v := Subtype.ext (Submodule.reflection_orthogonalComplement_singleton_eq_neg _)
    rw [he,real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere,one_pow,one_mul,hi,
      max_eq_left (hv.trans hδ.le),max_eq_right hopp.le]
    exact sub_pos.mpr (hmono hδ (hδ.trans hopp) hopp)
  have h := integral_pos_of_integrable_nonneg_ne_zero (μ := dω n)
    hc' (int_of_cont hc') hn hpos.ne'
  have hi : Integrable (fun u => f (flip v u)) (dω n) := int_of_cont (hc.comp (flip v).continuous)
  have heq : (∫ u, f (flip v u) ∂dω n) = ∫ u, f u ∂dω n :=
    (Newton.sphereIso_preserving (refl v)).integral_comp (flip v).measurableEmbedding f
  rw [integral_add (int_of_cont hc) hi,heq] at h
  change 0 < (∫ u, f u ∂dω n) + (∫ u, f u ∂dω n) at h
  change 0 < ∫ u, f u ∂dω n
  linarith


theorem test_integral_cont (v : Sphere n) (hδ : 0 < δ) (hg : ContinuousOn g (Ioi 0)) :
    Continuous (fun K : ConvexBody (Ambient n) => ∫ u, test v δ g (profile K) u ∂dω n) := by
  let F := fun K : ConvexBody (Ambient n) => test v δ g (profile K)
  have hc : Continuous (Function.uncurry F) :=
    ((continuous_subtypeVal.comp continuous_snd).inner continuous_const).mul
      (hg.comp_continuous (continuous_const.max (profile_joint _))
        (fun _ => hδ.trans_le (le_max_left _ _)))
  simpa only [setIntegral_univ] using
    (continuous_parametric_integral_of_continuous (μ := dω n) hc isCompact_univ)

/-- At a center, truncating only in the positive hemisphere can only
decrease the integral of a decreasing weight. -/
theorem centered_test_nonpos (hδ : 0 < δ) (hg : ContinuousOn g (Ioi 0))
    (hmono : StrictAntiOn g (Ioi 0)) (hs : Continuous s) (hpos : ∀ u, 0 < s u)
    (hm : (∫ u : Sphere n, ⟪u.val,v.val⟫ * g (s u) ∂dω n) = 0)
    (hopp : ∀ u : Sphere n, ⟪u.val,v.val⟫ ≤ 0 → δ ≤ s u) :
    (∫ u, test v δ g s u ∂dω n) ≤ 0 := by
  have hc : Continuous (fun u : Sphere n => ⟪u.val,v.val⟫ * g (s u)) :=
    (continuous_subtypeVal.inner continuous_const).mul (hg.comp_continuous hs hpos)
  refine le_trans ?_ hm.le
  apply integral_mono (int_of_cont (test_cont v hδ hg hs)) (int_of_cont hc)
  intro u
  change ⟪u.val,v.val⟫ * g (max δ (s u)) ≤ ⟪u.val,v.val⟫ * g (s u)
  rcases le_total ⟪u.val,v.val⟫ 0 with h|h
  · rw [max_eq_right (hopp u h)]
  exact mul_le_mul_of_nonneg_left (hmono.antitoneOn (hpos u)
    (hδ.trans_le (le_max_left _ _)) (le_max_right _ _)) h

end Bounds
end UnifiedFlow

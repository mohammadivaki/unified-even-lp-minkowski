module

public import UnifiedFlow.GRWLemma
public import RadiiFlow.EstimatesRate
public import RadiiFlow.Variation

@[expose] public section
noncomputable section
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

open RadiiFlow
namespace UnifiedFlow
open Parabolic Estimates Homotopy Spherical.Newton
namespace Lower
variable {n : ℕ} {p a b t T : ℝ} {D : Set ℝ} {φ : Profile n} {z : ℝ → Spherical.Space n}
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 180000

def F (p : ℝ) (φ : Profile n) (z : ℝ → Spherical.Space n) (t : ℝ) (u : Sphere n) :=
  RadiiFlow.speed p (φ u) (supp z t u) (dens n z t u)

/-- Reciprocal of the auxiliary function in the proof of Lemma 6. -/
def J (p b : ℝ) (φ : Profile n) (z : ℝ → Spherical.Space n) (w : ℝ × Sphere n) :=
  (2*b - supp z w.1 w.2) / F p φ z w.1 w.2

theorem positive (hf : ExpandsOn n p φ D (supp z) (dens n z)) (ht : t ∈ D)
    (hp : ∀ u, 0 < φ u) (u : Sphere n) : 0 < F p φ z t u :=
  mul_pos (mul_pos (hp _) (Real.rpow_pos_of_pos ((hf t ht).2 u).1 _))
    ((hf t ht).1.pos le_rfl _)

private theorem slice_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {y : ℝ → E} {v : E} (S : E →L[ℝ] C(Sphere n, ℝ)) (hy : HasDerivAt y v t) (u : Sphere n) :
    HasDerivAt (fun s => S (y s) u) (S v u) t :=
  (ContinuousMap.evalCLM (M := ℝ) ℝ u).hasFDerivAt.comp_hasDerivAt t
    (S.hasFDerivAt.comp_hasDerivAt t hy)

/-- Inequality (3-1) in a principal direction, followed by contraction
against the derivative of the determinant. -/
theorem contact (hn : 0 < n) (hf : ExpandsOn n p φ D (supp z) (dens n z))
    (ht : t ∈ interior D) (hz : DifferentiableAt ℝ z t) (u : Sphere n)
    (hp : ∀ u, 0 < φ u) (hb : 0 < b) (hu : supp z t u ≤ b)
    (hm : ∀ v, J p b φ z (t,v) ≤ J p b φ z (t,u)) :
    ∃ d, HasDerivAt (fun s => dens n z s u) d t ∧
      -((n:ℝ) * dens n z t u) ≤ J p b φ z (t,u) * d := by
  let c := J p b φ z (t,u)
  have he (v) : J p b φ z (t,v) * F p φ z t v = 2*b - supp z t v :=
    div_mul_cancel₀ _ (positive hf (interior_subset ht) hp v).ne'
  have hc : 0 < c := div_pos (by linarith) (positive hf (interior_subset ht) hp u)
  have hmin (v) : -c * F p φ z t v - supp z t v ≤ -c * F p φ z t u - supp z t u := by
    have hh := mul_le_mul_of_nonneg_right (hm v) (positive hf (interior_subset ht) hp v).le
    rw [he v] at hh
    unfold c
    linarith [he u]
  obtain ⟨B,hB,hb',hs⟩ := GRW.slice_of_density (hf t (interior_subset ht)).1
    (fun u => ((hf t (interior_subset ht)).2 u).1)
  let f := extend (Spherical.Space.S n (deriv z t))
  have heq : F p φ z t = fun v => f v.val := by
    funext v
    have hw : HasDerivAt (fun s => supp z s v) (Spherical.Space.S n (deriv z t) v) t :=
      slice_deriv (E := Spherical.Space n) (Spherical.Space.S n) hz.hasDerivAt v
    unfold f
    rw [extend_dir]
    exact (((hf t (interior_subset ht)).2 v).2.hasDerivAt (mem_interior_iff_mem_nhds.mp ht)).unique hw
  have hw (i) : -(B.radii u i) ≤ c * component B f u i := by
    have hg := component_radius B B.smooth u i
    rw [component_at_principal] at hg
    have hg' : B.s = extend (Spherical.Space.S n (z t)) := hb'
    simp only [hg',extend_dir] at hg
    have hk := component_radius B (Spherical.Space.smooth (deriv z t)) u i
    rw [heq] at hmin
    have h := radius_difference (radius_scale (-c) hk) hg hmin
    have h' := he u
    rw [heq] at h'
    change c * f u.val = _ at h'
    change -c * component B f u i ≤ B.radii u i + (-c * f u.val - supp z t u) at h
    linarith
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  change n = k + 1 at hk
  have hd := density_evolution B hb' hz.hasDerivAt k 0 u
  simp only [zero_smul,add_zero,zero_mul,sub_zero] at hd
  rw [← hk] at hd
  refine ⟨_,hd,?_⟩
  have hi := derivative_mono hk.ge (hB u) (v := (-1:ℝ) • B.radii u)
    (w := c • component B f u) (fun i => by simpa using hw i)
  have hi' := div_le_div_of_nonneg_right hi (by positivity : 0 ≤ (n.choose (k+1) : ℝ))
  rw [radial_derivative,map_smul,smul_eq_mul,mul_div_assoc,← coeff_sum,← hk,hs] at hi'
  have hn' : (n:ℝ) = k+1 := by exact_mod_cast hk
  rw [neg_one_mul,neg_mul,← hn'] at hi'
  exact hi'


def loss (n : ℕ) (p a b : ℝ) := (n:ℝ) + |2-p| * (2*b/a)

theorem scalar {h s : ℝ → ℝ} {d f : ℝ} (hh : 0 < h t) (hs : 0 < s t)
    (h₁ : HasDerivAt h (RadiiFlow.speed p f (h t) (s t)) t) (h₂ : HasDerivAt s d t)
    (hv : 0 < RadiiFlow.speed p f (h t) (s t)) (b : ℝ) :
    let v := fun r => RadiiFlow.speed p f (h r) (s r)
    HasDerivAt (fun r => (2*b-h r)/v r)
      (-1 - (2-p) * ((2*b-h t)/h t) - ((2*b-h t)/v t)*d/s t) t := by
  intro v
  have hd : HasDerivAt v (v t * ((2-p)*v t/h t+d/s t)) t := by
    apply (((h₁.rpow_const (p:=2-p) (Or.inl hh.ne')).const_mul f).mul h₂).congr_deriv
    rw [Real.rpow_sub_one hh.ne']
    unfold v RadiiFlow.speed
    field_simp
  change 0 < v t at hv
  change HasDerivAt h (v t) t at h₁
  apply ((h₁.const_sub (2*b)).div hd hv.ne').congr_deriv
  field_simp
  ring

theorem derivative (hn : 0 < n) (hf : ExpandsOn n p φ D (supp z) (dens n z))
    (ht : t ∈ interior D) (hz : DifferentiableAt ℝ z t) (u : Sphere n)
    (hp : ∀ u, 0 < φ u) (ha : 0 < a) (hu : supp z t u ∈ Icc a b)
    (hm : ∀ v, J p b φ z (t,v) ≤ J p b φ z (t,u)) :
    ∃ d, HasDerivAt (fun s => J p b φ z (s,u)) d t ∧ d ≤ loss n p a b := by
  have hh := ha.trans_le hu.1
  have hb := hh.trans_le hu.2
  obtain ⟨d,hd,h⟩ := contact hn hf ht hz u hp hb hu.2 hm
  obtain ⟨hs,h₀⟩ := hf t (interior_subset ht)
  have he := (h₀ u).2.hasDerivAt (mem_interior_iff_mem_nhds.mp ht)
  have hs' := hs.pos le_rfl u
  refine ⟨_,scalar (h:=fun s => supp z s u) (s:=fun s => dens n z s u) (t:=t) (f:=φ u) (p:=p) hh hs' he hd (positive hf (interior_subset ht) hp u) b,?_⟩
  have hu' : 0 ≤ (2*b-supp z t u)/supp z t u := div_nonneg (by linarith [hu.2]) hh.le
  have hu'' : (2*b-supp z t u)/supp z t u ≤ 2*b/a :=
    div_le_div₀ (by positivity) (by linarith) ha hu.1
  have hx := mul_le_mul (neg_le_abs (2-p)) hu'' hu' (abs_nonneg _)
  have hy : -(n:ℝ) ≤ J p b φ z (t,u) * d / dens n z t u :=
    (le_div_iff₀ hs').mpr (by rwa [neg_mul])
  change -1 - (2-p) * ((2*b-supp z t u)/supp z t u) - J p b φ z (t,u)*d/dens n z t u ≤ _
  unfold loss
  linarith


theorem reciprocal (hn : 0 < n) (hT : 0 < T)
    (hf : ExpandsOn n p φ (Icc 0 T) (supp z) (dens n z))
    (cp : Continuous φ) (hp : ∀ u, 0 < φ u)
    (hc : ContinuousOn z (Icc 0 T)) (hd : DifferentiableOn ℝ z (Ioo 0 T))
    (ha : 0 < a) (hh : ∀ t ∈ Icc 0 T, ∀ u, supp z t u ∈ Icc a b) :
    ∃ B : ℝ, 0 < B ∧ (∃ x, B = J p b φ z (0,x)) ∧
      ∀ t ∈ Icc 0 T, ∀ u, J p b φ z (t,u) ≤ loss n p a b * t + B := by
  let : Nonempty (Sphere n) := directions_nonempty _
  have h₀ : (0:ℝ) ∈ Icc 0 T := left_mem_Icc.mpr hT.le
  let K := slab (Sphere n) T
  have cz : ContinuousOn (fun q : ℝ × Sphere n => (z q.1,q.2)) K :=
    (hc.comp (s := K) continuous_fst.continuousOn (fun _ hw => hw.1)).prodMk continuous_snd.continuousOn
  have ch : ContinuousOn (supp z).uncurry K :=
    (RadiiFlow.Orbit.joint (RadiiFlow.Orbit.Model n hn)).1.comp_continuousOn cz
  have cs : ContinuousOn (dens n z).uncurry K :=
    (RadiiFlow.Orbit.joint (RadiiFlow.Orbit.Model n hn)).2.comp_continuousOn cz
  have cv : ContinuousOn (F p φ z).uncurry K :=
    ((cp.comp continuous_snd).continuousOn.mul (ch.rpow_const (fun w hw =>
      Or.inl ((hf _ hw.1).2 w.2).1.ne'))).mul cs
  have cj : ContinuousOn (J p b φ z) K := (continuousOn_const.sub ch).div cv
    (fun w hw => (positive hf hw.1 hp _).ne')
  let L := loss n p a b
  let G := fun q : ℝ × Sphere n => J p b φ z q - L*q.1
  have cg : ContinuousOn G K := cj.sub (continuousOn_const.mul continuous_fst.continuousOn)
  have c₀ : Continuous (fun u => J p b φ z (0,u)) :=
    cj.comp_continuous (continuous_const.prodMk continuous_id) (fun u => ⟨h₀,mem_univ _⟩)
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMaxOn univ_nonempty c₀.continuousOn
  let B := J p b φ z (0,x)
  have hB : 0 < B := div_pos (by linarith [(hh 0 h₀ x).1,(hh 0 h₀ x).2]) (positive hf h₀ hp x)
  refine ⟨B,hB,⟨x,rfl⟩,?_⟩
  have hs (s) (hst : s ∈ Ico 0 T) (u) : G (s,u) ≤ B := by
    have hg := cg.mono (prod_mono_left (Icc_subset_Icc_right hst.2.le))
    refine upper_barrier (F := G) (T := s) hg (fun v => ?_) ?_ (s,u) ⟨⟨hst.1,le_rfl⟩,mem_univ _⟩
    · simp only [G,mul_zero,sub_zero]
      exact hx (mem_univ v)
    intro r hr v hm _
    have ht : r ∈ Ioo 0 T := ⟨hr.1,hr.2.trans_lt hst.2⟩
    have hm' (w) : J p b φ z (r,w) ≤ J p b φ z (r,v) :=
      (sub_le_sub_iff_right (L*r)).mp (hm w)
    obtain ⟨d,h₁,h₂⟩ := derivative hn hf (by rwa [interior_Icc])
      (hd.differentiableAt (isOpen_Ioo.mem_nhds ht)) v hp ha (hh r (Ioo_subset_Icc_self ht) v) hm'
    refine ⟨_,(h₁.sub ((hasDerivAt_id' r).const_mul L)).hasDerivWithinAt,?_⟩
    rw [mul_one]
    exact sub_nonpos.mpr h₂
  intro t ht u
  have cg' : ContinuousOn (fun s => G (s,u)) (Icc 0 T) :=
    cg.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ h => ⟨h,mem_univ _⟩)
  have hm : G (t,u) ≤ B := by
    have hcl := cg'.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a:=B))
    have hmem : t ∈ closure (Ico 0 T) := by rwa [closure_Ico hT.ne]
    exact (closure_minimal (s := Ico 0 T) (t := Icc 0 T ∩ (fun s => G (s,u)) ⁻¹' Iic B)
      (fun s h => ⟨Ico_subset_Icc_self h, hs s h u⟩) hcl hmem).2
  exact (sub_le_iff_le_add'.mp hm)

end Lower

open Lower

/-- Lemma 6. The estimate for the reciprocal auxiliary function is
integrated from time zero to time t in Lower.reciprocal. -/
theorem lemma_6 {n : ℕ} {p a b T : ℝ} {φ : Profile n} {z : ℝ → Spherical.Space n}
    (hn : 0 < n) (hT : 0 < T)
    (hf : ExpandsOn n p φ (Icc 0 T) (supp z) (dens n z))
    (cp : Continuous φ) (hp : ∀ u, 0 < φ u)
    (hc : ContinuousOn z (Icc 0 T)) (hd : DifferentiableOn ℝ z (Ioo 0 T))
    (ha : 0 < a) (hh : ∀ t ∈ Icc 0 T, ∀ u, supp z t u ∈ Icc a b) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc 0 T, ∀ u, (dens n z t u)⁻¹ ≤ C := by
  obtain ⟨B,hB,⟨v,_⟩,h⟩ := reciprocal hn hT hf cp hp hc hd ha hh
  have hr := hh 0 (left_mem_Icc.mpr hT.le) v
  have hab := hr.1.trans hr.2
  have hb := ha.trans_le hab
  obtain ⟨_,Q,_,hQ,hq⟩ := weight_bounds (2-p) ha hab cp hp
  have hl : 0 ≤ loss n p a b := by unfold loss; positivity
  refine ⟨(loss n p a b*T+B)*Q/b,by positivity,?_⟩
  intro t ht u
  have h₁ := (h t ht u).trans (add_le_add_left (mul_le_mul_of_nonneg_left ht.2 hl) _)
  have he := (div_le_iff₀ (positive hf ht hp u)).mp h₁
  have hv := (hh t ht u).2
  have hs := (hf t ht).1.pos le_rfl u
  have hu := (hq u _ (hh t ht u)).2
  have h₂ : b ≤ (loss n p a b*T+B)*Q*dens n z t u := by
    refine (show b ≤ 2*b-supp z t u by linarith).trans (he.trans ?_)
    unfold F RadiiFlow.speed
    rw [mul_assoc (loss n p a b*T+B) Q]
    gcongr
  rw [inv_eq_one_div,div_le_div_iff₀ hs hb,one_mul]
  exact h₂

end UnifiedFlow

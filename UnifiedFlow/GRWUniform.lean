module

public import UnifiedFlow.GRWMaximum
public import RadiiFlow.EstimatesComparison

/-! # The bounds for all principal curvatures -/

@[expose] public section
noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open RadiiFlow RadiiFlow.Estimates RadiiFlow.Estimates.Least RadiiFlow.Gauss
open RadiiFlow.EvolutionTensor Spherical.Newton Homotopy Parabolic

namespace UnifiedFlow.GRW



variable {n : ℕ} {D : Set ℝ} {z : ℝ → Spherical.Space n} {X : ℝ → Body n}
    {p a b A d N t : ℝ} {f : Spherical.Space n} {η : ℝ → ℝ} (u : Directions n)

theorem slice_of_density (h : HasDensity n (supp z t) (dens n z t))
    (hp : ∀ u, 0 < supp z t u) :
    ∃ B : Body n, B.Strict ∧ B.s = Spatial.extSupport (z t) ∧
      ∀ u, sigma n (B.radii u) = dens n z t u := by
  choose r hr he using h
  let B : Body n := {
    s := Spherical.extend (Spherical.Space.S n (z t))
    smooth := Spherical.Space.smooth (z t)
    positive := fun u => by rw [extend_dir]; exact hp u
    radii := fun u => r u ∘ Tuple.sort (r u)
    ordered := fun u => Tuple.monotone_sort _
    principal := fun u => by
      simp only [extend_dir]
      exact ((hr u).reorder (Tuple.sort _)).2 }
  refine ⟨B,fun u _ => (hr u).1 _,rfl,fun u => ?_⟩
  change sigma n (fun i => r u ((Tuple.sort (r u)) i)) = dens n z t u
  rw [← he u, sigma, sigma, pk_perm n (r u) (Tuple.sort (r u))]

theorem slices_of_density (h₀ : 0 ∈ D)
    (h : ∀ t ∈ D, HasDensity n (supp z t) (dens n z t))
    (hp : ∀ t ∈ D, ∀ u, 0 < supp z t u) : ∃ X, Slices z D X := by
  obtain ⟨B,_⟩ := slice_of_density (h _ h₀) (hp _ h₀)
  have he (t : ℝ) : ∃ Y : Body n, t ∈ D → Y.Strict ∧ Y.s = Spatial.extSupport (z t) ∧
      ∀ u, sigma n (Y.radii u) = dens n z t u := by
    by_cases ht : t ∈ D
    · obtain ⟨Y,hY⟩ := slice_of_density (h t ht) (hp t ht)
      exact ⟨Y,fun _ => hY⟩
    exact ⟨B,fun h => False.elim (ht h)⟩
  choose X hX using he
  exact ⟨X,fun t ht => (hX t ht).1,fun t ht => (hX t ht).2.1,fun t ht => (hX t ht).2.2⟩

theorem Slices.principal (hx : Slices z D X) (ht : t ∈ D) :
    PrincipalRadii (supp z t) u ((X t).radii u) := by
  refine ⟨hx.strict _ ht _,?_⟩
  have he := (X t).principal u
  simp only [hx.graph t ht,Spatial.extSupport,extend_dir] at he
  exact he

theorem inverse_of_norm (hn : 0 < n) (hx : Slices z D X)
    (ht : t ∈ D) (r : Fin n → ℝ) (hr : PrincipalRadii (supp z t) u r)
    {d L : ℝ} (hL : 0 < L) (hd : 0 < d) (hs : dens n z t u ≤ d)
    (hc : curvatureSq X (t,u) ≤ L) :
    ∀ i, (r i)⁻¹ ∈ Icc (((n:ℝ)/n)*((L+1)⁻¹)^(n-1)/d) (L+1) := by
  have hR := hx.principal u ht
  have hm : ∀ w, supp z t w - supp z t w ≤ supp z t u - supp z t u := by simp
  have hk (i : Fin n) : (r i)⁻¹ ≤ L+1 := by
    let j := (Tuple.sort r).symm i
    let a := (Tuple.sort ((X t).radii u)) j
    have he : r i = (X t).radii u a := by
      apply le_antisymm
      · simpa [j,a] using hr.compare hR hm j
      · simpa [j,a] using hR.compare hr hm j
    rw [he]
    change κ (X t) u a ≤ L+1
    have hs' := (W_le (κ (X t) u) a).trans hc
    linarith only [hs',sq_nonneg (κ (X t) u a - 1/2)]
  have heq : sigma n r ≤ dens n z t u := by
    rw [← hx.density _ ht,sigma,sigma,← pk_perm n r (Tuple.sort r),
      ← pk_perm n ((X t).radii u) (Tuple.sort ((X t).radii u))]
    refine div_le_div_of_nonneg_right (pk_mono n (fun i => (hr.1 _).le) ?_) (by positivity)
    intro i
    simpa only [sub_self,add_zero] using hr.compare hR hm i
  exact curvature_bounds hn le_rfl (by positivity : 0 < L+1) hd hr.1 hk (heq.trans hs)

theorem uniform (hn : 0 < n) (hx : Slices z D X) (hf : Motion z p f η D)
    (hφ : ∀ v, 0 < Spherical.Space.S n f v)
    (hD : Convex ℝ D) (h₀ : 0 ∈ D) (hi : ∀ s ∈ D, 0 < s → s ∈ interior D)
    (hc : ContinuousOn z D) (hd : DifferentiableOn ℝ z (interior D))
    (ha : 0 < a) (hA : 0 < A) (hN : 0 ≤ N)
    (he : ∀ t ∈ D, 0 ≤ t → η t ≤ N)
    (hh : ∀ t ∈ D, 0 ≤ t → ∀ u,
      supp z t u ∈ Icc a b ∧ dens n z t u ∈ Icc A d) :
    ∃ L : ℝ, 0 < L ∧ ∀ t ∈ D, 0 ≤ t → ∀ u, curvatureSq X (t,u) ≤ L := by
  obtain ⟨v⟩ := directions_nonempty n
  have hab := (hh _ h₀ le_rfl v).1.1.trans (hh _ h₀ le_rfl v).1.2
  obtain ⟨q,_,hq,_,hw⟩ := weight_bounds (2-p) ha hab (Spherical.Space.S n f).continuous hφ
  refine logarithmic_bound (b:=b) hn hx hf hφ hD h₀ hi hc hd ha (mul_pos hq hA) hA hN he ?_
  intro t ht ht₀ u
  obtain ⟨hs,hσ⟩ := hh _ ht ht₀ u
  have hw' := (hw u _ hs).1
  refine ⟨hs,hσ.1,?_⟩
  rw [← speed_eq u hx ht]
  exact mul_le_mul hw' hσ.1 hA.le (hq.le.trans hw')

theorem principal_bounds (hn : 0 < n) (hx : Slices z D X)
    (h₀ : 0 ∈ D) (hA : 0 < A)
    (hh : ∀ t ∈ D, 0 ≤ t → ∀ u, dens n z t u ∈ Icc A d)
    (hb : ∃ L : ℝ, 0 < L ∧ ∀ t ∈ D, 0 ≤ t → ∀ u, curvatureSq X (t,u) ≤ L) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ t ∈ D, 0 ≤ t → ∀ u r,
      PrincipalRadii (supp z t) u r → ∀ i, (r i)⁻¹ ∈ Icc C₁ C₂ := by
  obtain ⟨L,hL,hw⟩ := hb
  obtain ⟨v⟩ := directions_nonempty n
  have hd := hA.trans_le ((hh _ h₀ le_rfl v).1.trans (hh _ h₀ le_rfl v).2)
  exact ⟨((n:ℝ)/n)*((L+1)⁻¹)^(n-1)/d,L+1,by positivity,by positivity,
    fun t ht ht₀ u r hr => inverse_of_norm u hn hx ht r hr hL hd
      (hh t ht ht₀ u).2 (hw _ ht ht₀ u)⟩

end UnifiedFlow.GRW

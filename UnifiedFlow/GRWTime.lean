module

public import UnifiedFlow.GRWSpeed

/-! # The time derivative for both the expanding and normalized equations -/

@[expose] public section
noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open RadiiFlow RadiiFlow.Estimates RadiiFlow.Estimates.Least RadiiFlow.Gauss
open RadiiFlow.EvolutionTensor Spherical.Newton Homotopy Parabolic

namespace UnifiedFlow.GRW



open Continuation Pinching

variable {n : ℕ} {D : Set ℝ} {z : ℝ → Spherical.Space n} {X : ℝ → Body n}
    {p α t : ℝ} {f w : Spherical.Space n} {η : ℝ → ℝ} (u : Directions n)

def Motion (z : ℝ → Spherical.Space n) (p : ℝ) (f : Spherical.Space n)
    (η : ℝ → ℝ) (D : Set ℝ) : Prop :=
  ∀ t ∈ interior D, ∀ v, HasDerivAt (fun s => supp z s v)
    (speed p (Spherical.Space.S n f v) (supp z t v) (dens n z t v) - supp z t v * η t) t

theorem speed_eq (hx : Slices z D X) (ht : t ∈ D) (p : ℝ) (f : Spherical.Space n) :
    speed p (Spherical.Space.S n f u) (supp z t u) (dens n z t u) =
      speedAt (X t) u p f := by
  rw [speedAt,σ_initial (X t) u n (hx.hom ht),hx.density _ ht,Θ,show unit u.val = u.val by
    simp [Continuation.unit],hx.supp_eq ht,Spatial.extSupport,extend_dir,RadiiFlow.speed]

private theorem eval_time {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (L : Y →L[ℝ] C(Directions n,ℝ)) {y : ℝ → Y} {v : Y}
    (hy : HasDerivAt y v t) : HasDerivAt (fun s => L (y s) u) (L v u) t :=
  (ContinuousMap.evalCLM (M:=ℝ) ℝ u).hasFDerivAt.comp_hasDerivAt t
    (L.hasFDerivAt.comp_hasDerivAt t hy)

variable [Nonempty (Fin n)]

theorem velocity_motion (hx : Slices z D X) (ht : t ∈ interior D)
    (hz : HasDerivAt z w t) (hf : Motion z p f η D) :
    Spatial.extSupport w =ᶠ[𝓝 u.val] velocity (X t) u n p f (η t) := by
  let B := X t
  have htD := interior_subset ht
  have h : Hom B.s := hx.hom htD
  have hv (a) : Spherical.Space.S n w a =
      speed p (Spherical.Space.S n f a) (supp z t a) (dens n z t a) - supp z t a * η t :=
    (eval_time a (Y:=Spherical.Space n) (Spherical.Space.S n) hz).unique (hf _ ht a)
  filter_upwards [regular_near u] with y hy
  let a : Directions n := ⟨_,unit_mem hy.1⟩
  have hd : σ B u n y = dens n z t a := by
    rw [← hx.density _ htD,σ,sigma,(principal B u hy.1 h hy.2).matrixPk_eq]
  have he : Θ B p f y = Spherical.Space.S n f a * (supp z t a) ^ (2 - p) := by
    change Spatial.extSupport f a.val * (X t).s a.val ^ (2 - p) = _
    rw [hx.supp_eq htD,Spatial.extSupport,extend_dir]
  have hh (g : Spherical.Space n) : Spatial.extSupport g y = ‖y‖ * Spherical.Space.S n g a := by
    rw [Spatial.extSupport,Spherical.extend,dite_eq_right hy.1]
    rfl
  rw [EvolutionTensor.velocity,hd,he,hx.graph t htD,hh,hh,hv a,RadiiFlow.speed]
  unfold supp
  ring

def changeOp (B : Body n) (u : Directions n) (p : ℝ) (f : Spherical.Space n)
    (E : ℝ) : Newton.Mat n :=
  fun i j => L B u n p f i j (op B u) + inverseReaction B u n p f i j E

theorem operator_time (hx : Slices z D X) (ht : t ∈ interior D)
    (hz : HasDerivAt z w t) (hf : Motion z p f η D) :
    HasDerivAt (fun s => inverse (timeMatrix (X t) u z s))
      (changeOp (X t) u p f (η t)) t := by
  have htD := interior_subset ht
  let B := X t
  have h : Hom B.s := hx.hom htD
  have hs : B.Strict := hx.strict _ htD
  let V : Newton.Mat n := fun i j => L B u n p f i j (shape B u) +
    reaction B u n p f i j (η t)
  have he : HasDerivAt (timeMatrix B u z) V t := by
    refine hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => ?_
    have hd := time_derivative B u i j hz
    rw [dd_congr _ _ (velocity_motion u hx ht hz hf)] at hd
    refine hd.congr_deriv ?_
    unfold V B
    cases n with
    | zero => exact Fin.elim0 i
    | succ k => exact speed_hessian (X t) u k p f i j h _
  exact hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j =>
    (inverse_time he (hs u) (time_initial B u (hx.graph _ htD)) i j).congr_deriv
      (inverse_identity B u n p f i j h hs _)

def timeTerm (B : Body n) (u : Directions n) (p : ℝ) (f : Spherical.Space n)
    (E α : ℝ) :=
  (∑ i, κ B u i * changeOp B u p f E i i) / W (κ B u) -
    α * ((speedAt B u p f - B.s u.val * E) / B.s u.val)

theorem at_max (hx : Slices z D X) (ht : t ∈ interior D) (ht₀ : 0 < t)
    (hz : HasDerivAt z w t) (hf : Motion z p f η D)
    (hm : ∀ s ∈ Icc 0 t, test z X α (s,u) ≤ test z X α (t,u)) :
    0 ≤ timeTerm (X t) u p f (η t) α := by
  let B := X t
  have htD := interior_subset ht
  have h₀ : inverse (timeMatrix B u z t) = diag (κ B u) := by
    rw [time_initial B u (hx.graph _ htD),inverse_initial (hx.strict _ htD u)]
    rfl
  have hn := norm_time (operator_time u hx ht hz hf) h₀
  have he : (fun s => curvatureSq X (s,u)) =ᶠ[𝓝 t]
      fun s => normSq (inverse (timeMatrix B u z s)) :=
    (eventually_mem_set.mpr (mem_interior_iff_mem_nhds.mp ht)).mono fun _ hs => (hx.moving hs B u).symm
  have hp := hx.W_pos htD u
  have hv := hf _ ht u
  rw [speed_eq u hx htD] at hv
  have hh := ((X t).positive u).trans_eq (hx.supp_eq htD u)
  have hd := (((hn.congr_of_eventuallyEq he).log hp.ne').div_const 2).sub
    ((hv.log hh.ne').const_mul α)
  apply max_derivative ht₀ hm
  refine hd.hasDerivWithinAt.congr_deriv ?_
  rw [timeTerm,hx.supp_eq htD]
  unfold curvatureSq
  ring

end UnifiedFlow.GRW

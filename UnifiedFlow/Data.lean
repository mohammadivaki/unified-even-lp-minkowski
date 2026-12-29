module

public import UnifiedFlow.Selection
public import UnifiedFlow.Moment
public import UnifiedFlow.Estimates
public import UnifiedFlow.Rigidity

@[expose] public section
noncomputable section
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff

open RadiiFlow
namespace UnifiedFlow
open RadiiFlow.Motion RadiiFlow.Orbit Parabolic
variable {n : ℕ} {p : ℝ} {D : Set ℝ} {φ s : Ambient n → ℝ} {Z : Surface n}
    {X : ℝ → Surface n} {ν : ℝ → Sphere n → Sphere n} {z : ℝ → Spherical.Space n}
    {a r : ℝ → ℝ} {hn : 0 < n} {g h : Profile n}
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 180000

def Admissible (p : ℝ) (g h : Profile n) : Prop :=
  (Symmetric h ∧ Symmetric g) ∨
    Centered p g h ∧ (p ≤ -(n:ℝ) ∨ ((∀ u, g u = 1) ∧ p ≠ 1))

theorem centered_scale (hm : Centered p g h) (hh : ∀ u, 0 < h u)
    {c : ℝ} (hc : 0 < c) : Centered p g (fun u => c * h u) := by
  intro v
  have he (u : Sphere n) : ⟪u.val,v⟫ * ((c * h u) ^ (p-1) / g u) =
      c ^ (p-1) * (⟪u.val,v⟫ * (h u ^ (p-1) / g u)) := by
    rw [Real.mul_rpow hc.le (hh u).le]; ring
  simp_rw [he,integral_const_mul,hm v,mul_zero]

theorem normalized_data (hn : 0 < n)
    (hφ : Newton.Smooth φ) (hφ₀ : ∀ u : Sphere n, 0 < φ u.val)
    (hs : Newton.Smooth s) (hpos : ∀ u : Sphere n, 0 < s u.val)
    (hc : Convex ℝ D) (h₀ : 0 ∈ D) (F : Trajectory n p φ D z)
    (hi : supp z 0 = scaledInitial p φ s)
    (had : Admissible p (restrictSphere φ) (restrictSphere s)) :
    ((∀ t ∈ D, ∀ u, supp z t (-u) = supp z t u) ∧
        (∀ u : Sphere n, φ (-u.val) = φ u.val) ∨
      Centered p (restrictSphere φ) (supp z 0) ∧
        (p ≤ -(n:ℝ) ∨ ((∀ u : Sphere n, φ u.val = 1) ∧ p ≠ 1))) := by
  rcases had with ⟨he,hg⟩|⟨hm,hp⟩
  · exact Or.inl ⟨parity hn le_rfl hφ hφ₀ hc h₀ F hg he hi,hg⟩
  right
  let : Nonempty (Sphere n) := directions_nonempty _
  rw [hi]
  exact ⟨centered_scale hm hpos (Entropy.scale_pos (dω n) hφ.cont hφ₀ hs.cont hpos p),hp⟩

theorem surface_support (hZ : InitialHypersurface Z) (hp : ∀ u, 0 < Embedding.support Z u) :
    ∃ y : Spherical.Space n, ⇑(Spherical.Space.S n y) = Embedding.support Z := by
  obtain ⟨b,hb,_,_,he⟩ := Motion.initial_support hZ hp
  obtain ⟨y,hy⟩ := datum_lift hb
  exact ⟨y,hy.trans he⟩

theorem sphere_soliton (n : ℕ) :
    Soliton n p (fun _ : Sphere n => 1) (fun _ => 1) 1 := by
  exact ⟨fun _ => one_pos,one_pos,_,HasDensity.constant le_rfl zero_lt_one,
    fun _ => by simp [RadiiFlow.rate]⟩

theorem sphere_surface (n : ℕ) :
    ∃ Z : Surface n, InitialHypersurface Z ∧ Embedding.Outward Z id ∧ Embedding.support Z = 1 := by
  have h : Newton.Smooth (fun _ : Ambient n => (1:ℝ)) := fun _ => contDiffAt_const
  have hs : Newton.Smooth (extend (1 : C(Sphere n,ℝ))) :=
    Regularity.smooth_datum _ (fun _ => rfl) h
  obtain ⟨Z,hZ,ho,he,_⟩ := realized hs (sphere_soliton (p:=1) n)
  exact ⟨Z,hZ,ho,he⟩

theorem unit_of_constant (hv : V h = ball n)
    (hc : ∃ c : ℝ, 0 < c ∧ ∀ u, h u = c) : h = fun _ => 1 := by
  obtain ⟨c,hc,he⟩ := hc
  obtain ⟨Z,hZ,_,hZ'⟩ := sphere_surface n
  obtain ⟨x,hx⟩ := surface_support hZ (by rw [hZ']; exact fun _ => one_pos)
  rw [hZ'] at hx
  have hp : ∀ u, 0 < Spherical.Space.S n x u := by rw [hx]; exact fun _ => one_pos
  have hd : HasDensity n (Spherical.Space.S n x) (fun _ => 1^n) := by
    rw [hx]; exact HasDensity.constant le_rfl zero_lt_one
  have he' : h = fun u => c * Spherical.Space.S n x u := by
    funext u; rw [he,show Spherical.Space.S n x u = 1 from congrFun hx u,mul_one]
  rw [he',V_scale hp hd hc,hx] at hv
  change c^(n+1) * V (fun _ : Sphere n => 1) = _ at hv
  rw [ball_eq] at hv
  have h₁ : c^(n+1) = 1 := (mul_right_cancel₀ (ball_pos n).ne') (by rwa [one_mul])
  have he'' := (pow_left_inj₀ hc.le zero_le_one (by omega : n+1 ≠ 0)).mp (h₁.trans (one_pow _).symm)
  exact funext fun u => (he u).trans he''

theorem round (hn' : 2 ≤ n) (hp : -(n:ℝ)-1 < p) (hp' : p ≠ 1)
    (F : Path hn p (fun _ => 1) s Z D X ν z a r) :
    FullLimit D X 1 := by
  obtain ⟨L,c,hL,_,hconv,_⟩ := F.section_4_1
  have hy := surface_support hL.smooth hL.equation.1
  have hu : OneLimit hn p (fun _ => 1) z := by
    rcases hp'.lt_or_gt with h|h
    · exact fun _ _ _ _ _ he hg => Rigidity.soliton_unique hn' hp h he hg
    exact one_of_gt F.solution.evolution F.solution.estimates.some h
  have hc : ∃ r : ℝ, 0 < r ∧ ∀ u, Embedding.support L u = r := by
    rcases hp'.lt_or_gt with h|h
    · exact Rigidity.soliton_constant hn' hp h hy hL.equation
    exact Entropy.constant_soliton hn le_rfl h hy hL.equation
  have he : Embedding.support L = 1 := ContinuousMap.coe_injective (unit_of_constant hL.volume hc)
  rw [← he]
  exact hconv hu

end UnifiedFlow

module

public import UnifiedFlow.ImageFirstOrder
public import UnifiedFlow.ImagePlanar

/-! # The unit disk in Theorem A1

In the plane Andrews' classification determines the limit for −2 < p < 1.
The constant in the equation fixes the radius at the common moment. After
normalization by area the radius is one.
-/

@[expose] public section
noncomputable section

open Set Real Filter Topology MeasureTheory
open ChristoffelMinkowski ChristoffelMinkowski.Spherical
open RadiiFlow RadiiFlow.Motion RadiiFlow.Parabolic

namespace UnifiedFlow.Image

variable {p c : ℝ} {Z : Surface 1} {h : Profile 1}
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 200000

/-- At fixed rate the radius is determined even when p = 0. -/
private theorem disk_radius (hp : -2 < p) (hp' : p < 1)
    (hy : ∃ y : Spherical.Space 1, ⇑(Spherical.Space.S 1 y) = h)
    (hh : Soliton 1 p (fun _ => 1) h c) :
    h = fun _ => c ^ ((2-p)⁻¹) := by
  obtain ⟨r,hr,hval⟩ := planar_constant hp hp' hy hh
  obtain ⟨_,_,s,hs,he⟩ := hh
  rw [funext hval] at hs he ⊢
  rw [hs.unique (HasDensity.constant le_rfl hr)] at he
  obtain ⟨u⟩ := directions_nonempty 1
  have hd : 0 < 2-p := by linarith
  have hr' : r ^ (2-p) = c := by
    rw [show 2-p = 1-p+1 by ring,rpow_add hr,rpow_one]
    simpa only [RadiiFlow.rate,one_mul,pow_one] using he u
  rw [← hr',← rpow_mul hr.le,mul_inv_cancel₀ hd.ne',rpow_one]

/-- The C¹ conclusion of Theorem A1 for p > −2, as proved in §8.1. -/
theorem theorem_A1_c1 (hp : -2 < p) (hp1 : p ≠ 1)
    (hZ : InitialHypersurface Z) (h₀ : ∀ u, 0 < Embedding.support Z u)
    (hm : (∫ u : Sphere 1, (1 / Embedding.support Z u ^ (1-p)) • u.val ∂dω 1) = 0) :
    ∃ D X ν L c, Solution p (fun _ => 1) Z D X ν ∧
      C1Limit p (fun _ => 1) D X L c ∧ Embedding.support L = 1 := by
  rcases hp1.lt_or_gt with hp' | hp'
  case inr => exact theorem_3_c1 one_pos hp' hZ h₀ hm
  have hp₂ : -(↑(1 : ℕ) : ℝ)-1 < p := by push_cast; linarith
  have hφ : Newton.Smooth (fun _ : Ambient 1 => (1:ℝ)) := fun _ => contDiffAt_const
  have hc : Centered p (fun _ => 1) (Embedding.support Z) :=
    (centered_iff continuous_const (fun _ => one_pos) (Embedding.support Z).continuous h₀).mpr
      (by simpa only [one_mul] using hm)
  have had : Admissible p (fun _ => 1) (Embedding.support Z) :=
    Or.inr ⟨hc,Or.inr ⟨fun _ => rfl,hp1⟩⟩
  obtain ⟨s,z,F⟩ := start one_pos hp₂ hφ (fun _ => one_pos) hZ h₀ had
  obtain ⟨D,X,ν,G,a,r,U,hX⟩ := start_motion F hφ hZ
  obtain ⟨hmax,hfin,_⟩ := proposition_9_maximal one_pos hφ (fun _ => one_pos)
    (Nonextendible.of_maximalMotion G)
  obtain ⟨l,R,hl,hh⟩ := F.bounds
  have hid := identify F.started.evolution hp1 (initial_centered F hφ (fun _ => one_pos) had) hl hh
  obtain ⟨B,K,c,hB,hK,hstat,hsm,hsol,_⟩ :=
    WeakCluster.convergence_of_unique F.started.evolution
      (fun hf hj ef ej _ =>
        (disk_radius hp hp' hf ef).trans (disk_radius hp hp' hj ej).symm)
      hl hh hid (fun c hc K H => WeakRegularity.regular (p:=p) one_pos H.1 hc hφ
        (fun _ => one_pos) H.2)
  obtain ⟨L,J,Q,d,hL,hν,hv,he,_,hQ,hJ,ht,hc₁⟩ :=
    WeakRescale.transfer F.started U G hX hB hK hstat.1 hsm hsol
  have hconst := soliton_constant one_pos hp₂ hp' (surface_support hL he.1) he
  exact ⟨D,X,ν,L,d,⟨G,hfin,hmax,proposition_9 G F.started.evolution.contφ F.started.evolution.posφ⟩,
    ⟨hL,hν,hv,he,⟨Q,J,hQ,hJ,ht⟩,WeakRescale.radial_convergence one_pos hQ hJ ht,hc₁⟩,
    ContinuousMap.coe_injective (unit_of_constant hv hconst)⟩

end UnifiedFlow.Image

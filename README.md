# Formalization of `doi:10.2140/apde.2019.12.259`

> **Version formalized** · The [journal article](https://doi.org/10.2140/apde.2019.12.259) (2019), pp. 259–280. Numbering and page references follow this edition.

Lean 4 (`v4.37.0`) formalization of *A unified flow approach to smooth, even L<sub>p</sub>-Minkowski problems* by Paul Bryan, Mohammad N. Ivaki and Julian Scheuer.

[Architecture](#architecture) · [Source Correspondence](#source-correspondence) · [Formalization Notes](#formalization-notes) · [Build and Verification](#build-and-verification)

## Source & Attribution

- **Title** · *A unified flow approach to smooth, even L<sub>p</sub>-Minkowski problems*
- **Authors** · Paul Bryan, Mohammad N. Ivaki and Julian Scheuer
- **Source** · *Analysis & PDE* **12** (2019), no. 2, 259–280 · [DOI 10.2140/apde.2019.12.259](https://doi.org/10.2140/apde.2019.12.259)
- **Copyright** · © 2019 Mathematical Sciences Publishers.
- **Adaptation** · The Lean proofs and documentation were prepared with AI assistance. The formalization uses [Christoffel–Minkowski flows](https://github.com/mohammadivaki/christoffel-minkowski-flows/tree/e518bbe000a462e6dac9d06202b9f852d061632e) and [Deforming a hypersurface by principal radii of curvature and support function](https://github.com/mohammadivaki/principal-radii-flow/tree/25ea6b2d6869943f7e200769886fa7480110c152). The proofs of Minkowski’s existence theorem, elliptic regularity and the classification of solitons are adapted from [Iterations of curvature images](https://github.com/mohammadivaki/curvature-image-iterations/tree/227beb432bfb0c299e064e6afa2874f45d234097).
- **Formalization license** · The project has no repository-wide license. The PaperLib and TauCeti sources for [rigidity](UnifiedFlow/Vendor/README.md) and [elliptic regularity](Vendor/README.md) include their own copyright and license notices.

## Architecture

Let $n\geq 2$ and $p\gt -n-1$. The initial hypersurface is smooth, closed and strictly convex, and encloses the origin. The function $\varphi$ is smooth and positive on $\mathbb{S}^n$. In each theorem the solution of (1-1) is unique on its maximal time interval. We normalize the enclosed volume to that of the unit ball. In Theorems 1 and 3, the article proves $C^1$ convergence for $p\gt n+1$ and smooth convergence for $p\leq n+1$.

For $p\neq 1$ we first prove $C^1$ [convergence along a subsequence](UnifiedFlow/ImageFirstOrder.lean) by the curvature image argument of [Ivaki (2016), §8.1](https://doi.org/10.1016/j.jfa.2016.07.003). We then prove [smooth convergence](UnifiedFlow/ImageHigher.lean) to the same limit on the same sequence of times. For $p=1$ we follow [Remark 10 and §4.2](UnifiedFlow/Main.lean). [Smooth convergence](UnifiedFlow/Convergence.lean) means uniform convergence of the support functions and inverse Gauss maps with all their derivatives.

- [**Theorem 1**](UnifiedFlow/Main.lean) · If $K_0$ is origin-symmetric and $\varphi$ is even, a subsequence of the normalized hypersurfaces converges to a smooth, strictly convex, origin-symmetric solution of (1-3). For $p\geq 1$ the whole family converges.
- [**Theorem 2**](UnifiedFlow/Main.lean) · For $-n-1\lt p\leq -n$, the moment condition on p. 260 yields subsequential convergence to a smooth, strictly convex solution of (1-3) without either symmetry assumption. Every convex body with nonempty interior admits such a [translation](UnifiedFlow/MomentTranslation.lean).
- [**Theorem 3**](UnifiedFlow/Main.lean) · For $\varphi=1$ and $p\neq 1$, under the moment condition on p. 261, the normalized hypersurfaces converge to the unit sphere.
- [**Corollary 4**](UnifiedFlow/Main.lean) · The smooth, even $L_p$-Minkowski problem has a solution. The [dilation on p. 262](UnifiedFlow/Dilation.lean) yields (1-4) for $p\neq n+1$ and (1-5) for $p=n+1$.

## Source Correspondence

[UnifiedFlow.lean](UnifiedFlow.lean) imports the project. The main declarations belong to the namespace `UnifiedFlow`.

<details>
<summary>Statements and proofs</summary>

- **§1** · [Equations (1-1)–(1-5)](UnifiedFlow/Equations.lean), [preservation of the moment condition](UnifiedFlow/Moment.lean), [symmetry](UnifiedFlow/Symmetry.lean) and [the four main results](UnifiedFlow/Main.lean). We use the sphere to label the initial hypersurface and solve (1-1) in these fixed labels.
- **§2** · [Lemma 5](UnifiedFlow/CurvatureMaterial.lean) yields the evolution of the normal and the Weingarten map. The [change of parametrization](UnifiedFlow/CurvatureTransport.lean) accounts for the first derivatives in the evolution equation.
- **§3.1** · [Lemma 6](UnifiedFlow/Lemma6.lean) uses the reciprocal of the auxiliary function on p. 264. [Lemma 7](UnifiedFlow/Lemma7.lean) uses the [polar evolution](UnifiedFlow/Polar.lean), the [claim on p. 266](UnifiedFlow/Lemma7Claim.lean) and the [curvature identity for polar bodies](UnifiedFlow/Lemma7Transfer.lean). The [comparison](UnifiedFlow/Lemma7Comparison.lean) applies the scalar argument at a spatial maximum.
- **§3.2** · [Lemma 8](UnifiedFlow/Curvature.lean) for [the original flow](UnifiedFlow/Original.lean) uses [the squared norm of the Weingarten map](UnifiedFlow/GRWTest.lean) and the [estimates of Guan, Ren and Wang](UnifiedFlow/GRW.lean). [Proposition 9](UnifiedFlow/Maximal.lean) uses [comparison with balls](UnifiedFlow/Balls.lean) and continuation if the support function stays bounded.
- **§4.1** · For $p\gt -n-1$ and $p\neq 1$, we obtain a Hausdorff limit along a subsequence by the [bounds (4-1)](UnifiedFlow/BoundsVolume.lean) and [Blaschke selection](UnifiedFlow/WeakCluster.lean). The limit satisfies $\varphi h_K^{1-p}f_K=c$.
  - **Curvature images** · In [Ivaki (2016), §8.1](https://doi.org/10.1016/j.jfa.2016.07.003), pp. 2155–2156, the ambient dimension is denoted by $n$. Here it is $n+1$. We choose the [curvature image](UnifiedFlow/ImageBody.lean) $\Lambda K$ with the same centroid as $K$. We use the time variable of the flow with fixed weighted moment. We derive the [first variation in Lemma 5.2](UnifiedFlow/ImageVariation.lean) from the two mixed volume inequalities. By the [monotonicity formulas](UnifiedFlow/ImageFamily.lean), we obtain the sequence of [Lemma 7.8](UnifiedFlow/ImageFunctional.lean). We also prove [Lemma 7.7 and (7.1)](UnifiedFlow/ImagePhysical.lean) in the original time variable for $p\neq 0$. By [Theorem 7.6](UnifiedFlow/ImagePassage.lean) and the equality case of Minkowski’s inequality, one limit satisfies $K=\Lambda K$. [Equations (8.1) and (8.2)](UnifiedFlow/ImageSection.lean) imply the same conclusion for every limit and determine the [constant after volume normalization](UnifiedFlow/ImageDilation.lean).
  - **Continuous test functions** · We include a separate [direct proof](UnifiedFlow/FirstOrder.lean) for $p\gt n+1$ using the [entropy estimate](UnifiedFlow/WeakEntropy.lean) and [weak convergence of the area measures](UnifiedFlow/WeakMeasure.lean). The four main proofs are independent of this argument.
  - **Regularity and convergence** · By the [Monge–Ampère equation in gnomonic coordinates](UnifiedFlow/WeakRegularity.lean), the limit is smooth and strictly convex, as in Chou and Wang (2006), Proposition 1.2. As in Andrews (1997), Lemma 13, Hausdorff convergence implies $C^1$ convergence of the [support functions](UnifiedFlow/HausdorffC1.lean) and [radial parametrizations](UnifiedFlow/WeakRescaleRadial.lean). For $p\gt n+1$ [uniqueness](UnifiedFlow/ImageFirstOrder.lean) removes the subsequence.
  - **The planar case of §8.1** · For $\varphi=1$ the [planar classification](UnifiedFlow/ImagePlanar.lean) implies convergence to the [unit disk](UnifiedFlow/ImageDisk.lean) also for $-2\lt p\lt 1$. For the weighted problems we formalize the [subsequence argument for Theorems A2 and A3](UnifiedFlow/ImageWeighted.lean).
- **§4.2** · For $p\leq n+1$ and $p\neq 1$, we prove smooth convergence along the sequence chosen in §4.1.
  - **Gauss curvature** · For $p\leq n+1$, the upper bound follows from [Ivaki (2016), Lemma 9.2](UnifiedFlow/IvakiGauss.lean). Writing $V$ for the normal speed, we test $|X|^{n+2-p}-\lambda V$ in normalized coordinates. At first contact we differentiate the equivalent logarithmic ratio and apply the arithmetic–geometric mean inequality to the principal curvatures. For the lower bound we construct the [rescaled solutions](UnifiedFlow/ShortSolutions.lean), [apply Lemma 7 at half the time interval](UnifiedFlow/Section4.lean) and use the [intermediate value argument](UnifiedFlow/Window.lean) on p. 272.
  - **Principal curvatures** · We pass from the flow at fixed weighted moment to the [volume normalization](UnifiedFlow/Volume.lean), with the logarithmic moment at $p=0$. We apply the [maximum principle of Lemma 8](UnifiedFlow/Estimates.lean) in the time variable $\tau$ with the [nonlocal coefficient on p. 272](UnifiedFlow/VolumeTime.lean).
  - **Convergence** · The [higher order estimates](UnifiedFlow/Higher.lean) apply to the same maximal motion, including when its lifetime is finite. For $1\lt p\leq n+1$, [uniqueness](UnifiedFlow/Main.lean) removes the subsequence. In Theorem 3, for $-n-1\lt p\lt 1$, the [classification of Brendle, Choi and Daskalopoulos](UnifiedFlow/Rigidity.lean) determines the radius at fixed moment. The volume normalization then sets the radius to one. For $p=1$ we use [smooth compactness](UnifiedFlow/Selection.lean) and [uniqueness for even solutions](UnifiedFlow/Stationary.lean).
- **Additional convergence for $p\gt n+1$** · For the upper Gauss curvature bound we apply the speed estimate in the principal-radii flow. The [uniform curvature estimates](UnifiedFlow/Estimates.lean) and higher order estimates imply smooth compactness. By the $C^1$ convergence already proved, every smooth subsequential limit is the same. Thus the whole family converges smoothly, whether we start with [curvature images](UnifiedFlow/ImageHigher.lean) or [continuous test functions](UnifiedFlow/Higher.lean).
- **Appendix** · [Polar geometry](UnifiedFlow/PolarAppendix.lean), [Lemma 11](UnifiedFlow/Polar.lean), [Lemma 12](UnifiedFlow/GRWBalance.lean), [Lemma 13 and Corollary 14](UnifiedFlow/GRW.lean). For the determinant, the diagonal terms yield (A-4) with zero remainder. In [(A-5) and (A-6)](UnifiedFlow/GRWGap.lean) this allows the choice $\delta_j=1/2$ throughout.

</details>

## Formalization Notes

### Lemma 7, p. 266

In the proof of the claim, integrating $f'\leq -(c_3/2)f^{2+p}$ while $f\gt x_0$ yields

$$
f(t)\leq \left(\frac{c_3(p+1)t}{2}\right)^{-1/(p+1)}.
$$

In both displays the factor $t$ belongs in the numerator. At $t_0$ the term $-c_3f^{1+p}$ should read $-c_3f^{2+p}$. The decay rates in (3-6) and (3-8) are unchanged.

## Build and Verification

With [elan](https://github.com/leanprover/elan) installed, run the following commands at the repository root.

```sh
lake exe cache get
lake build UnifiedFlow
lake env lean Verify.lean
lake env lean --run Replay.lean
```

The [toolchain](lean-toolchain) selects Lean 4.37.0. The [manifest](lake-manifest.json) pins the dependencies.

[Verify.lean](Verify.lean) checks every project module for incomplete proofs and unexpected axioms. It checks the proof dependencies of Theorems 1–3 and Corollary 4. For $p\leq n+1$ and $p\neq 1$, it checks the use of [§8.1](UnifiedFlow/ImageSection.lean) independently of the cases $p=1$ and $p\gt n+1$. It also checks the use of Lemma 9.2 and the volume-normalized evolution with its multiplier bound in §4.2. Neither $C^1$ argument uses uniform long-time derivative estimates. The two smooth convergence proofs for $p\gt n+1$ use their respective $C^1$ results.

[Replay.lean](Replay.lean) rechecks the project declarations in the Lean kernel over the external imports.

The audit checked 17,265 theorems in 607 modules, including the sources in `Vendor`. The only axioms used are `propext`, `Classical.choice` and `Quot.sound`. Kernel replay passed for 19,524 distinct declarations over the external imports.

<details>
<summary>Inspect the main results in Lean</summary>

```lean
import UnifiedFlow
open UnifiedFlow

#check theorem_1
#check theorem_1_c1
#check theorem_1_smooth
#check theorem_2
#check theorem_3
#check theorem_3_c1
#check theorem_3_smooth
#check corollary_4
#check theorem_2_translation
#check Material.lemma_5
#check lemma_6
#check Polar.lemma_7
#check Path.lemma_8
#check proposition_9_maximal
#check theorem_1_at_one
#check Path.section_4_1
#check section_4_1_c1
#check Image.lemma_7_7
#check Image.physical_7_1
#check Image.section_8_1
#check Image.section_8_1_c1
#check Image.theorem_A1_c1
#check Image.theorem_A2_subsequence
#check Image.theorem_A3_subsequence
#check Image.theorem_1_c1
#check Image.theorem_3_c1
#check Image.theorem_3_below_one_c1
#check Image.section_4_2_subsequence
#check Image.theorem_1_smooth
#check Image.theorem_3_smooth
#check Ivaki.lemma_9_2
#check Started.volume_motion
#check GRW.volume
#check Path.upgrade_along
#check Solution.full_after_selection
#check Path.upgrade
#check Path.volume_normalized_equation

#print axioms theorem_1
#print axioms theorem_1_c1
#print axioms theorem_1_smooth
#print axioms theorem_2
#print axioms theorem_3
#print axioms theorem_3_c1
#print axioms theorem_3_smooth
#print axioms Image.section_8_1
#print axioms Image.section_8_1_c1
#print axioms Image.theorem_1_c1
#print axioms Image.theorem_3_c1
#print axioms corollary_4
```

</details>

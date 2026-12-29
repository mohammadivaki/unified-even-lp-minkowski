# Sources for the elliptic regularity argument

The [proof of regularity in §4.1](../UnifiedFlow/WeakRegularity.lean) uses the following modules and their dependencies.

- [Iterations of curvature images](https://github.com/mohammadivaki/curvature-image-iterations/tree/227beb432bfb0c299e064e6afa2874f45d234097/CurvatureImageIterations) supplies the [convex geometry and Monge–Ampère arguments](CurvatureImageIterations). We adapted the imports and proofs to Lean’s module system and omitted parts of the convex geometry files that are unnecessary here. The extension to a smooth positive weight is in [UnifiedFlow](../UnifiedFlow/WeakRegularitySmooth.lean).
- [Google DeepMind, PaperLib](https://github.com/google-deepmind/formal-papers/tree/7f25530861ff70bbdf0eaaf1e2710275dd63c378/PaperLib) supplies [interior regularity](ExtraPaperLib/Analysis/PDE/MongeAmpere/InteriorHolderRegularity.lean) and related results. See the [PaperLib license](ExtraPaperLib/LICENSE).
- [TauCeti](https://github.com/TauCetiProject/TauCeti/tree/8da081f38942c3b2b4930ac863f772106d6ef9d8/TauCeti) supplies [Monge–Ampère comparison](ExtraTauCeti/Analysis/Convex/MongeAmpere/Comparison.lean) and related results. See the [TauCeti license](ExtraTauCeti/LICENSE).

The last two directories contain only the additional modules needed beyond those supplied by [Christoffel–Minkowski flows](https://github.com/mohammadivaki/christoffel-minkowski-flows/tree/e518bbe000a462e6dac9d06202b9f852d061632e/Vendor) and [the libraries for the rigidity argument](../UnifiedFlow/Vendor/README.md). Their local imports use the prefixes `ExtraPaperLib` and `ExtraTauCeti` to avoid loading two copies of the same declarations. The proofs in these two directories are unchanged.

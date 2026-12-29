# Libraries for the rigidity argument

The following files supplement the modules supplied by Christoffel–Minkowski Flows.

- [Google DeepMind, PaperLib](https://github.com/google-deepmind/formal-papers/tree/7f25530861ff70bbdf0eaaf1e2710275dd63c378/PaperLib) supplies the definitions of smooth strict convexity and Gauss curvature in `Geometry/Convex/CentroaffineSupport/PolarDuality.lean`. See the [PaperLib license](PaperLib/LICENSE).
- [TauCeti](https://github.com/TauCetiProject/TauCeti/tree/8da081f38942c3b2b4930ac863f772106d6ef9d8/TauCeti) supplies the strong maximum principle in `Analysis/PDE/MaximumPrinciple/HopfLemma.lean` and three of its dependencies. See the [TauCeti license](TauCeti/LICENSE).

The import paths in `HopfLemma.lean` refer to the three local copies. The proofs are unchanged.

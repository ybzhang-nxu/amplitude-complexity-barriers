# Lean proof map

This package builds against the pinned Anthropic submodule and its mathlib manifest. From the main repository checkout, run the following with Elan installed.

```sh
git submodule update --init external/upstream-anthropic-vp-vnp
cd lean
lake exe cache get
lake build
lake env lean Audit.lean
```

The last command prints the axioms used by the named local results and by Anthropic's `Solution.mainTheoremApprox`. The GitHub Actions workflow checks the local files for unfilled proof terms, verifies that every listed declaration produced an audit entry, and fails if any entry uses an axiom outside `propext`, `Classical.choice`, and `Quot.sound`. The declarations in the upstream project compile under Lean 4.33.1. OpenAI's separate Lean 4.34.1 project and its different mathlib revision are recorded in [the upstream contract](../UPSTREAM_BOUNDS.md).

| Module | Role in the written proof |
| --- | --- |
| `PhysicsKernel` | Defines the four raw-spinor conservation equations, the Parke–Taylor cyclic trace sum, and the reduced Hodges determinant. Two explicit record interfaces specify the matching-channel residue and the chiral double-pole coefficient. Their physics justifications are in the supplement. |
| `BaseBMatching`, `Padding` | Equivalence of the weighted target with a permutation incidence matrix for ordinary and twin slots. Adjoining an identity block preserves the permanent at every size, and the next dyadic order costs less than a factor of two. |
| `GenericPoint`, `Kronecker`, `ParameterLimits`, `TaylorLine`, `DivisionElimination`, `JetCompiler` | Simultaneous avoidance of finitely many divisors, lexicographic specialization on finite supports with any finite number of limit parameters, and the coefficient algorithm for a shared register program. The jet proofs include the reciprocal recurrence, quadratic convolution count, degree control along the affine Taylor line, and reconstruction for a regular quotient after specialization. A regular-centered program with s gates compiles to an actual upstream division-free tape of size at most 7s(d+1)²+d+2 for the truncated endpoint. |
| `MHVCollapse`, `RootedCycles` | Two-root trace/spinor product, block Cauchy inversion, Borchardt's identity for color-masked principal minors, complementary and weighted principal minors, and two-determinant assembly for all balanced classes. The signed principal-minor sum is the full weighted Hamiltonian-cycle sum over charged edges. |
| `NMHVPermanent`, `ResidueMatching`, `HodgesSlice` | The two-factor sum on matching cuts equals a common factor times the permanent. Momentum conservation of the spinor table, two-hard-channel determinant formulas and sign bounds, evaluation of the concrete retained Hodges minor on the spinor slice, Möbius inversion, and the gravity linear factor. |
| `FullWeightPermanent`, `TreeWitness`, `SquareExtraction`, `OddMultiplicity` | Opposite exchange parity annihilates a contracted tensor pair. Binary relabelings take a marked leaf to any other leaf and preserve the nested commutator up to sign. An explicit construction with the two root matrices and one Cartan matrix gives a nonzero marked row at every allowed depth. The coefficient of the square-root substitution gives the permanent in independent variables. The odd-leg construction checks the conserved spectator shift, determinant scaling and transverse polarization average. |
| `DFT`, `ColorSupport`, `RealCartan`, `ColorAveraging` | Exact Fourier adjoint overlap calculation for matrix units and independently chosen real Cartan generators on each leg, and the tensor-product projection inequalities for the color support bound. Haar averaging of the logarithmic maximum gives a common rotation for arbitrary local bases under continuity, positivity, and strictness for each basis. |
| `UpstreamBridge`, `JetBridge` | Embeds a shared tape over rational-function coefficients into Laurent series with the same gate count and identifies the upstream matrix convention by transposing variable names. Converts a polynomial over formal power series with a computed Laurent-series image into the upstream border predicate. The resulting quantitative bound over the complex numbers uses the actual pinned theorem. |

The supplement proves the scattering-to-circuit construction in Eq. (10). For the general Cartan–Weyl MHV component, S2 identifies the raw trace sum with diagonal insertions and the weighted sum over charged cycles. S3–S4 identify the physical amplitude on its rational charts with the formal gate program and derive the terminal tensor data from the two sets of collinear limits. The odd-multiplicity extension uses the physical collinear splitting law. For arbitrary bases the physical projective adjoint representation meets the strictness hypotheses by the simplicity argument in S5.

The theorem `Amplitude.Bridge.lower_bound_of_centered_program` starts with a shared rational program at a regular expansion center and a lift of its truncated output whose constant coefficients give the permanent. It constructs the division-free tape and applies the pinned quantitative bound to its size. The proof that an arbitrary scattering circuit supplies such inputs is in S1–S4.

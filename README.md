# One Helicity Flip and the Complexity of Gluon and Graviton Tree Amplitudes

[![Python verification](https://github.com/ybzhang-nxu/amplitude-complexity-barriers/actions/workflows/python-verify.yml/badge.svg?branch=main)](https://github.com/ybzhang-nxu/amplitude-complexity-barriers/actions/workflows/python-verify.yml) [![Lean axiom audit](https://github.com/ybzhang-nxu/amplitude-complexity-barriers/actions/workflows/lean-audit.yml/badge.svg?branch=main)](https://github.com/ybzhang-nxu/amplitude-complexity-barriers/actions/workflows/lean-audit.yml)

Version 1.0 of the paper artifact accompanies the Letter and its Supplemental Material (SM). With two negative helicities (MHV), one fixed gluon color component reduces to a product and the gravity tree to a determinant. Flipping one helicity (NMHV) produces a factorization residue that encodes a general matrix permanent. The permanent can also be recovered from the full squared gluon matrix element after summing over colors and helicities.

| Four-dimensional tree observable (Table I) | MHV | NMHV or full sum |
| --- | --- | --- |
| One cyclic gluon order | $O(n)$, Parke–Taylor product | $O(n^4)$, ordered recursion |
| Gluon colors $(E,F,H,\ldots,H)$ at fixed $\mathrm{SU}(N)$, $N\ge2$ | $O(n)$, explicit product | Permanent from a factorization residue |
| Einstein gravitons | $O(n^3)$, Hodges determinant | Permanent from a factorization residue |
| Full gluon weight $W_n$ at fixed $\mathrm{SU}(N)$, $N\ge2$ | — (all helicities summed) | Permanent via chiral limits and twin pairs |

For the last three rows, Eq. (10) converts a shared exact arithmetic circuit for the observable into a division-free border circuit for the permanent with polynomial overhead. S1–S4 prove the conversion. Each upstream permanent bound then gives a quantitative lower bound for exact scattering. The cost of the MHV-only color and helicity-placement sum, and the cost of approximating $W_n$ to fixed relative precision on well-separated physical two-beam inputs, remain open. [Reduction inequalities and upstream theorem statements](UPSTREAM_BOUNDS.md)

## Reproduce Sec. S6

From the repository root, the first command needs Python 3.10+ and its standard library. For the second, install [Elan](https://github.com/leanprover/elan) and initialize the pinned Lean dependency with `git submodule update --init external/upstream-anthropic-vp-vnp`. On the first build, `(cd lean && lake exe cache get)` downloads compiled mathlib objects.

```sh
python3 run_all.py
(cd lean && lake build && lake env lean Audit.lean)
```

The links below open local reproduction transcripts from the same sources. The badges link to GitHub Actions, where each successful run archives its own output. [Numerical results](results/numerical-checks.txt) · [81 Lean declaration reports](results/lean-axioms.txt)

## What is checked

| Paper location | Evidence | Entry point |
| --- | --- | --- |
| S3, S6 · channel isolation | Exact rational enumeration of 25 cuts at six points and 56 at seven. The least nonzero $\lvert s_I\rvert$ is respectively $8191/57344$ and $585/4096$. | [Cut enumeration](verification/check_cut_isolation.py) |
| S3–S4, S6 · nine-point residue | Independent amplitude evaluations by CSW and KLT give gravity $952661$ and the fixed-color gluon residue $84802$ modulo $1000003$. | [Nine-point check](verification/check_nine_point_residue.py) |
| S2, S4C, S6 · MHV color formula and four-row tensor | Nine exact rational cases, including Cauchy inversion on the applicable cases. At $k=4$ each diagonal row Gram matrix is $160I+32\,\mathrm{Swap}$, all 24 terminal norms are equal and positive, and all 552 mixed contractions vanish. | [Determinant and tensor checks](verification/check_mhv_det_and_k4_tensor.py) |
| S5 appendix, S6 · explicit color-string truncation | Exact evaluation of 64 adjoint Fourier entries. The squared moduli are $1/9$ (36), $1/6$ (24) and zero (4). Lean checks the Fourier entries, projection inequality and Haar averaging step under its stated hypotheses. | [Fourier check](verification/check_su3_fourier.py) · [Lean color modules](lean/README.md) |
| S1–S4 · on-shell kinematics, MHV formula, NMHV and full-weight residues | Lean checks the matching digits, determinant and tensor identities, specialization and Taylor tape. The matching-channel and chiral double-pole laws enter as two explicit record hypotheses. | [Physics inputs](lean/Amplitude/PhysicsKernel.lean) · [Module-by-module proof map](lean/README.md) |
| Eq. (10), S1–S4 · arbitrary scattering circuits and physical open sets | The written proof supplies legal charts, identifies the physical residues, and constructs a regular output lift for an arbitrary input circuit. Given the regular lift, Lean builds the division-free tape and applies the imported quantitative bound. | [Taylor compiler](lean/Amplitude/JetCompiler.lean) · [Rational-family bridge](lean/Amplitude/UpstreamBridge.lean) · [Centered-program bridge](lean/Amplitude/JetBridge.lean) |
| S6 · proof audit and external inputs | Each listed declaration has its axiom dependencies printed. CI checks every report and scans local Lean sources for unfinished proofs. Anthropic's full-coefficient bound builds under Lean 4.33.1. OpenAI's degree-component bound enters through its written Theorem 1.1, with its exact-circuit formalization pinned separately under 4.34.1. | [Audit](lean/Audit.lean) · [CI check](.github/check_lean_audit.py) · [Upstream pins and checksums](UPSTREAM_BOUNDS.md) |

## Citation and license

Cite Yaobo Zhang and the release tag `v1.0.0` (or the full Git commit used for verification) so that readers recover the same Lean manifest and upstream pins. The original artifact code is distributed under MIT. Each submodule retains its upstream license. [Software citation](CITATION.cff) · [License](LICENSE)

This work was supported by the National Natural Science Foundation of China (Grant No. 12605132), the Ningxia Natural Science Foundation (Grant No. 2026AAC030080), and the Research Start-up Fund for Young Faculty of Ningxia University.

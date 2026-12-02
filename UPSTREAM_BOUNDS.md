# Upstream permanent bounds

Equation (10) of *One Helicity Flip and the Complexity of Gluon and Graviton Tree Amplitudes* follows from the physical and algebraic arguments in SM S1–S4, independently of either upstream paper. Over $\mathbb C$, the permanent is VNP-complete. The border version of Valiant’s conjecture, $\mathrm{VNP}\not\subseteq\overline{\mathrm{VP}}$, therefore rules out polynomial-size exact circuit families for the three observables in the table. Each upstream paper gives its own quantitative lower bound for the permanent.

## What the scattering argument proves

Let $S_n$ count the gates of an exact binary rational circuit on the raw on-shell spinors of the indicated $n$-point tree observable. It may use field constants, division, shared intermediate values, and unbounded intermediate degree. Write $\underline L_{\mathbb C}$ for division-free, full-coefficient border circuit size.

| Observable and local proof | Unconditional bound | Multiplicities |
| --- | --- | --- |
| Four-dimensional NMHV Einstein graviton amplitude. SM S3–S4, Eqs. (S9) and (S13). | $\underline L_{\mathbb C}(\operatorname{Perm}_k)\le C(S_n+n)(k+1)^2$ | $k\ge 2$, $n\ge k^2+5$ |
| Fixed $\mathrm{SU}(N)$ NMHV gluon component, $N\ge2$. Colors $(E_{12},E_{21},H,\ldots,H)$ with $H=E_{11}-E_{22}$ and negative legs $1,2,3$. SM S2–S4, Eqs. (S12) and (S13). | $\underline L_{\mathbb C}(\operatorname{Perm}_k)\le C(S_n+n)(k+1)^2$ | $k\ge 2$, $n\ge k^2+5$ |
| Complete color- and helicity-summed pure-gluon weight $W_n$ at fixed $\mathrm{SU}(N)$, $N\ge2$. SM S4, Eqs. (S16) and (S17). | $\underline L_{\mathbb C}(\operatorname{Perm}_k)\le P_N(n,k)(S_n+1)$ for a polynomial $P_N$ | $k=2^d\ge4$, every $n\ge4k^2+10$, including odd $n$ |

Equation (S10) bounds the cost of division elimination in terms of the degree of the limiting polynomial. The resulting division-free circuit has constants in $\mathbb C(t)$. Every output coefficient is regular at $t=0$ and specializes there to the matching coefficient of the permanent. This gives the full-coefficient limit and, by projection, the degree-$k$ limit. Choosing $k=\Theta(\sqrt n)$ absorbs the polynomial overhead for either exponent below. The resulting bounds on the exact scattering circuits appear in Eq. (2) of the Letter. The cost of finite-relative-precision event evaluation is a separate open question in Sec. IV.

## External assumptions and formal verification

| Source | Hypothesis and result used in the Letter | Lean coverage at the pin |
| --- | --- | --- |
| Claude (Anthropic), *VP ≠ VNP over every field*, Hexagon 2611.00954v1, Theorems 1.1 and 1.4. | Theorem 1.4 extends the quantitative bound to division-free circuits over Laurent series. All output coefficients of $\operatorname{Perm}_k+tG$ specialize correctly, with $G$ having power-series coefficients. For each fixed characteristic other than 2 and sufficiently large $k$, the bound is $2^{\Omega((\log k)^{4/3})}$. | The statement `MainTheoremApprox` and proof `mainTheoremApprox` cover the quantitative full-coefficient border bound. [Statement](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/vp-vnp/Statement.lean#L48-L60) · [Proof](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/vp-vnp/Solution.lean#L39-L44) |
| OpenAI, *Circuit lower bounds for Hamiltonian cycle and the permanent*, 24 November 2026, Theorem 1.1. | The degree-$k$ coefficient vector lies in the Zariski closure, over the algebraic closure, of the degree-$k$ components of size-$s$ division-free circuit outputs. Other degrees are unrestricted. For the permanent in characteristic other than 2 the bound is $\exp(\Omega((\log k)^2/(\log\log k)^2))$. [Theorem and circuit model](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Circuit-lower-bounds-for-Hamiltonian-cycle-and-the-permanent-November-24-2026/build/intro.tex#L18-L51) | `OAI.Computability.VPVNP.corollary12` proves an eventual superpolynomial **exact** circuit lower bound. The quantitative degree-component bound used in the Letter rests on the written theorem. [Lean declaration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/VPVNP/Separation.lean#L31-L38) · [Authors’ scope statement](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/379.md#L33-L37) |

The pins use slightly different size conventions. Anthropic’s `Statement.Computes` counts every tape node, including variables and constants, and uses addition and multiplication. OpenAI’s Theorem 1.1 counts binary addition, subtraction and multiplication gates with free inputs. A binary circuit with $s$ arithmetic gates uses at most $2s+1$ distinct input leaves on the paths to its output. Replacing a subtraction by multiplication by $-1$ and addition changes the size by a constant factor. These conversions preserve both quantitative bounds. [Anthropic’s tape](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/vp-vnp/Statement.lean#L20-L27) · [OpenAI’s gate count](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Circuit-lower-bounds-for-Hamiltonian-cycle-and-the-permanent-November-24-2026/build/intro.tex#L42-L50)

## Snapshot and mirror locations

The following commits were read from both upstreams’ advertised `main` heads on 2026-12-02. Both public forks under `ybzhang-nxu` advertised the same commits on that date. GitHub identified each canonical repository below as the parent of the corresponding fork. Git records each dependency as a mode-`160000` gitlink. The SHA in that entry selects the version on checkout.

| Submodule path | Fork used for checkout | Canonical upstream and exact commit |
| --- | --- | --- |
| `external/upstream-anthropic-vp-vnp` | [`ybzhang-nxu/formal-math`](https://github.com/ybzhang-nxu/formal-math) | [anthropics/formal-math · `487d55985d80f85f6b749248c513ec43eae38336`](https://github.com/anthropics/formal-math/commit/487d55985d80f85f6b749248c513ec43eae38336) |
| `external/upstream-openai-permanent` | [`ybzhang-nxu/math`](https://github.com/ybzhang-nxu/math) | [openai/math · `3344da59991ed94f9ba711217b29c1d760badfa6`](https://github.com/openai/math/commit/3344da59991ed94f9ba711217b29c1d760badfa6) |

| PDF artifact | SHA-256 |
| --- | --- |
| [Cited Hexagon v1 PDF](https://hexagonmath.org/pdf/2611.00954v1) | `e6de6806c7fd939ff536451951b0c44231b3ad1b6148bdb33fcc4e3143268b88` |
| [Anthropic’s pinned repository PDF](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/vp-vnp/paper.pdf) | `882f5eefb1e067cc8c99ddfe660c10d1d67f9fcee7b69364bd0bab06c0c1f97c` |
| [OpenAI’s pinned repository PDF](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Circuit-lower-bounds-for-Hamiltonian-cycle-and-the-permanent-November-24-2026/paper.pdf) | `a7bab8a78dfe73c3f59f190d7c6cc289c30c6340e06afaa5514621f88e62be01` |

The two Anthropic PDFs have distinct byte hashes. Their extracted text agrees apart from the Hexagon version watermark. The Git mirror preserves the repository PDF. The Hexagon checksum identifies the separately distributed v1 file.

## Reproducing and updating a release

1. **Reproduce an existing version.** Check out the desired tag of the main repository and run `git submodule update --init --recursive`. Run `git ls-tree HEAD -- external/upstream-anthropic-vp-vnp external/upstream-openai-permanent` and `git submodule status`. Both gitlinks must show the recorded SHAs and each checkout must have the matching HEAD.
2. **Sync the forks.** With an authenticated fork-owner account, run `gh repo sync ybzhang-nxu/formal-math --source anthropics/formal-math --branch main` and `gh repo sync ybzhang-nxu/math --source openai/math --branch main`. If histories have diverged, inspect the differences before updating the mirror. Keep each released SHA reachable in its fork, for example with a retained tag. [GitHub CLI synchronization](https://cli.github.com/manual/gh_repo_sync)
3. **Review specific commits.** In each affected submodule, run `git fetch origin main`. Compare the candidate SHA with the canonical upstream and inspect the diff from the published pin. Read the theorem, field assumptions, border model, Lean declaration, and scope statement at that SHA. For a changed exponent or model, recheck the deduction after Eq. (10). Record which Lean targets were actually rebuilt. An unchanged declaration name alone does not establish equivalent coverage.
4. **Refresh the lock.** Run `git checkout --detach <reviewed-SHA>` inside the affected submodule. Update this table, the PDF checksums, source permalinks, and affected manuscript citations. From the main repository, stage the two changed paths as appropriate and this document. Review `git diff --cached --submodule=short`, commit, and push. In a clean checkout, repeat step 1 using the fork URLs.
5. **Publish a new release.** Tag the reviewed main-repository commit with a new version. Using a fresh tag name in `tag`, run `git tag -a "$tag" -m "Reviewed upstream bounds"`, `git push origin "refs/tags/$tag"`, then `gh release create "$tag" --verify-tag` with release notes listing the old and new SHAs, the verification performed, and any change to the mathematical conclusions. Keep earlier release tags at their original commits.

## Lean environments and bridge

| Source | Lean toolchain | Pinned mathlib | Role in this project |
| --- | --- | --- | --- |
| `external/upstream-anthropic-vp-vnp/vp-vnp` | `leanprover/lean4:v4.33.1` | `0df444a360eaa60ab8c11dca51a86af692955474` | The project in `lean/` imports `Solution.mainTheoremApprox` using the upstream `Statement.Approximates` predicate. |
| `external/upstream-openai-permanent/lean` | `leanprover/lean4:v4.34.1` | `d13f23b723b8a846827a245b89c10fc7d3f11612` | Separate environment documenting exact-circuit results. Its stronger quantitative degree-component estimate enters through the written theorem. |

The local bridge specializes Theorem 1.4 to the complex permanent. `Amplitude.Bridge.lower_bound_of_rational_family` embeds a division-free circuit over $\mathbb C(t)$ into the Laurent-series field at the same size, given a regular power-series lift whose constant term is the permanent. For a legal shared program at a regular center with such a lift for its truncated output, `Amplitude.Bridge.lower_bound_of_centered_program` constructs the division-free tape and applies this bound. [Rational-family bridge](lean/Amplitude/UpstreamBridge.lean) · [Centered-program bridge](lean/Amplitude/JetBridge.lean)

Sections S1–S4 supply the written argument from an arbitrary scattering circuit to these hypotheses. Section S6 identifies the physical inputs and the local algebra checked in Lean. From `lean/`, run `lake build && lake env lean Audit.lean` for the declaration-level dependency audit.

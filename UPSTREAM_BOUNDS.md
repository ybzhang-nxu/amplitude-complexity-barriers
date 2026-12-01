# Upstream permanent bounds

Equation (11) of *One Helicity Flip and the Complexity of Gluon and Graviton Tree Amplitudes* is the result proved in this project. The two upstream papers supply separate lower bounds for the permanent. Each can be applied to the same physics reduction over $\mathbb C$.

## What the scattering argument proves

Let $S_n$ count the gates of an exact binary rational circuit on the raw on-shell spinors of the indicated $n$-point tree observable. It may use field constants, division, shared intermediate values, and unbounded intermediate degree. Write $\underline L_{\mathbb C}$ for division-free, full-coefficient border circuit size.

| Observable and local proof | Unconditional bound | Multiplicities |
| --- | --- | --- |
| Four-dimensional NMHV Einstein graviton amplitude. Companion Theorem D, `thm:gravity-circuit`. | $\underline L_{\mathbb C}(\operatorname{Perm}_k)\le C(S_n+n)(k+1)^2$ | $k\ge 2$, $n\ge k^2+5$ |
| Fixed $\mathrm{SU}(N)$ NMHV gluon component, $N\ge2$. Colors $(E_{12},E_{21},H,\ldots,H)$ with $H=E_{11}-E_{22}$ and negative legs $1,2,3$. Companion Theorem E, `thm:fixed-ym-perm`. | $\underline L_{\mathbb C}(\operatorname{Perm}_k)\le C(S_n+n)(k+1)^2$ | $k\ge 2$, $n\ge k^2+5$ |
| Complete color- and helicity-summed pure-gluon weight $W_n$ at fixed $\mathrm{SU}(N)$, $N\ge2$. Companion Theorem G, `thm:weight-permanent`. | $\underline L_{\mathbb C}(\operatorname{Perm}_k)\le P_N(n,k)(S_n+1)$ for a polynomial $P_N$ | $k=2^d\ge4$, every $n\ge4k^2+10$, including odd $n$ |

The proof references in this table use the accompanying manuscript, *Complexity Barriers for Yang–Mills and Einstein Gravity in Four Dimensions* (`amplitude_barriers.tex`). The initial repository snapshot contains this dependency contract and its two gitlinks. Lemma 6.1 (`lem:jetborder`) eliminates divisions at polynomial output degree. The resulting division-free circuit has constants in $\mathbb C(t)$. Every output coefficient is regular at $t=0$ and specializes there to the matching coefficient of the permanent. This gives the full-coefficient limit and, by projection, the degree-$k$ limit. Choosing $k=\Theta(\sqrt n)$ absorbs the polynomial overhead for either exponent below. The consolidated statement in `helicity_permanent_letter.tex` is labeled `eq:reduction`. These limits concern exact arithmetic and coefficient vectors. They impose no numerical tolerance on a collider event.

## External assumptions and formal verification

| Source | Published claim used from the preprint | Lean coverage at the pin |
| --- | --- | --- |
| Claude (Anthropic), *VP ≠ VNP over every field*, Hexagon 2611.00954v1, Theorems 1.1 and 1.4. | Theorem 1.4 extends the quantitative bound to division-free circuits over Laurent series. All output coefficients of $\operatorname{Perm}_k+tG$ specialize correctly, with $G$ having power-series coefficients. For each fixed characteristic other than 2 and sufficiently large $k$, the bound is $2^{\Omega((\log k)^{4/3})}$. | The statement `MainTheoremApprox` and proof `mainTheoremApprox` cover the quantitative full-coefficient border bound. [Statement](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/vp-vnp/Statement.lean#L48-L60) · [Proof](https://github.com/anthropics/formal-math/blob/487d55985d80f85f6b749248c513ec43eae38336/vp-vnp/Solution.lean#L39-L44) |
| OpenAI, *Circuit lower bounds for Hamiltonian cycle and the permanent*, 24 November 2026, Theorem 1.1. | The degree-$k$ coefficient vector lies in the Zariski closure, over the algebraic closure, of the degree-$k$ components of size-$s$ division-free circuit outputs. Other degrees are unrestricted. For the permanent in characteristic other than 2 the bound is $\exp(\Omega((\log k)^2/(\log\log k)^2))$. [Theorem and circuit model](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Circuit-lower-bounds-for-Hamiltonian-cycle-and-the-permanent-November-24-2026/build/intro.tex#L18-L51) | `OAI.Computability.VPVNP.corollary12` proves an eventual superpolynomial **exact** circuit lower bound. The quantitative degree-component bound used in the Letter rests on the written theorem. [Lean declaration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Computability/VPVNP/Separation.lean#L31-L38) · [Authors’ scope statement](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/379.md#L25-L28) |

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
3. **Review specific commits.** In each affected submodule, run `git fetch origin main`. Compare the candidate SHA with the canonical upstream and inspect the diff from the published pin. Read the theorem, field assumptions, border model, Lean declaration, and scope statement at that SHA. For a changed exponent or model, recheck the deduction after Eq. (11). Record which Lean targets were actually rebuilt. An unchanged declaration name alone does not establish equivalent coverage.
4. **Refresh the lock.** Run `git checkout --detach <reviewed-SHA>` inside the affected submodule. Update this table, the PDF checksums, source permalinks, and affected manuscript citations. From the main repository, stage the two changed paths as appropriate and this document. Review `git diff --cached --submodule=short`, commit, and push. In a clean checkout, repeat step 1 using the fork URLs.
5. **Publish a new release.** Tag the reviewed main-repository commit with a new version. Using a fresh tag name in `tag`, run `git tag -a "$tag" -m "Reviewed upstream bounds"`, `git push origin "refs/tags/$tag"`, then `gh release create "$tag" --verify-tag` with release notes listing the old and new SHAs, the verification performed, and any change to the mathematical conclusions. Keep earlier release tags at their original commits.

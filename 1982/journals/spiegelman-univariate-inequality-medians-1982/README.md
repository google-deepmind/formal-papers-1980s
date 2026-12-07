# A Univariate Inequality for Medians (Spiegelman, 1982)

> This formalization is of the published version of the paper (DOI `10.6028/jres.087.009`) — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Clifford Spiegelman's 1982 paper *"A Univariate Inequality for Medians"*, proving the direct median-majorization inequality (including Marshall's quasiconvex extension and Tomkins' unconditional median inequality), the partial converse characterization via indicator-complement test functions, a sharp equal-$p$ theorem for continuous convex functions, formal counterexamples documenting two minor proof/clause boundary issues in the manuscript, and Jackson's $L^p$-quantile conjecture as an explicit `Prop` predicate under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *A Univariate Inequality for Medians*
- **Author(s)**: Clifford Spiegelman
- **Copyright**: Dedicated to the public domain under Creative Commons Public Domain Mark 1.0.
- **Source**: `spiegelman-univariate-inequality-medians-1982`; DOI: https://doi.org/10.6028/jres.087.009; Journal of Research of the National Bureau of Standards, Vol. 87, No. 1, pp. 71-74
- **Source Paper License**: Creative Commons Public Domain Mark 1.0 (https://creativecommons.org/publicdomain/mark/1.0/)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (see https://creativecommons.org/publicdomain/mark/1.0/).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source article. No endorsement by or affiliation with the original authors or copyright holders is implied. This Lean 4 formalization is distributed under the Apache-2.0 license (`LICENSE`).

## Module Overview & Source Correspondence

| Source Location (`main.tex`) | Mathematical Content | Lean 4 Declaration (`Papers.spiegelman_univariate_inequality_medians_1982.*`) |
| --- | --- | --- |
| `main.tex:31-34` | Median $M$ of a measure / random variable | `Medians.lean`: `IsMedian`, `IsRVMedian`, `isRVMedian_iff_isMedian_map` |
| `main.tex:36-41` | Largest closed median interval $[a, b]$ and $p$-median $pa + (1 - p)b$ | `Medians.lean`: `lowerMedian`, `upperMedian`, `pMedian`, `rvPMedian`, `isMedian_iff_mem_Icc`, `isMedian_pMedian`, `pMedian_antitone`, `pMedian_map_neg` |
| `main.tex:43, 65-68, 70` | Class $\Psi = \{1 - \chi_I : I \text{ bounded interval}\}$, Condition (3), stochastic dominance | `ConverseTheorem.lean`: `IsBoundedInterval`, `psiOfInterval`, `HasStochDom`, `SatisfiesCond3` |
| `main.tex:49-60, 149` | Direct part and Marshall's quasiconvex extension ($q = 0$) | `DirectTheorem.lean`: `direct_theorem_quasiconvex`, `direct_theorem`, `direct_theorem_rv` |
| `main.tex:57-62` | Equal-$p$ inequality ($q = p$) on continuous / open / $\mathbb{R}$ convex domains | `DirectTheorem.lean`: `direct_theorem_continuous_convex`, `direct_theorem_open_convex`, `direct_theorem_univ_convex` |
| `main.tex:62` | Counterexample to literal closed-support $q = p$ clause | `DirectTheorem.lean`: `counterexample_closed_support_p_eq_half` |
| `main.tex:72` | Tomkins' unconditional median inequality ($Y \equiv p\text{-med } X$) | `DirectTheorem.lean`: `tomkins_inequality_quasiconvex`, `tomkins_inequality` |
| `main.tex:64-70` | Partial converse theorem | `ConverseTheorem.lean`: `partial_converse`, `partial_converse_rv` |
| `main.tex:130-145` | Counterexample to converse test functions $\psi_1, \psi_2$ when $a = b$ | `ConverseTheorem.lean`: `counterexample_psi1_psi2_when_unique_median` |
| `main.tex:151` | Jackson $L^p$-quantile conjecture | `ConverseTheorem.lean`: `jacksonAsymmetricLoss`, `IsJacksonMinimizer`, `jacksonQuantileConjecture` |
| Witnesses | Non-degenerate joint-hypothesis non-vacuity witnesses | `DirectTheorem.lean`: `nonvacuity_direct_theorem`; `ConverseTheorem.lean`: `nonvacuity_partial_converse` |

## Conditional Hypotheses

- `ConverseTheorem.jacksonQuantileConjecture` (`main.tex:151`): States Spiegelman's closing conjecture for Dunham Jackson's asymmetric $L^p$-quantile minimizers (`jacksonAsymmetricLoss`, `IsJacksonMinimizer`), formalized as an explicit `Prop` predicate rather than an asserted theorem or axiom.

## Formalization Notes

- **Direct Theorem for arbitrary Borel probability measures (`main.tex:49-60, 106-125`)**: The manuscript's proof of the direct part assumes $G$ is continuous and strictly monotone (`main.tex:106`) and invokes standard approximation procedures (`main.tex:125`). The formalization (`DirectTheorem.direct_theorem_quasiconvex` and `DirectTheorem.direct_theorem`) proves the result directly for arbitrary Borel probability measures on $\mathbb{R}$ by decomposing the superlevel set $\{x \in J \mid \varphi(x) \ge m\}$ around the median interval $[a, b]$ via monotonicity of CDFs (`(1a)` and `(1b)`).
- **Equal-$p$ sharpness and boundary behavior (`main.tex:62`)**:
  - The `"In addition"` clause at `main.tex:62` asserts that if $\varphi$ is monotonic over $[a, b]$ and $p \le 0.5$, then $q$ may be taken equal to $p$. When $\varphi$ is convex and *continuous* on its convex support $J$—in particular whenever $J$ is open or $J = \mathbb{R}$—both endpoints of the median interval satisfy `lowerMedian (ν.map φ) ≤ lowerMedian (μ.map φ)` and `upperMedian (ν.map φ) ≤ upperMedian (μ.map φ)`, so `q = p` actually holds for **all** $p \in [0, 1]$ without requiring monotonicity on $[a, b]$ or $p \le 0.5$ (`direct_theorem_continuous_convex`, `direct_theorem_open_convex`, `direct_theorem_univ_convex`).
  - Conversely, under the literal closed-support wording ("defined on the support of both $F$ and $G$", `main.tex:57`), a convex function on a closed interval $J = [-1, 0]$ can jump upward at the boundary point $0 = a = b$. `counterexample_closed_support_p_eq_half` exhibits $\mu = \frac{1}{2}\mathrm{Unif}(-1, 0) + \frac{1}{2}\delta_0$, $\nu = \delta_0$, $a = b = 0$, $\varphi(x) = \mathbf{1}_{x \ge 0}$, and $p = 1/2$, satisfying all standing hypotheses and monotonicity on $[0, 0]$, yet $\frac{1}{2}\text{-med }\varphi(X) = 1/2 < 1 = \frac{1}{2}\text{-med }\varphi(Y)$.
- **Tomkins' inequality (`main.tex:72`)**: Applying the direct construction to $\nu = \delta_{p\text{-med } X}$ gives median interval $[m, m] \subseteq [a, b]$ (a strict subinterval when $a < b$), which is handled by the generalized subinterval helper `half_le_map_Ici_of_sublevel_convex` inside `tomkins_inequality_quasiconvex`.
- **Partial Converse (`main.tex:43, 64-70, 127-147`)**:
  - The theorem statement (`main.tex:64-70`) holds as stated (`partial_converse`, `partial_converse_rv`). Here "for all monotonic functions $\phi$" (`main.tex:70`) is formalized as `Monotone φ ∨ Antitone φ` (covering both $\phi(x) = x$ and $\phi(x) = -x$ used at `main.tex:129`).
  - In the manuscript's proof (`main.tex:129`), applying `(2)` to $\phi(x) = x$ and $\phi(x) = -x$ yields $[a_\nu, b_\nu] \subseteq [a_\mu, b_\mu]$ rather than directly $p\text{-med } X = p\text{-med } Y$; `partial_converse` derives equality of the median intervals ($a_\mu = a_\nu$ and $b_\mu = b_\nu$) using Condition `(3)` on bounded intervals $[-K, t]$ and $[t, K]$ for large $K$.
  - Furthermore, the specific test functions $\psi_1 = 1 - \chi_{(t, b]}$ and $\psi_2 = 1 - \chi_{(t, b)}$ in `main.tex:130-143` need not witness a violation of stochastic dominance when $X$ and $Y$ share a unique median ($a = b$), because $G(b) - F(b)$ or $G(b^-) - F(b^-)$ can exceed $G(t) - F(t)$. `counterexample_psi1_psi2_when_unique_median` exhibits discrete laws supported on $\{-2, -1, 0, 1\}$ with $a = b = 0$ and $F(-2) = 0.20 < 0.25 = G(-2)$, where both $\psi_1(X)$ and $\psi_2(X)$ strictly dominate $\psi_1(Y)$ and $\psi_2(Y)$. Replacing the upper endpoint $b$ by sufficiently large $K > b$ in `partial_converse` repairs the proof.
- **Background Karamata citation (`main.tex:23-27`)**: In the introductory motivation (`main.tex:23-27`), Karamata's theorem is quoted with $\mu(c, x] \ge 0$ (`main.tex:26`) instead of the integrated majorization condition $\int_c^x (F - G)(u)\,du \ge 0$; together with $\int_c^d d\mu = \int_c^d x\,d\mu = 0$, pointwise $\mu(c, x] \ge 0$ would force $F = G$. Since Karamata's theorem appears only as background context, this typo does not affect any formal theorem.

## Verification

All modules (`Medians.lean`, `DirectTheorem.lean`, `ConverseTheorem.lean`) compile `sorry`-free with zero warnings under Lean 4 (`v4.36.0`) and depend only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

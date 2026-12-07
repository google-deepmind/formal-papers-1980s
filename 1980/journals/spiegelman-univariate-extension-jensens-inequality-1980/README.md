# A Univariate Extension of Jensen's Inequality (Spiegelman, 1980)

> This formalization is of the published version of the paper (DOI `10.6028/jres.085.021`) — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Clifford H. Spiegelman's paper *"A Univariate Extension of Jensen's Inequality"* (1980).

## Source & Attribution

- **Paper**: Clifford H. Spiegelman, *"A Univariate Extension of Jensen's Inequality"*, *Journal of Research of the National Bureau of Standards*, Vol. 85, No. 5, September–October 1980, pp. 363–366.
- **DOI**: [`10.6028/jres.085.021`](https://doi.org/10.6028/jres.085.021)
- **Source License**: Public Domain (`CC-PDM-1.0`, `https://creativecommons.org/publicdomain/mark/1.0/`) as a 1980 publication of the U.S. National Bureau of Standards (a U.S. Federal Government work under 17 U.S.C. § 105).
- **Formalization License**: Apache-2.0 (see [`LICENSE`](LICENSE)).

## Main Results

| Paper Reference | Description | Module & Declarations |
|---|---|---|
| Condition `C` (`main.tex:38-39`) | Single-crossing dispersion condition `F(x) ≥ G(x)` (`x ≤ μ`) and `F(x) ≤ G(x)` (`x ≥ μ`), plus sharp `x < μ` variant `ConditionCSharp` | [`Defs.lean`](Papers/spiegelman_univariate_extension_jensens_inequality_1980/Defs.lean): `ConditionCFun`, `ConditionCSharpFun`, `ConditionC`, `ConditionCSharp` |
| **Theorem** (`main.tex:33-45`) | `∫ L(X) dF(X) ≤ ∫ L(X) dG(X)` for equal-mean distributions satisfying Condition `C` and concave `L` on an open interval | [`Theorem.lean`](Papers/spiegelman_univariate_extension_jensens_inequality_1980/Theorem.lean): `spiegelman_theorem`, `spiegelman_theorem_stieltjes` |
| Arbitrary interval (`main.tex:148`) | Extension of the Theorem to arbitrary convex domains `I : Set ℝ` (including boundary discontinuities) | [`Theorem.lean`](Papers/spiegelman_univariate_extension_jensens_inequality_1980/Theorem.lean): `spiegelman_theorem_any_interval` |
| Case 1 & integrability (`main.tex:122-141`) | Unconditional `EReal` inequality via `MeasureTheory.erealIntegral` (handling `∫ \|L\| dG = ∞`) and one-sided `Integrable L μF → Integrable L μG` strengthening | [`Theorem.lean`](Papers/spiegelman_univariate_extension_jensens_inequality_1980/Theorem.lean): `spiegelman_theorem_ereal`, `spiegelman_theorem_of_integrable_left` |
| Dirac reduction (`main.tex:47`) | Reduction to Jensen's inequality when `G = δ_μ`, plus endpoint counterexample for literal `ConditionC` | [`Theorem.lean`](Papers/spiegelman_univariate_extension_jensens_inequality_1980/Theorem.lean): `jensen_of_spiegelman`, `conditionCSharp_dirac`, `dirac_conditionC_counterexample` |
| Quantile bounds & `(1)` (`main.tex:64-72`) | `F⁻¹(G(X)) ≤ X` (`X < 0`), `X ≤ F⁻¹(G(X))` (`X > 0`) using `MeasureTheory.Measure.quantile`, flatness counterexample, and `∫ L(F⁻¹(G(X))) dG = ∫ L dF` | [`KimballAndQuantile.lean`](Papers/spiegelman_univariate_extension_jensens_inequality_1980/KimballAndQuantile.lean): `quantile_le_of_conditionCSharp_neg`, `le_quantile_of_conditionCSharp_pos`, `quantile_flat_counterexample`, `integral_quantile_comp_cdf_eq` |
| Kimball's inequality (`main.tex:93-98`) | Covariance inequality for antivarying functions and nonnegative-weight `(σ(X) - 1)` form | [`KimballAndQuantile.lean`](Papers/spiegelman_univariate_extension_jensens_inequality_1980/KimballAndQuantile.lean): `kimball_inequality_antivary`, `kimball_inequality`, `kimball_inequality_weighted` |
| **Application** (`main.tex:51-57`) | `E[L(Y₂)] ≤ E[L(Y₁)]` for `Yᵢ = X + Vᵢ(X)W` with `X ⟂ W`, `E[W] = 0`, `E[W²] < ∞`, `0 ≤ V₁(X) ≤ V₂(X)` a.s., and convex-domain generalization | [`Application.lean`](Papers/spiegelman_univariate_extension_jensens_inequality_1980/Application.lean): `spiegelman_application`, `spiegelman_application_on_convex` |
| Blood-lead geometric mean (`main.tex:57`) | Specialization `L(x) = x ^ (1 / n)` (`1 ≤ n`) giving `(E[Y₂ ^ (1 / n)]) ^ n ≤ (E[Y₁ ^ (1 / n)]) ^ n` | [`Application.lean`](Papers/spiegelman_univariate_extension_jensens_inequality_1980/Application.lean): `spiegelman_blood_lead_geometric_mean` |
| Witnesses | Unconditional non-vacuity, strict-gap, and Case 1 (`⊥`) witnesses for the headline theorems | [`Witnesses.lean`](Papers/spiegelman_univariate_extension_jensens_inequality_1980/Witnesses.lean): `spiegelman_theorem_witness`, `spiegelman_theorem_ereal_case1_witness`, `spiegelman_application_and_blood_lead_witness` |

## Formalization Notes

1. **Endpoint `X ≤ μ` in Condition `C` vs. the Dirac/Jensen remark (`main.tex:38-39, 47`)**:
   Literal `ConditionC` (`F(x) ≥ G(x)` for `x ≤ μ` and `F(x) ≤ G(x)` for `x ≥ μ`) forces `F(μ) = G(μ)`. When `G = δ_μ` and `F` places positive mass strictly above `μ` (for example `F = (1/2)(δ_{-1} + δ_1)` and `G = δ_0`), `F(0) = 1/2 < 1 = G(0)`, so literal `ConditionC` fails (`dirac_conditionC_counterexample`). Using strict inequality `x < μ` on the left branch (`ConditionCSharp`) suffices for the entire theorem, reduces cleanly to Jensen's inequality when `G = δ_μ` (`jensen_of_spiegelman`), and also covers the degenerate `V₁(x) = 0` branch in the Application.

2. **Strict monotonicity for the right quantile crossing (`main.tex:66`)**:
   While `F⁻¹(G(X)) ≤ X` for `X < 0` holds unconditionally whenever `0 < G(X)` (`quantile_le_of_conditionCSharp_neg`), the reverse inequality `X ≤ F⁻¹(G(X))` for `X > 0` requires strict increase below `X` (`∀ y < X, F y < F X`, matching Step 1's hypothesis at `main.tex:83`) together with `G(X) < 1` (`le_quantile_of_conditionCSharp_pos`). On flat intervals of `F`, the crossing can fail (`quantile_flat_counterexample`). Following the referee's suggestion at `main.tex:146`, the main theorem is proved directly via supporting supergradients at the mean and layer-cake ray dominance without assuming continuity or strict monotonicity of `F` and `G`.

3. **Conditional proof and standard-deviation nonnegativity in the Application (`main.tex:51-57`)**:
   Unconditionally, `(Y₂, Y₁)` need not satisfy global Condition `C` (or `ConditionCSharp`), as witnessed by `application_unconditional_conditionC_counterexample` (`X ∈ {1, 10}` uniform, `W ∈ {-1/2, 2}` with probabilities `(4/5, 1/5)`, `V₁ = (1/2, 0)`, `V₂ = (1/2, 1/2)`). Moreover, nonnegativity of the standard deviations `0 ≤ V₁(X)` a.s. is essential (`application_nonneg_V1_counterexample`). Applying Spiegelman's Theorem conditionally given `X = x` and integrating over `X` via Fubini's theorem (`IndepFun.map_prod_eq_prod_map_map`) proves `E[L(Y₂)] ≤ E[L(Y₁)]` cleanly without requiring the normalization `E[W²] = 1` (`spiegelman_application`, `spiegelman_blood_lead_geometric_mean`), and generalizes to arbitrary convex domains assuming only `W ∈ L¹` (`spiegelman_application_on_convex`). Similarly, `spiegelman_theorem`, `spiegelman_theorem_any_interval`, and `spiegelman_theorem_stieltjes` deduce `Integrable L μG` from `Integrable L μF`.

## Verification

All modules compile cleanly under Lean 4 (`v4.36.0`) with zero warnings (`warningAsError = true`), no `sorry`s, and only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

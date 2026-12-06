module

public import Mathlib.Probability.Independence.Basic
public import Papers.spiegelman_univariate_extension_jensens_inequality_1980.Theorem

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

/-!
# Spiegelman (1980) Application and Blood-Lead Geometric Mean

Formalizes the Application (`main.tex:51-58`) of Spiegelman (1980):
for independent random variables `X` and `W` with `E[W] = 0` and `E[W²] = 1`,
`Y₁ = X + V₁(X) W` and `Y₂ = X + V₂(X) W` lying in a convex set `I` a.s., with
`0 ≤ V₁(X) ≤ V₂(X)` a.s., and any concave function `L` on `I`, we have `E[L(Y₂)] ≤ E[L(Y₁)]`.

## Main results

* `spiegelman_application`: exact statement matching `main.tex:52-57` (with `E[W] = 0`,
  `E[W²] < ∞`, `0 ≤ V₁(X) ≤ V₂(X)` a.s., `Y₁, Y₂ > 0` a.s., and concave `L` on `Set.Ioi 0`).
* `spiegelman_application_on_convex`: generalized version for any convex set `I : Set ℝ`
  (assuming only `Integrable W P`, `E[W] = 0`, without needing `E[W²] = 1` or `X ∈ L¹`).
* `spiegelman_blood_lead_geometric_mean`: specialization to `L(x) = x ^ (1 / n)` for `1 ≤ n`
  showing `(E[Y₂ ^ (1 / n)]) ^ n ≤ (E[Y₁ ^ (1 / n)]) ^ n` (`main.tex:57`).
* `application_unconditional_conditionC_counterexample`: finite counterexample showing that
  `(Y₂, Y₁)` need not satisfy global `ConditionC` unconditionally, justifying the
  conditional-on-`X` proof via Fubini's theorem.
* `application_nonneg_V1_counterexample`: finite counterexample showing `0 ≤ V₁(X)` is essential
  when `V₁, V₂` are standard deviations.
-/

public section

open MeasureTheory Set Filter Function
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace Papers.spiegelman_univariate_extension_jensens_inequality_1980

/-! ### Conditional single-crossing and main Application -/

section Application

private lemma measurableSet_of_convex {I : Set ℝ} (hI : Convex ℝ I) : MeasurableSet I := by
  have hdiff : Set.Finite (I \ interior I) := finite_convex_diff_interior hI
  have hunion : I = interior I ∪ (I \ interior I) := by
    ext x
    exact ⟨fun hx => by by_cases h : x ∈ interior I <;> simp [hx, h],
      fun h => h.elim (fun hi => interior_subset hi) (fun hd => hd.1)⟩
  rw [hunion]
  exact isOpen_interior.measurableSet.union hdiff.measurableSet

private lemma conditionCSharp_affine_map (μW : Measure ℝ) [IsProbabilityMeasure μW]
    (x v₁ v₂ : ℝ) (hv₁ : 0 ≤ v₁) (hv₁₂ : v₁ ≤ v₂) :
    ConditionCSharp (μW.map (fun w => x + v₂ * w)) (μW.map (fun w => x + v₁ * w)) x := by
  rw [conditionCSharp_iff]
  have hf₁ : Measurable (fun w => x + v₁ * w) := by fun_prop
  have hf₂ : Measurable (fun w => x + v₂ * w) := by fun_prop
  have hcdf : ∀ (v : ℝ) (hf : Measurable (fun w => x + v * w)) (t : ℝ),
      ProbabilityTheory.cdf (μW.map (fun w => x + v * w)) t =
        μW.real {w | x + v * w ≤ t} := by
    intro v hf t
    rw [ProbabilityTheory.cdf_eq_real, map_measureReal_apply hf measurableSet_Iic]
    rfl
  constructor
  · intro t ht
    rw [hcdf v₁ hf₁ t, hcdf v₂ hf₂ t]
    rcases eq_or_lt_of_le hv₁ with rfl | hv₁_pos
    · have hemp : {w : ℝ | x + 0 * w ≤ t} = ∅ := by
        ext w; simp [not_le.mpr ht]
      rw [hemp, measureReal_empty]
      exact measureReal_nonneg
    · have hv₂_pos : 0 < v₂ := hv₁_pos.trans_le hv₁₂
      refine measureReal_mono (fun w hw => ?_) (measure_ne_top _ _)
      change x + v₁ * w ≤ t at hw
      change x + v₂ * w ≤ t
      have hvw : w ≤ (t - x) / v₁ := (le_div_iff₀ hv₁_pos).mpr (by linarith)
      have htx_neg : t - x < 0 := sub_neg.mpr ht
      have hinv : v₂⁻¹ ≤ v₁⁻¹ := inv_anti₀ hv₁_pos hv₁₂
      have hdiv : (t - x) / v₁ ≤ (t - x) / v₂ := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul_of_nonpos_left hinv htx_neg.le
      have hw₂ : w ≤ (t - x) / v₂ := hvw.trans hdiv
      have := (le_div_iff₀ hv₂_pos).mp hw₂
      linarith
  · intro t ht
    rw [hcdf v₁ hf₁ t, hcdf v₂ hf₂ t]
    rcases eq_or_lt_of_le hv₁ with rfl | hv₁_pos
    · have huniv : {w : ℝ | x + 0 * w ≤ t} = univ := by
        ext w; simp [ht]
      rw [huniv, probReal_univ]
      exact measureReal_mono (subset_univ _) |>.trans_eq probReal_univ
    · have hv₂_pos : 0 < v₂ := hv₁_pos.trans_le hv₁₂
      refine measureReal_mono (fun w hw => ?_) (measure_ne_top _ _)
      change x + v₂ * w ≤ t at hw
      change x + v₁ * w ≤ t
      have hvw : w ≤ (t - x) / v₂ := (le_div_iff₀ hv₂_pos).mpr (by linarith)
      have htx_nn : 0 ≤ t - x := sub_nonneg.mpr ht
      have hinv : v₂⁻¹ ≤ v₁⁻¹ := inv_anti₀ hv₁_pos hv₁₂
      have hdiv : (t - x) / v₂ ≤ (t - x) / v₁ := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left hinv htx_nn
      have hw₁ : w ≤ (t - x) / v₁ := hvw.trans hdiv
      have := (le_div_iff₀ hv₁_pos).mp hw₁
      linarith

private lemma integrable_of_integrable_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : Ω → ℝ} (hW : AEMeasurable W P)
    (hW2 : Integrable (fun ω => W ω ^ 2) P) : Integrable W P := by
  refine Integrable.mono' ((integrable_const (1 : ℝ)).add hW2) hW.aestronglyMeasurable ?_
  filter_upwards with ω
  dsimp only [Pi.add_apply]
  rw [Real.norm_eq_abs]
  nlinarith [sq_nonneg (|W ω| - 1), sq_abs (W ω)]

/-- General convex-set version of the Application in Spiegelman (1980, `main.tex:52-57`),
applied conditionally given `X = x` via Fubini's theorem (avoiding any need for `E[W²] = 1`
or `X ∈ L¹`). -/
theorem spiegelman_application_on_convex {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X W : Ω → ℝ} {V₁ V₂ : ℝ → ℝ} {I : Set ℝ} {L : ℝ → ℝ}
    (hX : AEMeasurable X P) (hW : AEMeasurable W P)
    (hV₁ : AEMeasurable V₁ (P.map X)) (hV₂ : AEMeasurable V₂ (P.map X))
    (hXW : X ⟂ᵢ[P] W) (hW_int : Integrable W P) (hW_mean : ∫ ω, W ω ∂P = 0)
    (hV₁_nn : ∀ᵐ ω ∂P, 0 ≤ V₁ (X ω)) (hV₁₂ : ∀ᵐ ω ∂P, V₁ (X ω) ≤ V₂ (X ω))
    (hL : ConcaveOn ℝ I L)
    (hY₁_mem : ∀ᵐ ω ∂P, X ω + V₁ (X ω) * W ω ∈ I)
    (hY₂_mem : ∀ᵐ ω ∂P, X ω + V₂ (X ω) * W ω ∈ I)
    (hLY₁ : Integrable (fun ω => L (X ω + V₁ (X ω) * W ω)) P)
    (hLY₂ : Integrable (fun ω => L (X ω + V₂ (X ω) * W ω)) P) :
    ∫ ω, L (X ω + V₂ (X ω) * W ω) ∂P ≤ ∫ ω, L (X ω + V₁ (X ω) * W ω) ∂P := by
  set μX : Measure ℝ := P.map X
  set μW : Measure ℝ := P.map W
  have hXW_prod : P.map (fun ω => (X ω, W ω)) = μX.prod μW :=
    hXW.map_prod_eq_prod_map_map hX hW
  have hXW_meas : AEMeasurable (fun ω => (X ω, W ω)) P := hX.prodMk hW
  set V₁' : ℝ → ℝ := hV₁.mk V₁
  set V₂' : ℝ → ℝ := hV₂.mk V₂
  have hmV₁' : Measurable V₁' := hV₁.measurable_mk
  have hmV₂' : Measurable V₂' := hV₂.measurable_mk
  have haeV₁ : V₁ =ᵐ[μX] V₁' := hV₁.ae_eq_mk
  have haeV₂ : V₂ =ᵐ[μX] V₂' := hV₂.ae_eq_mk
  have haeV₁_P : ∀ᵐ ω ∂P, V₁ (X ω) = V₁' (X ω) := ae_eq_comp hX haeV₁
  have haeV₂_P : ∀ᵐ ω ∂P, V₂ (X ω) = V₂' (X ω) := ae_eq_comp hX haeV₂
  let f₁ : ℝ × ℝ → ℝ := fun p => p.1 + V₁' p.1 * p.2
  let f₂ : ℝ × ℝ → ℝ := fun p => p.1 + V₂' p.1 * p.2
  have hmf₁ : Measurable f₁ := measurable_fst.add ((hmV₁'.comp measurable_fst).mul measurable_snd)
  have hmf₂ : Measurable f₂ := measurable_fst.add ((hmV₂'.comp measurable_fst).mul measurable_snd)
  have hI_meas : MeasurableSet I := measurableSet_of_convex hL.1
  have hf₁_mem_P : ∀ᵐ ω ∂P, f₁ (X ω, W ω) ∈ I := by
    filter_upwards [hY₁_mem, haeV₁_P] with ω hω heq
    change X ω + V₁' (X ω) * W ω ∈ I
    rw [← heq]; exact hω
  have hf₂_mem_P : ∀ᵐ ω ∂P, f₂ (X ω, W ω) ∈ I := by
    filter_upwards [hY₂_mem, haeV₂_P] with ω hω heq
    change X ω + V₂' (X ω) * W ω ∈ I
    rw [← heq]; exact hω
  have hf₁_mem_prod : ∀ᵐ p ∂(μX.prod μW), f₁ p ∈ I := by
    rw [← hXW_prod, ae_map_iff hXW_meas (hI_meas.preimage hmf₁)]
    exact hf₁_mem_P
  have hf₂_mem_prod : ∀ᵐ p ∂(μX.prod μW), f₂ p ∈ I := by
    rw [← hXW_prod, ae_map_iff hXW_meas (hI_meas.preimage hmf₂)]
    exact hf₂_mem_P
  have hL_meas₁ : AEStronglyMeasurable L ((μX.prod μW).map f₁) :=
    aestronglyMeasurable_of_concaveOn hL
      ((mem_ae_map_iff hmf₁.aemeasurable hI_meas).mpr hf₁_mem_prod)
  have hL_meas₂ : AEStronglyMeasurable L ((μX.prod μW).map f₂) :=
    aestronglyMeasurable_of_concaveOn hL
      ((mem_ae_map_iff hmf₂.aemeasurable hI_meas).mpr hf₂_mem_prod)
  have hLf₁_meas : AEStronglyMeasurable (fun p => L (f₁ p)) (μX.prod μW) :=
    hL_meas₁.comp_aemeasurable hmf₁.aemeasurable
  have hLf₂_meas : AEStronglyMeasurable (fun p => L (f₂ p)) (μX.prod μW) :=
    hL_meas₂.comp_aemeasurable hmf₂.aemeasurable
  have hLY₁' : Integrable (fun ω => L (f₁ (X ω, W ω))) P := by
    refine hLY₁.congr ?_
    filter_upwards [haeV₁_P] with ω heq
    change L (X ω + V₁ (X ω) * W ω) = L (X ω + V₁' (X ω) * W ω)
    rw [heq]
  have hLY₂' : Integrable (fun ω => L (f₂ (X ω, W ω))) P := by
    refine hLY₂.congr ?_
    filter_upwards [haeV₂_P] with ω heq
    change L (X ω + V₂ (X ω) * W ω) = L (X ω + V₂' (X ω) * W ω)
    rw [heq]
  have hInt₁ : Integrable (fun p => L (f₁ p)) (μX.prod μW) := by
    rw [← hXW_prod]
    exact (integrable_map_measure (by rw [hXW_prod]; exact hLf₁_meas) hXW_meas).mpr hLY₁'
  have hInt₂ : Integrable (fun p => L (f₂ p)) (μX.prod μW) := by
    rw [← hXW_prod]
    exact (integrable_map_measure (by rw [hXW_prod]; exact hLf₂_meas) hXW_meas).mpr hLY₂'
  have hEq₁ : ∫ ω, L (X ω + V₁ (X ω) * W ω) ∂P = ∫ x, (∫ w, L (f₁ (x, w)) ∂μW) ∂μX := by
    have hcongr : ∫ ω, L (X ω + V₁ (X ω) * W ω) ∂P = ∫ ω, L (f₁ (X ω, W ω)) ∂P := by
      refine integral_congr_ae ?_
      filter_upwards [haeV₁_P] with ω heq
      change L (X ω + V₁ (X ω) * W ω) = L (X ω + V₁' (X ω) * W ω)
      rw [heq]
    have him : ∫ p, L (f₁ p) ∂(P.map (fun ω => (X ω, W ω))) =
        ∫ ω, L (f₁ (X ω, W ω)) ∂P :=
      integral_map hXW_meas (by rw [hXW_prod]; exact hLf₁_meas)
    rw [hcongr, ← him, hXW_prod, integral_prod _ hInt₁]
  have hEq₂ : ∫ ω, L (X ω + V₂ (X ω) * W ω) ∂P = ∫ x, (∫ w, L (f₂ (x, w)) ∂μW) ∂μX := by
    have hcongr : ∫ ω, L (X ω + V₂ (X ω) * W ω) ∂P = ∫ ω, L (f₂ (X ω, W ω)) ∂P := by
      refine integral_congr_ae ?_
      filter_upwards [haeV₂_P] with ω heq
      change L (X ω + V₂ (X ω) * W ω) = L (X ω + V₂' (X ω) * W ω)
      rw [heq]
    have him : ∫ p, L (f₂ p) ∂(P.map (fun ω => (X ω, W ω))) =
        ∫ ω, L (f₂ (X ω, W ω)) ∂P :=
      integral_map hXW_meas (by rw [hXW_prod]; exact hLf₂_meas)
    rw [hcongr, ← him, hXW_prod, integral_prod _ hInt₂]
  rw [hEq₁, hEq₂]
  have hW_id_int : Integrable id μW :=
    (integrable_map_measure aestronglyMeasurable_id hW).mpr hW_int
  have hW_id_mean : ∫ w : ℝ, w ∂μW = 0 := by
    change ∫ w : ℝ, id w ∂(P.map W) = 0
    rw [integral_map hW aestronglyMeasurable_id]
    exact hW_mean
  have hV₁'_nn : ∀ᵐ x ∂μX, 0 ≤ V₁' x := by
    rw [ae_map_iff hX (measurableSet_le measurable_const hmV₁')]
    filter_upwards [hV₁_nn, haeV₁_P] with ω hnn heq
    change 0 ≤ V₁' (X ω)
    rw [← heq]; exact hnn
  have hV₁₂' : ∀ᵐ x ∂μX, V₁' x ≤ V₂' x := by
    rw [ae_map_iff hX (measurableSet_le hmV₁' hmV₂')]
    filter_upwards [hV₁₂, haeV₁_P, haeV₂_P] with ω hle heq1 heq2
    change V₁' (X ω) ≤ V₂' (X ω)
    rw [← heq1, ← heq2]; exact hle
  have hmono_ae :
      ∀ᵐ x ∂μX, ∫ w, L (f₂ (x, w)) ∂μW ≤ ∫ w, L (f₁ (x, w)) ∂μW := by
    filter_upwards [hV₁'_nn, hV₁₂', Measure.ae_ae_of_ae_prod hf₁_mem_prod,
      Measure.ae_ae_of_ae_prod hf₂_mem_prod, hInt₁.prod_right_ae, hInt₂.prod_right_ae]
      with x hx_nn hx_le hmem₁ hmem₂ hint₁ hint₂
    let g₁ : ℝ → ℝ := fun w => x + V₁' x * w
    let g₂ : ℝ → ℝ := fun w => x + V₂' x * w
    have hg₁ : Measurable g₁ := by fun_prop
    have hg₂ : Measurable g₂ := by fun_prop
    have hid₁ : Integrable id (μW.map g₁) := by
      rw [integrable_map_measure aestronglyMeasurable_id hg₁.aemeasurable]
      exact (integrable_const x).add (hW_id_int.const_mul (V₁' x))
    have hid₂ : Integrable id (μW.map g₂) := by
      rw [integrable_map_measure aestronglyMeasurable_id hg₂.aemeasurable]
      exact (integrable_const x).add (hW_id_int.const_mul (V₂' x))
    have hmean₁ : ∫ y, y ∂(μW.map g₁) = x := by
      change ∫ y, id y ∂(μW.map g₁) = x
      rw [integral_map hg₁.aemeasurable aestronglyMeasurable_id]
      change ∫ w, x + V₁' x * w ∂μW = x
      have hm1 : Integrable (fun w => V₁' x * w) μW := hW_id_int.const_mul (V₁' x)
      rw [integral_add (integrable_const x) hm1,
        integral_const, smul_eq_mul, probReal_univ, one_mul,
        integral_const_mul, hW_id_mean, mul_zero, add_zero]
    have hmean₂ : ∫ y, y ∂(μW.map g₂) = x := by
      change ∫ y, id y ∂(μW.map g₂) = x
      rw [integral_map hg₂.aemeasurable aestronglyMeasurable_id]
      change ∫ w, x + V₂' x * w ∂μW = x
      have hm2 : Integrable (fun w => V₂' x * w) μW := hW_id_int.const_mul (V₂' x)
      rw [integral_add (integrable_const x) hm2,
        integral_const, smul_eq_mul, probReal_univ, one_mul,
        integral_const_mul, hW_id_mean, mul_zero, add_zero]
    have hm₁_map : ∀ᵐ y ∂(μW.map g₁), y ∈ I :=
      (mem_ae_map_iff hg₁.aemeasurable hI_meas).mpr hmem₁
    have hm₂_map : ∀ᵐ y ∂(μW.map g₂), y ∈ I :=
      (mem_ae_map_iff hg₂.aemeasurable hI_meas).mpr hmem₂
    have hL_meas_g₂ : AEStronglyMeasurable L (μW.map g₂) :=
      aestronglyMeasurable_of_concaveOn hL hm₂_map
    have hL_meas_g₁ : AEStronglyMeasurable L (μW.map g₁) :=
      aestronglyMeasurable_of_concaveOn hL hm₁_map
    have hLg₂_int : Integrable L (μW.map g₂) :=
      (integrable_map_measure hL_meas_g₂ hg₂.aemeasurable).mpr hint₂
    have hLg₁_int : Integrable L (μW.map g₁) :=
      (integrable_map_measure hL_meas_g₁ hg₁.aemeasurable).mpr hint₁
    have hC : ConditionCSharp (μW.map g₂) (μW.map g₁) x :=
      conditionCSharp_affine_map μW x (V₁' x) (V₂' x) hx_nn hx_le
    have hineq := (spiegelman_theorem_of_integrable_left hL hm₂_map hm₁_map hid₂ hid₁
      hmean₂ hmean₁ hC hLg₂_int).2
    rw [integral_map hg₂.aemeasurable hL_meas_g₂,
      integral_map hg₁.aemeasurable hL_meas_g₁] at hineq
    exact hineq
  exact integral_mono_ae hInt₂.integral_prod_left hInt₁.integral_prod_left hmono_ae

/-- **Application of Spiegelman's Theorem** (`main.tex:52-57`):
for independent random variables `X` and `W` with `E[W] = 0`, `E[W²] < ∞`, `Y₁ = X + V₁(X) W`,
`Y₂ = X + V₂(X) W` positive a.s., and standard deviations `0 ≤ V₁(X) ≤ V₂(X)` a.s.,
`E[L(Y₂)] ≤ E[L(Y₁)]` for every concave function `L` on `(0, ∞)`. -/
theorem spiegelman_application {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X W : Ω → ℝ} {V₁ V₂ : ℝ → ℝ} {L : ℝ → ℝ}
    (hX : AEMeasurable X P) (hW : AEMeasurable W P)
    (hV₁ : AEMeasurable V₁ (P.map X)) (hV₂ : AEMeasurable V₂ (P.map X))
    (hXW : X ⟂ᵢ[P] W) (hW_mean : ∫ ω, W ω ∂P = 0)
    (hW2_int : Integrable (fun ω => W ω ^ 2) P)
    (hV₁_nn : ∀ᵐ ω ∂P, 0 ≤ V₁ (X ω)) (hV₁₂ : ∀ᵐ ω ∂P, V₁ (X ω) ≤ V₂ (X ω))
    (hL : ConcaveOn ℝ (Set.Ioi 0) L)
    (hY₁_pos : ∀ᵐ ω ∂P, 0 < X ω + V₁ (X ω) * W ω)
    (hY₂_pos : ∀ᵐ ω ∂P, 0 < X ω + V₂ (X ω) * W ω)
    (hLY₁ : Integrable (fun ω => L (X ω + V₁ (X ω) * W ω)) P)
    (hLY₂ : Integrable (fun ω => L (X ω + V₂ (X ω) * W ω)) P) :
    ∫ ω, L (X ω + V₂ (X ω) * W ω) ∂P ≤ ∫ ω, L (X ω + V₁ (X ω) * W ω) ∂P :=
  spiegelman_application_on_convex hX hW hV₁ hV₂ hXW (integrable_of_integrable_sq hW hW2_int)
    hW_mean hV₁_nn hV₁₂ hL hY₁_pos hY₂_pos hLY₁ hLY₂

/-- **Blood-lead geometric mean application** (`main.tex:57`): taking `L(x) = x ^ (1 / n)` for
`1 ≤ n`, increased noise `0 ≤ V₁(X) ≤ V₂(X)` decreases both `E[Y ^ (1 / n)]` and the
generalized geometric mean `(E[Y ^ (1 / n)]) ^ n`. -/
theorem spiegelman_blood_lead_geometric_mean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X W : Ω → ℝ} {V₁ V₂ : ℝ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hX : AEMeasurable X P) (hW : AEMeasurable W P)
    (hV₁ : AEMeasurable V₁ (P.map X)) (hV₂ : AEMeasurable V₂ (P.map X))
    (hXW : X ⟂ᵢ[P] W) (hW_mean : ∫ ω, W ω ∂P = 0)
    (hW2_int : Integrable (fun ω => W ω ^ 2) P)
    (hV₁_nn : ∀ᵐ ω ∂P, 0 ≤ V₁ (X ω)) (hV₁₂ : ∀ᵐ ω ∂P, V₁ (X ω) ≤ V₂ (X ω))
    (hY₁_pos : ∀ᵐ ω ∂P, 0 < X ω + V₁ (X ω) * W ω)
    (hY₂_pos : ∀ᵐ ω ∂P, 0 < X ω + V₂ (X ω) * W ω)
    (hLY₁ : Integrable (fun ω => (X ω + V₁ (X ω) * W ω) ^ (1 / (n : ℝ))) P)
    (hLY₂ : Integrable (fun ω => (X ω + V₂ (X ω) * W ω) ^ (1 / (n : ℝ))) P) :
    ∫ ω, (X ω + V₂ (X ω) * W ω) ^ (1 / (n : ℝ)) ∂P ≤
      ∫ ω, (X ω + V₁ (X ω) * W ω) ^ (1 / (n : ℝ)) ∂P ∧
    (∫ ω, (X ω + V₂ (X ω) * W ω) ^ (1 / (n : ℝ)) ∂P) ^ n ≤
      (∫ ω, (X ω + V₁ (X ω) * W ω) ^ (1 / (n : ℝ)) ∂P) ^ n := by
  have hp0 : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
  have hp1 : 1 / (n : ℝ) ≤ 1 := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    exact div_le_self zero_le_one hn1
  have hL : ConcaveOn ℝ (Set.Ioi 0) (fun x : ℝ => x ^ (1 / (n : ℝ))) :=
    (Real.concaveOn_rpow hp0 hp1).subset Set.Ioi_subset_Ici_self (convex_Ioi 0)
  have hle := spiegelman_application hX hW hV₁ hV₂ hXW hW_mean hW2_int hV₁_nn hV₁₂ hL
    hY₁_pos hY₂_pos hLY₁ hLY₂
  have hnn : 0 ≤ ∫ ω, (X ω + V₂ (X ω) * W ω) ^ (1 / (n : ℝ)) ∂P := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hY₂_pos] with ω hω
    exact Real.rpow_nonneg hω.le _
  exact ⟨hle, pow_le_pow_left₀ hnn hle n⟩

end Application

/-! ### Clarifying counterexamples for the Application -/

section ApplicationCounterexamples

private lemma two_dirac_integrable_and_integral (a b : ℝ) {p q : ℝ≥0∞}
    (hp : p ≠ ∞) (hq : q ≠ ∞) (f : ℝ → ℝ) :
    Integrable f (p • Measure.dirac a + q • Measure.dirac b) ∧
      ∫ x, f x ∂(p • Measure.dirac a + q • Measure.dirac b) =
        p.toReal * f a + q.toReal * f b := by
  have ha : Integrable f (p • Measure.dirac a) :=
    (integrable_dirac (by norm_num)).smul_measure hp
  have hb : Integrable f (q • Measure.dirac b) :=
    (integrable_dirac (by norm_num)).smul_measure hq
  refine ⟨ha.add_measure hb, ?_⟩
  rw [integral_add_measure ha hb, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, smul_eq_mul, smul_eq_mul]

private lemma two_dirac_prod_integrable_and_integral (a₁ b₁ a₂ b₂ : ℝ)
    {p₁ q₁ p₂ q₂ : ℝ≥0∞} (hp₁ : p₁ ≠ ∞) (hq₁ : q₁ ≠ ∞) (hp₂ : p₂ ≠ ∞) (hq₂ : q₂ ≠ ∞)
    (F : ℝ × ℝ → ℝ) (hF : Measurable F) :
    Integrable F ((p₁ • Measure.dirac a₁ + q₁ • Measure.dirac b₁).prod
        (p₂ • Measure.dirac a₂ + q₂ • Measure.dirac b₂)) ∧
      ∫ z, F z ∂((p₁ • Measure.dirac a₁ + q₁ • Measure.dirac b₁).prod
          (p₂ • Measure.dirac a₂ + q₂ • Measure.dirac b₂)) =
        p₁.toReal * (p₂.toReal * F (a₁, a₂) + q₂.toReal * F (a₁, b₂)) +
          q₁.toReal * (p₂.toReal * F (b₁, a₂) + q₂.toReal * F (b₁, b₂)) := by
  let μ₁ := p₁ • Measure.dirac a₁ + q₁ • Measure.dirac b₁
  let μ₂ := p₂ • Measure.dirac a₂ + q₂ • Measure.dirac b₂
  have h1 : IsFiniteMeasure μ₁ := ⟨by simp [μ₁, hp₁.lt_top, hq₁.lt_top]⟩
  have h2 : IsFiniteMeasure μ₂ := ⟨by simp [μ₂, hp₂.lt_top, hq₂.lt_top]⟩
  have hright : ∀ x, Integrable (fun y => F (x, y)) μ₂ :=
    fun x => (two_dirac_integrable_and_integral a₂ b₂ hp₂ hq₂ (fun y => F (x, y))).1
  have hnorm_int : Integrable (fun x => ∫ y, ‖F (x, y)‖ ∂μ₂) μ₁ :=
    (two_dirac_integrable_and_integral a₁ b₁ hp₁ hq₁ _).1
  have hint : Integrable F (μ₁.prod μ₂) :=
    (integrable_prod_iff hF.aestronglyMeasurable).mpr ⟨ae_of_all _ hright, hnorm_int⟩
  refine ⟨hint, ?_⟩
  rw [integral_prod _ hint]
  have hinner : (fun x => ∫ y, F (x, y) ∂μ₂) =
      fun x => p₂.toReal * F (x, a₂) + q₂.toReal * F (x, b₂) := by
    ext x
    exact (two_dirac_integrable_and_integral a₂ b₂ hp₂ hq₂ (fun y => F (x, y))).2
  rw [hinner]
  exact (two_dirac_integrable_and_integral a₁ b₁ hp₁ hq₁ _).2

private lemma two_dirac_ae {a b : ℝ} {p q : ℝ≥0∞} {Q : ℝ → Prop}
    (ha : Q a) (hb : Q b) :
    ∀ᵐ x ∂(p • Measure.dirac a + q • Measure.dirac b), Q x := by
  rw [ae_iff, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.dirac_apply, Measure.dirac_apply,
    indicator_of_notMem (by simp [ha]), indicator_of_notMem (by simp [hb])]
  simp

private lemma two_dirac_prod_ae {a₁ b₁ a₂ b₂ : ℝ} {p₁ q₁ p₂ q₂ : ℝ≥0∞}
    {Q : ℝ × ℝ → Prop} (hQ : MeasurableSet {z | Q z})
    (h11 : Q (a₁, a₂)) (h12 : Q (a₁, b₂)) (h21 : Q (b₁, a₂)) (h22 : Q (b₁, b₂)) :
    ∀ᵐ z ∂((p₁ • Measure.dirac a₁ + q₁ • Measure.dirac b₁).prod
        (p₂ • Measure.dirac a₂ + q₂ • Measure.dirac b₂)), Q z := by
  rw [Measure.ae_prod_iff_ae_ae hQ]
  exact two_dirac_ae (two_dirac_ae h11 h12) (two_dirac_ae h21 h22)

/-- Counterexample showing that in the Application (`main.tex:52-57`), `(Y₂, Y₁)` need **not**
satisfy global `ConditionC` (or `ConditionCSharp`) unconditionally: with `X ∈ {1, 10}` uniform,
`W ∈ {-1/2, 2}` with probabilities `(4/5, 1/5)`, `V₁ = (1/2, 0)`, and `V₂ = (1/2, 1/2)`, all
hypotheses hold and `E[Y₁] = E[Y₂] = 11/2`, yet `cdf (P.map Y₁) (98/10) = 1/2 < 9/10 =
cdf (P.map Y₂) (98/10)` at `98/10 > 11/2`. This justifies proving the Application by applying
Spiegelman's Theorem conditionally given `X = x`. -/
theorem application_unconditional_conditionC_counterexample :
    ∃ (μX μW : Measure ℝ) (_ : IsProbabilityMeasure μX) (_ : IsProbabilityMeasure μW)
      (V₁ V₂ : ℝ → ℝ),
      let P : Measure (ℝ × ℝ) := μX.prod μW
      let X : ℝ × ℝ → ℝ := Prod.fst
      let W : ℝ × ℝ → ℝ := Prod.snd
      let Y₁ : ℝ × ℝ → ℝ := fun p => X p + V₁ (X p) * W p
      let Y₂ : ℝ × ℝ → ℝ := fun p => X p + V₂ (X p) * W p
      X ⟂ᵢ[P] W ∧ (∫ p, W p ∂P = 0) ∧ Integrable (fun p => W p ^ 2) P ∧
      (∫ p, W p ^ 2 ∂P = 1) ∧
      (∀ p, 0 ≤ V₁ (X p)) ∧ (∀ p, V₁ (X p) ≤ V₂ (X p)) ∧
      (∀ᵐ p ∂P, 0 < Y₁ p) ∧ (∀ᵐ p ∂P, 0 < Y₂ p) ∧
      (∫ p, Y₁ p ∂P = 11 / 2) ∧ (∫ p, Y₂ p ∂P = 11 / 2) ∧
      ¬ ConditionCSharp (P.map Y₂) (P.map Y₁) (11 / 2) := by
  let μX : Measure ℝ :=
    ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac 1 + ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac 10
  let μW : Measure ℝ :=
    ((4 / 5 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (-1 / 2) + ((1 / 5 : ℝ≥0) : ℝ≥0∞) • Measure.dirac 2
  have hPX : IsProbabilityMeasure μX := by
    refine ⟨?_⟩
    simp only [μX, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact_mod_cast (by norm_num : (1 / 2 : ℝ≥0) + 1 / 2 = 1)
  have hPW : IsProbabilityMeasure μW := by
    refine ⟨?_⟩
    simp only [μW, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact_mod_cast (by norm_num : (4 / 5 : ℝ≥0) + 1 / 5 = 1)
  let V₁ : ℝ → ℝ := fun x => if x < 5 then 1 / 2 else 0
  let V₂ : ℝ → ℝ := fun _ => 1 / 2
  refine ⟨μX, μW, hPX, hPW, V₁, V₂, ?_⟩
  dsimp only
  let P : Measure (ℝ × ℝ) := μX.prod μW
  have hp1 : ((1 / 2 : ℝ≥0) : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
  have hp45 : ((4 / 5 : ℝ≥0) : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
  have hp15 : ((1 / 5 : ℝ≥0) : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
  have hind : (Prod.fst : ℝ × ℝ → ℝ) ⟂ᵢ[P] (Prod.snd : ℝ × ℝ → ℝ) :=
    ProbabilityTheory.indepFun_prod measurable_id measurable_id
  have hW_eval := two_dirac_prod_integrable_and_integral 1 10 (-1 / 2) 2 hp1 hp1 hp45 hp15
    (fun p => p.2) measurable_snd
  have hW2_eval := two_dirac_prod_integrable_and_integral 1 10 (-1 / 2) 2 hp1 hp1 hp45 hp15
    (fun p => p.2 ^ 2) (measurable_snd.pow_const 2)
  have hmV₁ : Measurable V₁ := Measurable.ite measurableSet_Iio measurable_const measurable_const
  have hmY₁ : Measurable (fun p : ℝ × ℝ => p.1 + V₁ p.1 * p.2) :=
    measurable_fst.add ((hmV₁.comp measurable_fst).mul measurable_snd)
  have hmY₂ : Measurable (fun p : ℝ × ℝ => p.1 + V₂ p.1 * p.2) := by fun_prop
  have hY₁_eval := two_dirac_prod_integrable_and_integral 1 10 (-1 / 2) 2 hp1 hp1 hp45 hp15
    (fun p => p.1 + V₁ p.1 * p.2) hmY₁
  have hY₂_eval := two_dirac_prod_integrable_and_integral 1 10 (-1 / 2) 2 hp1 hp1 hp45 hp15
    (fun p => p.1 + V₂ p.1 * p.2) hmY₂
  have hW_mean : ∫ p : ℝ × ℝ, p.2 ∂P = 0 := by
    rw [hW_eval.2]; norm_num
  have hW2_mean : ∫ p : ℝ × ℝ, p.2 ^ 2 ∂P = 1 := by
    rw [hW2_eval.2]; norm_num
  have hY₁_mean : ∫ p : ℝ × ℝ, p.1 + V₁ p.1 * p.2 ∂P = 11 / 2 := by
    rw [hY₁_eval.2]; simp only [V₁]; norm_num
  have hY₂_mean : ∫ p : ℝ × ℝ, p.1 + V₂ p.1 * p.2 ∂P = 11 / 2 := by
    rw [hY₂_eval.2]; simp only [V₂]; norm_num
  have hY₁_pos : ∀ᵐ p ∂P, 0 < p.1 + V₁ p.1 * p.2 :=
    two_dirac_prod_ae (hmY₁ measurableSet_Ioi)
      (by dsimp only [V₁]; norm_num) (by dsimp only [V₁]; norm_num)
      (by dsimp only [V₁]; norm_num) (by dsimp only [V₁]; norm_num)
  have hY₂_pos : ∀ᵐ p ∂P, 0 < p.1 + V₂ p.1 * p.2 :=
    two_dirac_prod_ae (hmY₂ measurableSet_Ioi)
      (by dsimp only [V₂]; norm_num) (by dsimp only [V₂]; norm_num)
      (by dsimp only [V₂]; norm_num) (by dsimp only [V₂]; norm_num)
  refine ⟨hind, hW_mean, hW2_eval.1, hW2_mean, ?_, ?_, hY₁_pos, hY₂_pos, hY₁_mean, hY₂_mean, ?_⟩
  · intro p; simp only [V₁]; split_ifs <;> norm_num
  · intro p; simp only [V₁, V₂]; split_ifs <;> norm_num
  · intro hC
    have hle : ProbabilityTheory.cdf (P.map (fun p => p.1 + V₂ p.1 * p.2)) (98 / 10) ≤
        ProbabilityTheory.cdf (P.map (fun p => p.1 + V₁ p.1 * p.2)) (98 / 10) :=
      hC.2 (98 / 10) (by norm_num)
    have hcdf₁ :
        ProbabilityTheory.cdf (P.map (fun p => p.1 + V₁ p.1 * p.2)) (98 / 10) = 1 / 2 := by
      rw [ProbabilityTheory.cdf_eq_real, map_measureReal_apply hmY₁ measurableSet_Iic,
        ← integral_indicator_one (hmY₁ measurableSet_Iic)]
      have hmeas_ind : Measurable ((fun p : ℝ × ℝ => p.1 + V₁ p.1 * p.2) ⁻¹' Iic (98 / 10)
          |>.indicator (fun _ => (1 : ℝ))) :=
        measurable_const.indicator (hmY₁ measurableSet_Iic)
      change ∫ z, ((fun p : ℝ × ℝ => p.1 + V₁ p.1 * p.2) ⁻¹' Iic (98 / 10)).indicator
        (fun _ => (1 : ℝ)) z ∂(μX.prod μW) = 1 / 2
      rw [(two_dirac_prod_integrable_and_integral 1 10 (-1 / 2) 2 hp1 hp1 hp45 hp15
        _ hmeas_ind).2]
      dsimp only [Set.indicator, Set.mem_preimage, Set.mem_Iic, V₁]
      split_ifs <;> norm_num at *
    have hcdf₂ :
        ProbabilityTheory.cdf (P.map (fun p => p.1 + V₂ p.1 * p.2)) (98 / 10) = 9 / 10 := by
      rw [ProbabilityTheory.cdf_eq_real, map_measureReal_apply hmY₂ measurableSet_Iic,
        ← integral_indicator_one (hmY₂ measurableSet_Iic)]
      have hmeas_ind : Measurable ((fun p : ℝ × ℝ => p.1 + V₂ p.1 * p.2) ⁻¹' Iic (98 / 10)
          |>.indicator (fun _ => (1 : ℝ))) :=
        measurable_const.indicator (hmY₂ measurableSet_Iic)
      change ∫ z, ((fun p : ℝ × ℝ => p.1 + V₂ p.1 * p.2) ⁻¹' Iic (98 / 10)).indicator
        (fun _ => (1 : ℝ)) z ∂(μX.prod μW) = 9 / 10
      rw [(two_dirac_prod_integrable_and_integral 1 10 (-1 / 2) 2 hp1 hp1 hp45 hp15
        _ hmeas_ind).2]
      dsimp only [Set.indicator, Set.mem_preimage, Set.mem_Iic, V₂]
      split_ifs <;> norm_num at *
    linarith

/-- Counterexample showing that the nonnegativity hypothesis `0 ≤ V₁(X)` (standard deviations) is
essential in `spiegelman_application`: with `X = 3`, `W ∈ {-1, 1}` fair coin (`E[W] = 0`,
`E[W²] = 1`), `V₁ = -1 < 0 = V₂`, `Y₁ ∈ {2, 4}` and `Y₂ = 3` are positive, and `L(x) = -x²` is
concave on `(0, ∞)`, yet `E[L(Y₁)] = -10 < -9 = E[L(Y₂)]`. -/
theorem application_nonneg_V1_counterexample :
    ∃ (μX μW : Measure ℝ) (_ : IsProbabilityMeasure μX) (_ : IsProbabilityMeasure μW)
      (V₁ V₂ L : ℝ → ℝ),
      let P : Measure (ℝ × ℝ) := μX.prod μW
      let X : ℝ × ℝ → ℝ := Prod.fst
      let W : ℝ × ℝ → ℝ := Prod.snd
      X ⟂ᵢ[P] W ∧ (∫ p, W p ∂P = 0) ∧ Integrable (fun p => W p ^ 2) P ∧
      (∫ p, W p ^ 2 ∂P = 1) ∧
      (∀ p, V₁ (X p) ≤ V₂ (X p)) ∧ ConcaveOn ℝ (Set.Ioi 0) L ∧
      (∀ᵐ p ∂P, 0 < X p + V₁ (X p) * W p) ∧ (∀ᵐ p ∂P, 0 < X p + V₂ (X p) * W p) ∧
      ∫ p, L (X p + V₁ (X p) * W p) ∂P < ∫ p, L (X p + V₂ (X p) * W p) ∂P := by
  let μX : Measure ℝ :=
    ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac 3 + ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac 3
  let μW : Measure ℝ :=
    ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (-1) + ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac 1
  have hPX : IsProbabilityMeasure μX := by
    refine ⟨?_⟩
    simp only [μX, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact_mod_cast (by norm_num : (1 / 2 : ℝ≥0) + 1 / 2 = 1)
  have hPW : IsProbabilityMeasure μW := by
    refine ⟨?_⟩
    simp only [μW, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact_mod_cast (by norm_num : (1 / 2 : ℝ≥0) + 1 / 2 = 1)
  let V₁ : ℝ → ℝ := fun _ => -1
  let V₂ : ℝ → ℝ := fun _ => 0
  let L : ℝ → ℝ := fun x => -x ^ 2
  refine ⟨μX, μW, hPX, hPW, V₁, V₂, L, ?_⟩
  dsimp only
  let P : Measure (ℝ × ℝ) := μX.prod μW
  have hp1 : ((1 / 2 : ℝ≥0) : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
  have hind : (Prod.fst : ℝ × ℝ → ℝ) ⟂ᵢ[P] (Prod.snd : ℝ × ℝ → ℝ) :=
    ProbabilityTheory.indepFun_prod measurable_id measurable_id
  have hW_eval := two_dirac_prod_integrable_and_integral 3 3 (-1) 1 hp1 hp1 hp1 hp1
    (fun p => p.2) measurable_snd
  have hW2_eval := two_dirac_prod_integrable_and_integral 3 3 (-1) 1 hp1 hp1 hp1 hp1
    (fun p => p.2 ^ 2) (measurable_snd.pow_const 2)
  have hmY₁ : Measurable (fun p : ℝ × ℝ => p.1 + V₁ p.1 * p.2) := by fun_prop
  have hmY₂ : Measurable (fun p : ℝ × ℝ => p.1 + V₂ p.1 * p.2) := by fun_prop
  have hLY₁_eval := two_dirac_prod_integrable_and_integral 3 3 (-1) 1 hp1 hp1 hp1 hp1
    (fun p => L (p.1 + V₁ p.1 * p.2)) (by fun_prop)
  have hLY₂_eval := two_dirac_prod_integrable_and_integral 3 3 (-1) 1 hp1 hp1 hp1 hp1
    (fun p => L (p.1 + V₂ p.1 * p.2)) (by fun_prop)
  have hL_conc : ConcaveOn ℝ (Set.Ioi 0) L := by
    refine ⟨convex_Ioi 0, fun x _ y _ a b ha hb hab => ?_⟩
    simp only [L, smul_eq_mul]
    nlinarith [sq_nonneg (x - y), mul_nonneg ha hb]
  refine ⟨hind, by rw [hW_eval.2]; norm_num, hW2_eval.1, by rw [hW2_eval.2]; norm_num,
    fun _ => by norm_num [V₁, V₂], hL_conc, ?_, ?_, ?_⟩
  · exact two_dirac_prod_ae (hmY₁ measurableSet_Ioi)
      (by dsimp only [V₁]; norm_num) (by dsimp only [V₁]; norm_num)
      (by dsimp only [V₁]; norm_num) (by dsimp only [V₁]; norm_num)
  · exact two_dirac_prod_ae (hmY₂ measurableSet_Ioi)
      (by dsimp only [V₂]; norm_num) (by dsimp only [V₂]; norm_num)
      (by dsimp only [V₂]; norm_num) (by dsimp only [V₂]; norm_num)
  · rw [hLY₁_eval.2, hLY₂_eval.2]
    simp only [L, V₁, V₂]
    norm_num

end ApplicationCounterexamples

end Papers.spiegelman_univariate_extension_jensens_inequality_1980

module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.spiegelman_univariate_extension_jensens_inequality_1980.Defs
public import TauCeti.Probability.Quantile

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

/-!
# Kimball's Inequality and Quantile Representation for Spiegelman (1980)

Formalizes the auxiliary analytical tools from the Step 1 proof of Spiegelman (1980):

1. **Kimball's inequality** (`main.tex:93-98`): the covariance of an increasing function and a
   decreasing function is nonpositive, in both unweighted probability-measure form and the
   nonnegative-weight `σ(X) - 1` form used in equation `(2)`.
2. **Quantile crossing bounds** (`main.tex:64-68`): `F⁻¹(G(X)) ≤ X` for `X < 0` and
   `X ≤ F⁻¹(G(X))` for `X > 0` (under strict increase of `F` for the right branch), hence
   `σ(X) = F⁻¹(G(X)) / X ≥ 1`, together with a counterexample showing strict monotonicity is
   needed when `F` has flat regions.
3. **Quantile change-of-variables identity** (`main.tex:72`, equation `(1)`):
   `∫ L(F⁻¹(G(X))) dG(X) = ∫ L(X) dF(X)` when `G` is continuous.
-/

public section

open MeasureTheory Set Filter Function
open scoped ENNReal Topology ProbabilityTheory

namespace Papers.spiegelman_univariate_extension_jensens_inequality_1980

/-! ### Kimball's inequality -/

section Kimball

/-- General **Kimball's inequality** (covariance of antivarying functions is nonpositive,
`main.tex:93-98`): for any probability measure `ν` on `α` and `ν`-integrable functions `f, g` with
`f * g` also `ν`-integrable and `∀ x y, (f x - f y) * (g x - g y) ≤ 0`,
`∫ x, f x * g x ∂ν ≤ (∫ x, f x ∂ν) * (∫ x, g x ∂ν)`. -/
theorem kimball_inequality_antivary {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsProbabilityMeasure ν] {f g : α → ℝ}
    (hf : Integrable f ν) (hg : Integrable g ν) (hfg : Integrable (fun x => f x * g x) ν)
    (hanti : ∀ x y, (f x - f y) * (g x - g y) ≤ 0) :
    ∫ x, f x * g x ∂ν ≤ (∫ x, f x ∂ν) * (∫ x, g x ∂ν) := by
  have hint1 : Integrable (fun p : α × α => f p.1 * g p.1) (ν.prod ν) := hfg.comp_fst ν
  have hint2 : Integrable (fun p : α × α => f p.1 * g p.2) (ν.prod ν) := hf.mul_prod hg
  have hint3 : Integrable (fun p : α × α => f p.2 * g p.1) (ν.prod ν) := (hf.mul_prod hg).swap
  have hint4 : Integrable (fun p : α × α => f p.2 * g p.2) (ν.prod ν) := hfg.comp_snd ν
  have hprod_nonpos :
      ∫ p : α × α, (f p.1 - f p.2) * (g p.1 - g p.2) ∂(ν.prod ν) ≤ 0 :=
    integral_nonpos fun p => hanti p.1 p.2
  have hexpand :
      (fun p : α × α => (f p.1 - f p.2) * (g p.1 - g p.2)) =
        fun p : α × α =>
          (f p.1 * g p.1 - f p.1 * g p.2) - (f p.2 * g p.1 - f p.2 * g p.2) := by
    ext p; ring
  have hsub12 :
      ∫ p : α × α, (f p.1 * g p.1 - f p.1 * g p.2) - (f p.2 * g p.1 - f p.2 * g p.2)
          ∂(ν.prod ν) =
        (∫ p : α × α, f p.1 * g p.1 - f p.1 * g p.2 ∂(ν.prod ν)) -
          (∫ p : α × α, f p.2 * g p.1 - f p.2 * g p.2 ∂(ν.prod ν)) :=
    integral_sub (hint1.sub hint2) (hint3.sub hint4)
  have hsub1 :
      ∫ p : α × α, f p.1 * g p.1 - f p.1 * g p.2 ∂(ν.prod ν) =
        (∫ p : α × α, f p.1 * g p.1 ∂(ν.prod ν)) -
          (∫ p : α × α, f p.1 * g p.2 ∂(ν.prod ν)) :=
    integral_sub hint1 hint2
  have hsub2 :
      ∫ p : α × α, f p.2 * g p.1 - f p.2 * g p.2 ∂(ν.prod ν) =
        (∫ p : α × α, f p.2 * g p.1 ∂(ν.prod ν)) -
          (∫ p : α × α, f p.2 * g p.2 ∂(ν.prod ν)) :=
    integral_sub hint3 hint4
  rw [hexpand, hsub12, hsub1, hsub2] at hprod_nonpos
  have h1 : ∫ p : α × α, f p.1 * g p.1 ∂(ν.prod ν) = ∫ x, f x * g x ∂ν := by
    rw [integral_prod _ hint1]
    simp
  have h2 : ∫ p : α × α, f p.1 * g p.2 ∂(ν.prod ν) = (∫ x, f x ∂ν) * ∫ y, g y ∂ν := by
    rw [integral_prod _ hint2]
    simp [integral_const_mul, integral_mul_const]
  have h3 : ∫ p : α × α, f p.2 * g p.1 ∂(ν.prod ν) = (∫ x, f x ∂ν) * ∫ y, g y ∂ν := by
    rw [integral_prod _ hint3]
    simp [integral_mul_const, mul_comm]
  have h4 : ∫ p : α × α, f p.2 * g p.2 ∂(ν.prod ν) = ∫ x, f x * g x ∂ν := by
    rw [integral_prod _ hint4]
    simp
  rw [h1, h2, h3, h4] at hprod_nonpos
  linarith

/-- **Kimball's inequality** (`main.tex:93-98`) for a monotone function `f` and an antitone
function `g` on a linearly ordered space `α`. -/
theorem kimball_inequality {α : Type*} [LinearOrder α] [MeasurableSpace α] {ν : Measure α}
    [IsProbabilityMeasure ν] {f g : α → ℝ} (hf_mono : Monotone f) (hg_anti : Antitone g)
    (hf : Integrable f ν) (hg : Integrable g ν) (hfg : Integrable (fun x => f x * g x) ν) :
    ∫ x, f x * g x ∂ν ≤ (∫ x, f x ∂ν) * (∫ x, g x ∂ν) := by
  refine kimball_inequality_antivary hf hg hfg fun x y => ?_
  rcases le_total x y with hxy | hyx
  · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hf_mono hxy))
      (sub_nonneg.mpr (hg_anti hxy))
  · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hf_mono hyx))
      (sub_nonpos.mpr (hg_anti hyx))

/-- Weighted **Kimball's inequality** matching `main.tex:94-98`: for a nonnegative weight
`w : α → ℝ` with positive integral `0 < ∫ w ∂ν`, monotone `f`, and antitone `g`,
`∫ f * g * w ∂ν ≤ (∫ w ∂ν)⁻¹ * (∫ f * w ∂ν) * (∫ g * w ∂ν)`. -/
theorem kimball_inequality_weighted {α : Type*} [LinearOrder α] [MeasurableSpace α] {ν : Measure α}
    [IsFiniteMeasure ν] {f g w : α → ℝ} (hf_mono : Monotone f) (hg_anti : Antitone g)
    (hw_nn : ∀ x, 0 ≤ w x) (hw_pos : 0 < ∫ x, w x ∂ν)
    (hw : Integrable w ν) (hfw : Integrable (fun x => f x * w x) ν)
    (hgw : Integrable (fun x => g x * w x) ν)
    (hfgw : Integrable (fun x => f x * g x * w x) ν) :
    ∫ x, f x * g x * w x ∂ν ≤
      (∫ x, w x ∂ν)⁻¹ * (∫ x, f x * w x ∂ν) * (∫ x, g x * w x ∂ν) := by
  have hint_fn : ∀ x y, (f x - f y) * (g x - g y) * (w x * w y) ≤ 0 := by
    intro x y
    have h1 : (f x - f y) * (g x - g y) ≤ 0 := by
      rcases le_total x y with hxy | hyx
      · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hf_mono hxy))
          (sub_nonneg.mpr (hg_anti hxy))
      · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hf_mono hyx))
          (sub_nonpos.mpr (hg_anti hyx))
    exact mul_nonpos_of_nonpos_of_nonneg h1 (mul_nonneg (hw_nn x) (hw_nn y))
  have hi1 : Integrable (fun p : α × α => f p.1 * g p.1 * w p.1 * w p.2) (ν.prod ν) :=
    hfgw.mul_prod hw
  have hi2 : Integrable (fun p : α × α => f p.1 * w p.1 * (g p.2 * w p.2)) (ν.prod ν) :=
    hfw.mul_prod hgw
  have hi3 : Integrable (fun p : α × α => g p.1 * w p.1 * (f p.2 * w p.2)) (ν.prod ν) :=
    hgw.mul_prod hfw
  have hi4 : Integrable (fun p : α × α => w p.1 * (f p.2 * g p.2 * w p.2)) (ν.prod ν) :=
    hw.mul_prod hfgw
  have hnonpos :
      ∫ p : α × α, (f p.1 - f p.2) * (g p.1 - g p.2) * (w p.1 * w p.2) ∂(ν.prod ν) ≤ 0 :=
    integral_nonpos fun p => hint_fn p.1 p.2
  have hexpand :
      (fun p : α × α => (f p.1 - f p.2) * (g p.1 - g p.2) * (w p.1 * w p.2)) =
        fun p : α × α =>
          (f p.1 * g p.1 * w p.1 * w p.2 - f p.1 * w p.1 * (g p.2 * w p.2)) -
            (g p.1 * w p.1 * (f p.2 * w p.2) - w p.1 * (f p.2 * g p.2 * w p.2)) := by
    ext p; ring
  have hsub12 :
      ∫ p : α × α,
          (f p.1 * g p.1 * w p.1 * w p.2 - f p.1 * w p.1 * (g p.2 * w p.2)) -
            (g p.1 * w p.1 * (f p.2 * w p.2) - w p.1 * (f p.2 * g p.2 * w p.2)) ∂(ν.prod ν) =
        (∫ p : α × α, f p.1 * g p.1 * w p.1 * w p.2 - f p.1 * w p.1 * (g p.2 * w p.2)
            ∂(ν.prod ν)) -
          (∫ p : α × α, g p.1 * w p.1 * (f p.2 * w p.2) - w p.1 * (f p.2 * g p.2 * w p.2)
            ∂(ν.prod ν)) :=
    integral_sub (hi1.sub hi2) (hi3.sub hi4)
  have hsub1 :
      ∫ p : α × α, f p.1 * g p.1 * w p.1 * w p.2 - f p.1 * w p.1 * (g p.2 * w p.2)
          ∂(ν.prod ν) =
        (∫ p : α × α, f p.1 * g p.1 * w p.1 * w p.2 ∂(ν.prod ν)) -
          (∫ p : α × α, f p.1 * w p.1 * (g p.2 * w p.2) ∂(ν.prod ν)) :=
    integral_sub hi1 hi2
  have hsub2 :
      ∫ p : α × α, g p.1 * w p.1 * (f p.2 * w p.2) - w p.1 * (f p.2 * g p.2 * w p.2)
          ∂(ν.prod ν) =
        (∫ p : α × α, g p.1 * w p.1 * (f p.2 * w p.2) ∂(ν.prod ν)) -
          (∫ p : α × α, w p.1 * (f p.2 * g p.2 * w p.2) ∂(ν.prod ν)) :=
    integral_sub hi3 hi4
  rw [hexpand, hsub12, hsub1, hsub2] at hnonpos
  have h_1 : ∫ p : α × α, f p.1 * g p.1 * w p.1 * w p.2 ∂(ν.prod ν) =
      (∫ x, f x * g x * w x ∂ν) * (∫ y, w y ∂ν) := by
    rw [integral_prod _ hi1]
    simp [integral_const_mul, integral_mul_const]
  have h_2 : ∫ p : α × α, f p.1 * w p.1 * (g p.2 * w p.2) ∂(ν.prod ν) =
      (∫ x, f x * w x ∂ν) * (∫ y, g y * w y ∂ν) := by
    rw [integral_prod _ hi2]
    simp [integral_const_mul, integral_mul_const]
  have h_3 : ∫ p : α × α, g p.1 * w p.1 * (f p.2 * w p.2) ∂(ν.prod ν) =
      (∫ x, f x * w x ∂ν) * (∫ y, g y * w y ∂ν) := by
    rw [integral_prod _ hi3]
    simp [integral_mul_const, mul_comm]
  have h_4 : ∫ p : α × α, w p.1 * (f p.2 * g p.2 * w p.2) ∂(ν.prod ν) =
      (∫ x, f x * g x * w x ∂ν) * (∫ y, w y ∂ν) := by
    rw [integral_prod _ hi4]
    simp [integral_const_mul, integral_mul_const, mul_comm]
  rw [h_1, h_2, h_3, h_4] at hnonpos
  have hmul : (∫ x, f x * g x * w x ∂ν) * (∫ y, w y ∂ν) ≤
      (∫ x, f x * w x ∂ν) * (∫ y, g y * w y ∂ν) := by linarith
  have hle := (le_div_iff₀ hw_pos).mpr hmul
  linarith [show (∫ x, f x * w x ∂ν) * (∫ y, g y * w y ∂ν) / (∫ y, w y ∂ν) =
      (∫ x, w x ∂ν)⁻¹ * (∫ x, f x * w x ∂ν) * (∫ x, g x * w x ∂ν) by ring]

end Kimball

/-! ### Quantile crossing inequalities and pushforward identity -/

section QuantileCrossing

private lemma cdf_stieltjesFunction_eq (F : StieltjesFunction ℝ)
    (hF0 : Tendsto F atBot (𝓝 0)) (hF1 : Tendsto F atTop (𝓝 1)) :
    ProbabilityTheory.cdf F.measure = F := by
  have : IsProbabilityMeasure F.measure :=
    ⟨by simp [StieltjesFunction.measure_univ _ hF0 hF1]⟩
  ext x
  rw [ProbabilityTheory.cdf_eq_real, measureReal_def, F.measure_Iic hF0, sub_zero]
  have h0 : 0 ≤ F x := le_of_tendsto hF0 (eventually_atBot.mpr ⟨x, fun _ hy => F.mono hy⟩)
  simp [h0]

/-- Left quantile crossing (`main.tex:65`): under `ConditionCSharpFun F G 0` and `0 < G x` for
`x < 0` with `Tendsto F atBot (𝓝 0)`, `Tendsto F atTop (𝓝 1)`, and `Tendsto G atTop (𝓝 1)`,
we have `F⁻¹(G(x)) ≤ x` and `σ(x) = F⁻¹(G(x)) / x ≥ 1`. -/
lemma quantile_le_of_conditionCSharp_neg (F G : StieltjesFunction ℝ)
    (hF0 : Tendsto F atBot (𝓝 0)) (hF1 : Tendsto F atTop (𝓝 1))
    (hG1 : Tendsto G atTop (𝓝 1))
    (hC : ConditionCSharpFun F G 0) {x : ℝ} (hx : x < 0) (hGx_pos : 0 < G x) :
    F.measure.quantile (G x) ≤ x ∧ 1 ≤ F.measure.quantile (G x) / x := by
  have : IsProbabilityMeasure F.measure :=
    ⟨by simp [StieltjesFunction.measure_univ _ hF0 hF1]⟩
  have hcdfF := cdf_stieltjesFunction_eq F hF0 hF1
  have hGx_le : G x ≤ 1 :=
    ge_of_tendsto hG1 (eventually_atTop.mpr ⟨x, fun _ hy => G.mono hy⟩)
  have hle : F.measure.quantile (G x) ≤ x := by
    rcases eq_or_lt_of_le hGx_le with hGx1 | hGx_lt
    · rw [Measure.quantile_def]
      refine csInf_le (Measure.bddBelow_setOf_le_cdf F.measure (by rw [hGx1]; norm_num)) ?_
      rw [mem_ofPred_eq, hcdfF]
      exact hC.1 x hx
    · exact (Measure.quantile_le_iff F.measure hGx_pos hGx_lt).mpr (by rw [hcdfF]; exact hC.1 x hx)
  refine ⟨hle, ?_⟩
  have hx_neg : 0 < -x := neg_pos.mpr hx
  have h1 : 1 ≤ (-F.measure.quantile (G x)) / (-x) := (le_div_iff₀ hx_neg).mpr (by linarith)
  simpa [div_neg, neg_div] using h1

/-- Right quantile crossing (`main.tex:66`): under `ConditionCSharpFun F G 0`, `0 < x`,
`G x < 1`, and strict increase of `F` below `x` (`∀ y < x, F y < F x`), we have
`x ≤ F⁻¹(G(x))` and `σ(x) = F⁻¹(G(x)) / x ≥ 1`. -/
lemma le_quantile_of_conditionCSharp_pos (F : StieltjesFunction ℝ)
    (hF0 : Tendsto F atBot (𝓝 0)) (hF1 : Tendsto F atTop (𝓝 1)) {G : ℝ → ℝ}
    (hC : ConditionCSharpFun F G 0) {x : ℝ} (hx : 0 < x)
    (hGx_lt : G x < 1) (hF_strict : ∀ y < x, F y < F x) :
    x ≤ F.measure.quantile (G x) ∧ 1 ≤ F.measure.quantile (G x) / x := by
  have : IsProbabilityMeasure F.measure :=
    ⟨by simp [StieltjesFunction.measure_univ _ hF0 hF1]⟩
  have hcdfF := cdf_stieltjesFunction_eq F hF0 hF1
  have hne : ({y : ℝ | G x ≤ ProbabilityTheory.cdf F.measure y}).Nonempty :=
    Measure.nonempty_setOf_le_cdf F.measure hGx_lt
  have hle : x ≤ F.measure.quantile (G x) := by
    rw [Measure.quantile_def]
    refine le_csInf hne fun y hy => ?_
    by_contra hyx
    push Not at hyx
    have hFy_lt : F y < F x := hF_strict y hyx
    have hFx_le : F x ≤ G x := hC.2 x hx.le
    rw [mem_ofPred_eq, hcdfF] at hy
    exact not_le_of_gt (hFy_lt.trans_le hFx_le) hy
  exact ⟨hle, (one_le_div hx).mpr hle⟩

/-- Flatness counterexample for the right quantile crossing (`main.tex:66`): when `F = G` is the
CDF of `(1/2) δ_0 + (1/2) δ_1`, `ConditionCFun F G 0` holds trivially, yet at `x = 1/2 > 0`,
`F⁻¹(G(1/2)) = 0 < 1/2`. -/
theorem quantile_flat_counterexample :
    ∃ (F G : StieltjesFunction ℝ),
      Tendsto F atBot (𝓝 0) ∧ Tendsto F atTop (𝓝 1) ∧
      Tendsto G atBot (𝓝 0) ∧ Tendsto G atTop (𝓝 1) ∧
      ConditionCFun F G 0 ∧
      F.measure.quantile (G (1 / 2)) < 1 / 2 := by
  let μ : Measure ℝ := (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1
  have hP : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one, one_div]
    exact ENNReal.inv_two_add_inv_two
  let F := ProbabilityTheory.cdf μ
  refine ⟨F, F, ProbabilityTheory.tendsto_cdf_atBot μ, ProbabilityTheory.tendsto_cdf_atTop μ,
    ProbabilityTheory.tendsto_cdf_atBot μ, ProbabilityTheory.tendsto_cdf_atTop μ,
    ⟨fun _ _ => le_rfl, fun _ _ => le_rfl⟩, ?_⟩
  have hF0 : F 0 = 1 / 2 := by
    have hm : μ (Iic 0) = 1 / 2 := by
      simp only [μ, add_apply, smul_apply, smul_eq_mul]
      have h1 : Measure.dirac (0 : ℝ) (Iic 0) = 1 := by
        rw [Measure.dirac_apply' _ measurableSet_Iic, indicator_of_mem (le_refl 0)]
        rfl
      have h2 : Measure.dirac (1 : ℝ) (Iic 0) = 0 := by
        rw [Measure.dirac_apply' _ measurableSet_Iic, indicator_of_notMem (by norm_num)]
      rw [h1, h2, mul_one, mul_zero, add_zero]
    rw [show F 0 = μ.real (Iic 0) from ProbabilityTheory.cdf_eq_real μ 0, measureReal_def, hm,
      ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
  have hF_half : F (1 / 2) = 1 / 2 := by
    have hm : μ (Iic (1 / 2)) = 1 / 2 := by
      simp only [μ, add_apply, smul_apply, smul_eq_mul]
      have h1 : Measure.dirac (0 : ℝ) (Iic (1 / 2)) = 1 := by
        rw [Measure.dirac_apply' _ measurableSet_Iic, indicator_of_mem (by norm_num)]
        rfl
      have h2 : Measure.dirac (1 : ℝ) (Iic (1 / 2)) = 0 := by
        rw [Measure.dirac_apply' _ measurableSet_Iic, indicator_of_notMem (by norm_num)]
      rw [h1, h2, mul_one, mul_zero, add_zero]
    rw [show F (1 / 2) = μ.real (Iic (1 / 2)) from ProbabilityTheory.cdf_eq_real μ (1 / 2),
      measureReal_def, hm, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
  have hq : F.measure.quantile (F (1 / 2)) ≤ 0 := by
    have hFm : F.measure = μ := ProbabilityTheory.measure_cdf μ
    rw [hFm]
    exact (Measure.quantile_le_iff μ (by rw [hF_half]; norm_num)
      (by rw [hF_half]; norm_num)).mpr (by change F (1 / 2) ≤ F 0; rw [hF0, hF_half])
  linarith

/-- **Equation (1) quantile change-of-variables identity** (`main.tex:72`): for continuous
`G : StieltjesFunction ℝ` and any `F : StieltjesFunction ℝ` with limits `0` at `-∞` and `1` at `+∞`,
`(G.measure).map (fun x => F.measure.quantile (G x)) = F.measure` and hence
`∫ x, L (F.measure.quantile (G x)) ∂G.measure = ∫ x, L x ∂F.measure`. -/
theorem integral_quantile_comp_cdf_eq (F G : StieltjesFunction ℝ)
    (hF0 : Tendsto F atBot (𝓝 0)) (hF1 : Tendsto F atTop (𝓝 1))
    (hG0 : Tendsto G atBot (𝓝 0)) (hG1 : Tendsto G atTop (𝓝 1))
    (hG_cont : Continuous G) {L : ℝ → ℝ}
    (hL_meas : AEStronglyMeasurable L F.measure) :
    ∫ x, L (F.measure.quantile (G x)) ∂G.measure = ∫ x, L x ∂F.measure := by
  have : IsProbabilityMeasure F.measure :=
    ⟨by simp [StieltjesFunction.measure_univ _ hF0 hF1]⟩
  have : IsProbabilityMeasure G.measure :=
    ⟨by simp [StieltjesFunction.measure_univ _ hG0 hG1]⟩
  have hcdfG := cdf_stieltjesFunction_eq G hG0 hG1
  have hG_cont' : Continuous (ProbabilityTheory.cdf G.measure) := by
    simpa [hcdfG] using hG_cont
  have : NullSingletonClass G.measure :=
    (Measure.continuous_cdf_iff G.measure).mp hG_cont'
  have hG_map : G.measure.map G = volume.restrict (Ioo (0 : ℝ) 1) := by
    have h1 := Measure.cdf_map_eq_volume_restrict G.measure
    rw [← MeasureTheory.restrict_Ioo_eq_restrict_Icc] at h1
    simpa [hcdfG] using h1
  have hq_meas : Measurable F.measure.quantile := Measure.measurable_quantile F.measure
  have hmap : G.measure.map (fun x => F.measure.quantile (G x)) = F.measure := by
    rw [show (fun x => F.measure.quantile (G x)) = F.measure.quantile ∘ G from rfl,
      ← Measure.map_map hq_meas hG_cont.measurable, hG_map,
      Measure.map_quantile_volume_Ioo F.measure]
  have hcomp_meas : AEMeasurable (fun x => F.measure.quantile (G x)) G.measure :=
    (hq_meas.comp hG_cont.measurable).aemeasurable
  have hL_meas' : AEStronglyMeasurable L (G.measure.map (fun x => F.measure.quantile (G x))) := by
    rw [hmap]
    exact hL_meas
  conv_rhs => rw [← hmap]
  rw [integral_map hcomp_meas hL_meas']

end QuantileCrossing

end Papers.spiegelman_univariate_extension_jensens_inequality_1980

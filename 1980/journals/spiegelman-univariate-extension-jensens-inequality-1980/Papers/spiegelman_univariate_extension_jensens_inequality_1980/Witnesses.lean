module

public import Papers.spiegelman_univariate_extension_jensens_inequality_1980.Application

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

/-!
# Non-Vacuity and Strict-Inequality Witnesses for Spiegelman (1980)

Provides unconditional non-vacuity and strict-gap witnesses for the headline theorems:

* `spiegelman_theorem_witness`: explicit two-point distributions `μF = (1/2)(δ_{-2} + δ_2)` and
  `μG = (1/2)(δ_{-1} + δ_1)` with `L(x) = -x²` on `(-3, 3)`, satisfying every hypothesis of
  `spiegelman_theorem` with strict inequality `-4 < -1`.
* `spiegelman_theorem_ereal_case1_witness`: heavy-tailed discrete distributions `μG` (mass
  `1 / 3^(n + 1)` at `± 2^n`) and `μF = μG.map (2 * ·)` with finite first moment `0`,
  satisfying `ConditionC μF μG 0` and `spiegelman_theorem_ereal`, where both sides equal `⊥`
  (`Case 1: ∫ |L| dG = ∞`, `main.tex:122-129`).
* `spiegelman_application_and_blood_lead_witness`: explicit product-space witness for
  `spiegelman_application` and `spiegelman_blood_lead_geometric_mean` (`n = 2`), showing strict
  decrease `E[Y₂ ^ (1/2)] < E[Y₁ ^ (1/2)]` and `(E[Y₂ ^ (1/2)])² < (E[Y₁ ^ (1/2)])²`.
-/

public section

open MeasureTheory Set Filter Function
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace Papers.spiegelman_univariate_extension_jensens_inequality_1980

/-! ### Helpers for discrete witness evaluations -/

section Helpers

private lemma two_dirac_int_eval (a b : ℝ) {p q : ℝ≥0∞} (hp : p ≠ ∞) (hq : q ≠ ∞)
    (f : ℝ → ℝ) :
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

private lemma two_dirac_cdf_eval (a b : ℝ) {p q : ℝ≥0∞} (hp : p ≠ ∞) (hq : q ≠ ∞)
    [IsProbabilityMeasure (p • Measure.dirac a + q • Measure.dirac b)] (t : ℝ) :
    ProbabilityTheory.cdf (p • Measure.dirac a + q • Measure.dirac b) t =
      (if a ≤ t then p.toReal else 0) + (if b ≤ t then q.toReal else 0) := by
  rw [ProbabilityTheory.cdf_eq_real, measureReal_def, add_apply, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul, Measure.dirac_apply' _ measurableSet_Iic,
    Measure.dirac_apply' _ measurableSet_Iic]
  have h1 : p * (Iic t).indicator 1 a ≠ ∞ := by
    by_cases ha : a ≤ t <;> simp [ha, hp]
  have h2 : q * (Iic t).indicator 1 b ≠ ∞ := by
    by_cases hb : b ≤ t <;> simp [hb, hq]
  rw [ENNReal.toReal_add h1 h2, ENNReal.toReal_mul, ENNReal.toReal_mul]
  by_cases ha : a ≤ t <;> by_cases hb : b ≤ t <;> simp [ha, hb]

private lemma two_dirac_support_subset {a b : ℝ} {p q : ℝ≥0∞} {I : Set ℝ}
    (ha : a ∈ I) (hb : b ∈ I) :
    (p • Measure.dirac a + q • Measure.dirac b).support ⊆ I := by
  intro x hx
  by_contra hxI
  have ha_ne : a ≠ x := fun h => hxI (h ▸ ha)
  have hb_ne : b ≠ x := fun h => hxI (h ▸ hb)
  let U : Set ℝ := ({a, b} : Set ℝ)ᶜ
  have hU_open : IsOpen U := (isClosed_singleton.union isClosed_singleton).isOpen_compl
  have hxU : x ∈ U := by
    simp [U, ha_ne.symm, hb_ne.symm]
  have hnull : (p • Measure.dirac a + q • Measure.dirac b) U = 0 := by
    simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hU_open.measurableSet, U]
    rw [indicator_of_notMem (by simp), indicator_of_notMem (by simp)]
    simp
  exact absurd (Measure.notMem_support_iff_exists.mpr ⟨U, hU_open.mem_nhds hxU, hnull⟩)
    (not_not_intro hx)

private lemma two_dirac_prod_int_eval (a₁ b₁ a₂ b₂ : ℝ)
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
    fun x => (two_dirac_int_eval a₂ b₂ hp₂ hq₂ (fun y => F (x, y))).1
  have hnorm_int : Integrable (fun x => ∫ y, ‖F (x, y)‖ ∂μ₂) μ₁ :=
    (two_dirac_int_eval a₁ b₁ hp₁ hq₁ _).1
  have hint : Integrable F (μ₁.prod μ₂) :=
    (integrable_prod_iff hF.aestronglyMeasurable).mpr ⟨ae_of_all _ hright, hnorm_int⟩
  refine ⟨hint, ?_⟩
  rw [integral_prod _ hint]
  have hinner : (fun x => ∫ y, F (x, y) ∂μ₂) =
      fun x => p₂.toReal * F (x, a₂) + q₂.toReal * F (x, b₂) := by
    ext x
    exact (two_dirac_int_eval a₂ b₂ hp₂ hq₂ (fun y => F (x, y))).2
  rw [hinner]
  exact (two_dirac_int_eval a₁ b₁ hp₁ hq₁ _).2

private lemma two_dirac_ae_eval {a b : ℝ} {p q : ℝ≥0∞} {Q : ℝ → Prop}
    (ha : Q a) (hb : Q b) :
    ∀ᵐ x ∂(p • Measure.dirac a + q • Measure.dirac b), Q x := by
  rw [ae_iff, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.dirac_apply, Measure.dirac_apply,
    indicator_of_notMem (by simp [ha]), indicator_of_notMem (by simp [hb])]
  simp

private lemma two_dirac_prod_ae_eval {a₁ b₁ a₂ b₂ : ℝ} {p₁ q₁ p₂ q₂ : ℝ≥0∞}
    {Q : ℝ × ℝ → Prop} (hQ : MeasurableSet {z | Q z})
    (h11 : Q (a₁, a₂)) (h12 : Q (a₁, b₂)) (h21 : Q (b₁, a₂)) (h22 : Q (b₁, b₂)) :
    ∀ᵐ z ∂((p₁ • Measure.dirac a₁ + q₁ • Measure.dirac b₁).prod
        (p₂ • Measure.dirac a₂ + q₂ • Measure.dirac b₂)), Q z := by
  rw [Measure.ae_prod_iff_ae_ae hQ]
  exact two_dirac_ae_eval (two_dirac_ae_eval h11 h12) (two_dirac_ae_eval h21 h22)

end Helpers

/-! ### Witness for `spiegelman_theorem` with strict inequality -/

section MainTheoremWitness

/-- Unconditional non-vacuity and strict-gap witness for `spiegelman_theorem`:
`μF = (1/2)(δ_{-2} + δ_2)`, `μG = (1/2)(δ_{-1} + δ_1)`, `I = (-3, 3)`, `L(x) = -x²`, yielding
`∫ L dμF = -4 < -1 = ∫ L dμG`. -/
theorem spiegelman_theorem_witness :
    ∃ (μF μG : Measure ℝ) (_ : IsProbabilityMeasure μF) (_ : IsProbabilityMeasure μG)
      (I : Set ℝ) (L : ℝ → ℝ),
      Integrable id μF ∧ Integrable id μG ∧ (∫ x, x ∂μF = 0) ∧ (∫ x, x ∂μG = 0) ∧
      ConditionC μF μG 0 ∧ IsOpen I ∧ ConcaveOn ℝ I L ∧
      μF.support ⊆ I ∧ μG.support ⊆ I ∧
      Integrable L μF ∧ Integrable L μG ∧
      ∫ x, L x ∂μF < ∫ x, L x ∂μG := by
  let μF : Measure ℝ :=
    ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (-2) + ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac 2
  let μG : Measure ℝ :=
    ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (-1) + ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac 1
  have hPF : IsProbabilityMeasure μF := by
    refine ⟨?_⟩
    simp only [μF, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact_mod_cast (by norm_num : (1 / 2 : ℝ≥0) + 1 / 2 = 1)
  have hPG : IsProbabilityMeasure μG := by
    refine ⟨?_⟩
    simp only [μG, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact_mod_cast (by norm_num : (1 / 2 : ℝ≥0) + 1 / 2 = 1)
  let I : Set ℝ := Ioo (-3) 3
  let L : ℝ → ℝ := fun x => -x ^ 2
  refine ⟨μF, μG, hPF, hPG, I, L, ?_⟩
  have hp : ((1 / 2 : ℝ≥0) : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
  have hidF := two_dirac_int_eval (-2) 2 hp hp id
  have hidG := two_dirac_int_eval (-1) 1 hp hp id
  have hLF := two_dirac_int_eval (-2) 2 hp hp L
  have hLG := two_dirac_int_eval (-1) 1 hp hp L
  have hC : ConditionC μF μG 0 := by
    rw [conditionC_iff]
    constructor
    · intro x hx
      rw [two_dirac_cdf_eval (-2) 2 hp hp x, two_dirac_cdf_eval (-1) 1 hp hp x]
      split_ifs <;> norm_num at * <;> linarith
    · intro x hx
      rw [two_dirac_cdf_eval (-2) 2 hp hp x, two_dirac_cdf_eval (-1) 1 hp hp x]
      split_ifs <;> norm_num at * <;> linarith
  have hL_conc : ConcaveOn ℝ I L := by
    refine ⟨convex_Ioo (-3) 3, fun x _ y _ a b ha hb hab => ?_⟩
    simp only [L, smul_eq_mul]
    nlinarith [sq_nonneg (x - y), mul_nonneg ha hb]
  have hsuppF : μF.support ⊆ I :=
    two_dirac_support_subset (by norm_num [I]) (by norm_num [I])
  have hsuppG : μG.support ⊆ I :=
    two_dirac_support_subset (by norm_num [I]) (by norm_num [I])
  have hmeanF : ∫ x, x ∂μF = 0 := by
    change ∫ x, id x ∂μF = 0
    rw [hidF.2]; norm_num
  have hmeanG : ∫ x, x ∂μG = 0 := by
    change ∫ x, id x ∂μG = 0
    rw [hidG.2]; norm_num
  refine ⟨hidF.1, hidG.1, hmeanF, hmeanG, hC, isOpen_Ioo, hL_conc, hsuppF, hsuppG,
    hLF.1, hLG.1, ?_⟩
  rw [hLF.2, hLG.2]
  norm_num [L]

end MainTheoremWitness

/-! ### Witness for `spiegelman_theorem_ereal` Case 1 (`-∞`) -/

section Case1Witness

/-- Unconditional witness for Case 1 (`∫ |L| dG = ∞`, `main.tex:122-129`) of
`spiegelman_theorem_ereal`: a heavy-tailed symmetric probability measure `μG` with mass
`1 / 3 ^ (n + 1)` at `± 2 ^ n` and `μF = μG.map (2 * ·)`, both with finite mean `0`,
satisfying `ConditionC μF μG 0` and
`MeasureTheory.erealIntegral μF (fun x => (-x ^ 2 : EReal)) = ⊥ ≤ ⊥ =`
`MeasureTheory.erealIntegral μG (fun x => (-x ^ 2 : EReal))`. -/
theorem spiegelman_theorem_ereal_case1_witness :
    ∃ (μF μG : Measure ℝ) (_ : IsProbabilityMeasure μF) (_ : IsProbabilityMeasure μG)
      (L : ℝ → ℝ),
      Integrable id μF ∧ Integrable id μG ∧ (∫ x, x ∂μF = 0) ∧ (∫ x, x ∂μG = 0) ∧
      ConditionC μF μG 0 ∧ ConcaveOn ℝ univ L ∧
      MeasureTheory.erealIntegral μF (fun x => (L x : EReal)) = ⊥ ∧
        MeasureTheory.erealIntegral μG (fun x => (L x : EReal)) = ⊥ := by
  let a : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal ((1 / 3 : ℝ) ^ (n + 1))
  let m : ℕ → Measure ℝ :=
    fun n => a n • Measure.dirac (-(2 : ℝ) ^ n) + a n • Measure.dirac ((2 : ℝ) ^ n)
  let μG : Measure ℝ := Measure.sum m
  let μF : Measure ℝ := μG.map (fun x : ℝ => 2 * x)
  have ha_sum : ∑' n : ℕ, (1 / 3 : ℝ) ^ (n + 1) = 1 / 2 := by
    have hshift : (fun n : ℕ => (1 / 3 : ℝ) ^ (n + 1)) =
        fun n => (1 / 3 : ℝ) * (1 / 3 : ℝ) ^ n := by
      ext n; ring
    rw [hshift, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have ha_summable : Summable (fun n : ℕ => (1 / 3 : ℝ) ^ (n + 1)) := by
    have hshift : (fun n : ℕ => (1 / 3 : ℝ) ^ (n + 1)) =
        fun n => (1 / 3 : ℝ) * (1 / 3 : ℝ) ^ n := by
      ext n; ring
    rw [hshift]
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hPG : IsProbabilityMeasure μG := by
    refine ⟨?_⟩
    rw [Measure.sum_apply _ MeasurableSet.univ]
    have hterm : (fun n : ℕ => m n univ) = fun n => ENNReal.ofReal (2 * (1 / 3 : ℝ) ^ (n + 1)) := by
      ext n
      simp only [m, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one, a, ← two_mul]
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    rw [hterm, ← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (ha_summable.mul_left 2)]
    rw [tsum_mul_left, ha_sum]
    norm_num
  have hPF : IsProbabilityMeasure μF := inferInstance
  have hlin_G : ∫⁻ x, ‖x‖ₑ ∂μG < ∞ := by
    rw [lintegral_sum_measure]
    have hterm : (fun n : ℕ => ∫⁻ x, ‖x‖ₑ ∂(m n)) =
        fun n : ℕ => ENNReal.ofReal ((2 / 3 : ℝ) * (2 / 3 : ℝ) ^ n) := by
      ext n
      simp only [m, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
      rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, abs_neg,
        abs_of_nonneg (by positivity)]
      simp only [a, ← two_mul,
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ (1 / 3 : ℝ) ^ (n + 1))]
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      rw [show (2 / 3 : ℝ) ^ n = (1 / 3 : ℝ) ^ n * (2 : ℝ) ^ n by rw [← mul_pow]; norm_num]
      ring
    have hsum : Summable (fun n : ℕ => (2 / 3 : ℝ) * (2 / 3 : ℝ) ^ n) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    rw [hterm, ← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsum]
    exact ENNReal.ofReal_lt_top
  have hidG : Integrable id μG :=
    ⟨aestronglyMeasurable_id, hlin_G⟩
  have hidF : Integrable id μF := by
    rw [integrable_map_measure aestronglyMeasurable_id (measurable_const_mul 2).aemeasurable]
    exact hidG.const_mul 2
  have hsym : μG.map Neg.neg = μG := by
    ext s hs
    rw [Measure.map_apply measurable_neg hs, Measure.sum_apply _ (measurable_neg hs),
      Measure.sum_apply _ hs]
    congr 1
    ext n
    simp only [m, add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurable_neg hs),
      Measure.dirac_apply' _ hs]
    by_cases h1 : (2 : ℝ) ^ n ∈ s <;> by_cases h2 : (-(2 : ℝ) ^ n) ∈ s <;>
      simp [h1, h2, add_comm]
  have hmeanG : ∫ x, x ∂μG = 0 := by
    have hneg : ∫ x, (-x) ∂μG = ∫ x, x ∂(μG.map Neg.neg) := by
      change ∫ x, id (-x) ∂μG = ∫ x, id x ∂(μG.map Neg.neg)
      rw [integral_map measurable_neg.aemeasurable aestronglyMeasurable_id]
    rw [hsym, integral_neg] at hneg
    linarith
  have hmeanF : ∫ x, x ∂μF = 0 := by
    change ∫ x, id x ∂(μG.map (fun x => 2 * x)) = 0
    rw [integral_map (measurable_const_mul 2).aemeasurable aestronglyMeasurable_id]
    change ∫ x, 2 * x ∂μG = 0
    rw [integral_const_mul, hmeanG, mul_zero]
  have hC : ConditionC μF μG 0 := by
    rw [conditionC_iff]
    have hcdfF : ∀ x : ℝ, ProbabilityTheory.cdf μF x = ProbabilityTheory.cdf μG (x / 2) := by
      intro x
      rw [ProbabilityTheory.cdf_eq_real, ProbabilityTheory.cdf_eq_real,
        map_measureReal_apply (measurable_const_mul 2) measurableSet_Iic]
      congr 1
      ext y
      simp only [mem_preimage, mem_Iic]
      exact ⟨fun hy => le_div_iff₀' (by norm_num : (0 : ℝ) < 2) |>.mpr hy,
        fun hy => le_div_iff₀' (by norm_num : (0 : ℝ) < 2) |>.mp hy⟩
    constructor
    · intro x hx
      rw [hcdfF x]
      exact (ProbabilityTheory.cdf μG).mono (by linarith)
    · intro x hx
      rw [hcdfF x]
      exact (ProbabilityTheory.cdf μG).mono (by linarith)
  let L : ℝ → ℝ := fun x => -x ^ 2
  have hL_conc : ConcaveOn ℝ univ L := by
    refine ⟨convex_univ, fun x _ y _ p q hp hq _ => ?_⟩
    simp only [L, smul_eq_mul]
    nlinarith [sq_nonneg (x - y), mul_nonneg hp hq]
  have hG_lint : ∫⁻ x, ENNReal.ofReal (-L x) ∂μG = ∞ := by
    rw [lintegral_sum_measure]
    have hge : ∀ n : ℕ, (1 / 3 : ℝ≥0∞) ≤ ∫⁻ x, ENNReal.ofReal (-L x) ∂(m n) := by
      intro n
      simp only [m, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac, smul_eq_mul,
        L, neg_neg]
      have hterm : ENNReal.ofReal ((2 / 3 : ℝ) * (4 / 3 : ℝ) ^ n) ≤
          a n * ENNReal.ofReal ((-(2 : ℝ) ^ n) ^ 2) +
            a n * ENNReal.ofReal (((2 : ℝ) ^ n) ^ 2) := by
        simp only [a, neg_sq, ← two_mul,
          ← ENNReal.ofReal_mul (by positivity : 0 ≤ (1 / 3 : ℝ) ^ (n + 1))]
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
        refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
        rw [show ((2 : ℝ) ^ n) ^ 2 = (4 : ℝ) ^ n by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
        rw [show (4 / 3 : ℝ) ^ n = (1 / 3 : ℝ) ^ n * (4 : ℝ) ^ n by rw [← mul_pow]; norm_num]
        ring
      have h13 : (1 / 3 : ℝ≥0∞) ≤ ENNReal.ofReal ((2 / 3 : ℝ) * (4 / 3 : ℝ) ^ n) := by
        rw [show (1 / 3 : ℝ≥0∞) = ENNReal.ofReal (1 / 3) by
          rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]]
        refine ENNReal.ofReal_le_ofReal ?_
        have hpow : (1 : ℝ) ≤ (4 / 3 : ℝ) ^ n := one_le_pow₀ (by norm_num)
        nlinarith
      exact h13.trans hterm
    refine eq_top_iff.mpr (le_of_forall_lt fun r hr => ?_)
    obtain ⟨N, hN⟩ := exists_nat_gt (r.toReal * 3)
    have hlt_N : r < (N : ℝ≥0∞) * (1 / 3 : ℝ≥0∞) := by
      have hr0 : 0 ≤ r.toReal := ENNReal.toReal_nonneg
      have hdiv : ENNReal.ofReal ((N : ℝ) / 3) = (N : ℝ≥0∞) * (1 / 3 : ℝ≥0∞) := by
        rw [div_eq_mul_inv, ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast,
          ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat, one_div]
      rw [← ENNReal.ofReal_toReal hr.ne, ← hdiv]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
    refine hlt_N.trans_le ?_
    calc
      (N : ℝ≥0∞) * (1 / 3 : ℝ≥0∞) = ∑ _i ∈ Finset.range N, (1 / 3 : ℝ≥0∞) := by
        simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ n ∈ Finset.range N, ∫⁻ x, ENNReal.ofReal (-L x) ∂(m n) :=
        Finset.sum_le_sum fun n _ => hge n
      _ ≤ ∑' n, ∫⁻ x, ENNReal.ofReal (-L x) ∂(m n) := sum_le_tsum _
  have hG_bot : MeasureTheory.erealIntegral μG (fun x => (L x : EReal)) = ⊥ := by
    have hpos : ∫⁻ x, ((L x : EReal)).toENNReal ∂μG = 0 := by
      have hzero : (fun x => ((L x : EReal)).toENNReal) = fun _ => 0 := by
        ext x
        exact EReal.toENNReal_eq_zero_iff.mpr
          (EReal.coe_nonpos.mpr (by dsimp [L]; linarith [sq_nonneg x]))
      rw [hzero, lintegral_zero]
    have hn : ∫⁻ x, (-(L x : EReal)).toENNReal ∂μG = ∞ := by
      have hcongr : (fun x => (-(L x : EReal)).toENNReal) = fun x => ENNReal.ofReal (-L x) := by
        ext x; rw [← EReal.coe_neg]; simp
      rw [hcongr]
      exact hG_lint
    rw [MeasureTheory.erealIntegral_def, hpos, hn]
    rfl
  have hF_bot : MeasureTheory.erealIntegral μF (fun x => (L x : EReal)) = ⊥ :=
    le_antisymm ((spiegelman_theorem_ereal hL_conc (ae_of_all _ fun _ => trivial)
      (ae_of_all _ fun _ => trivial) hidF hidG hmeanF hmeanG hC.to_sharp).trans_eq hG_bot) bot_le
  exact ⟨μF, μG, hPF, hPG, L, hidF, hidG, hmeanF, hmeanG, hC, hL_conc, hF_bot, hG_bot⟩

end Case1Witness

/-! ### Witness for `spiegelman_application` and `spiegelman_blood_lead_geometric_mean` -/

section ApplicationWitness

/-- Unconditional non-vacuity and strict-gap witness for `spiegelman_application` and
`spiegelman_blood_lead_geometric_mean` (`n = 2`): with `X ∈ {13, 28}` and `W ∈ {-1, 1}`
independent fair coins, `V₁ = 3 < 12 = V₂`, `Y₁ ∈ {10, 16, 25, 31}` and `Y₂ ∈ {1, 25, 16, 40}`
are positive, and `E[Y₂ ^ (1/2)] < E[Y₁ ^ (1/2)]` (hence
`(E[Y₂ ^ (1/2)])² < (E[Y₁ ^ (1/2)])²`). -/
theorem spiegelman_application_and_blood_lead_witness :
    ∃ (μX μW : Measure ℝ) (_ : IsProbabilityMeasure μX) (_ : IsProbabilityMeasure μW)
      (V₁ V₂ : ℝ → ℝ),
      let P : Measure (ℝ × ℝ) := μX.prod μW
      let X : ℝ × ℝ → ℝ := Prod.fst
      let W : ℝ × ℝ → ℝ := Prod.snd
      X ⟂ᵢ[P] W ∧ (∫ p, W p ∂P = 0) ∧ Integrable (fun p => W p ^ 2) P ∧
      (∫ p, W p ^ 2 ∂P = 1) ∧
      (∀ p, 0 ≤ V₁ (X p)) ∧ (∀ p, V₁ (X p) ≤ V₂ (X p)) ∧
      (∀ᵐ p ∂P, 0 < X p + V₁ (X p) * W p) ∧ (∀ᵐ p ∂P, 0 < X p + V₂ (X p) * W p) ∧
      ∫ p, (X p + V₂ (X p) * W p) ^ (1 / (2 : ℝ)) ∂P <
        ∫ p, (X p + V₁ (X p) * W p) ^ (1 / (2 : ℝ)) ∂P ∧
      (∫ p, (X p + V₂ (X p) * W p) ^ (1 / (2 : ℝ)) ∂P) ^ 2 <
        (∫ p, (X p + V₁ (X p) * W p) ^ (1 / (2 : ℝ)) ∂P) ^ 2 := by
  let μX : Measure ℝ :=
    ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac 13 + ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac 28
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
  let V₁ : ℝ → ℝ := fun _ => 3
  let V₂ : ℝ → ℝ := fun _ => 12
  refine ⟨μX, μW, hPX, hPW, V₁, V₂, ?_⟩
  dsimp only
  let P : Measure (ℝ × ℝ) := μX.prod μW
  have hp1 : ((1 / 2 : ℝ≥0) : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
  have hind : (Prod.fst : ℝ × ℝ → ℝ) ⟂ᵢ[P] (Prod.snd : ℝ × ℝ → ℝ) :=
    ProbabilityTheory.indepFun_prod measurable_id measurable_id
  have hW_eval := two_dirac_prod_int_eval 13 28 (-1) 1 hp1 hp1 hp1 hp1
    (fun p => p.2) measurable_snd
  have hW2_eval := two_dirac_prod_int_eval 13 28 (-1) 1 hp1 hp1 hp1 hp1
    (fun p => p.2 ^ 2) (measurable_snd.pow_const 2)
  have hmY₁ : Measurable (fun p : ℝ × ℝ => p.1 + V₁ p.1 * p.2) := by fun_prop
  have hmY₂ : Measurable (fun p : ℝ × ℝ => p.1 + V₂ p.1 * p.2) := by fun_prop
  have hmL₁ : Measurable (fun p : ℝ × ℝ => (p.1 + V₁ p.1 * p.2) ^ (1 / (2 : ℝ))) :=
    hmY₁.pow_const _
  have hmL₂ : Measurable (fun p : ℝ × ℝ => (p.1 + V₂ p.1 * p.2) ^ (1 / (2 : ℝ))) :=
    hmY₂.pow_const _
  have hL₁_eval := two_dirac_prod_int_eval 13 28 (-1) 1 hp1 hp1 hp1 hp1 _ hmL₁
  have hL₂_eval := two_dirac_prod_int_eval 13 28 (-1) 1 hp1 hp1 hp1 hp1 _ hmL₂
  have hlt : ∫ p, (p.1 + V₂ p.1 * p.2) ^ (1 / (2 : ℝ)) ∂P <
      ∫ p, (p.1 + V₁ p.1 * p.2) ^ (1 / (2 : ℝ)) ∂P := by
    rw [hL₁_eval.2, hL₂_eval.2]
    simp only [V₁, V₂]
    have h10_gt : (2 : ℝ) < (10 : ℝ) ^ (1 / (2 : ℝ)) := by
      rw [← Real.sqrt_eq_rpow]
      exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    have h31_gt : (4 : ℝ) < (31 : ℝ) ^ (1 / (2 : ℝ)) := by
      rw [← Real.sqrt_eq_rpow]
      exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    have h40_lt : (40 : ℝ) ^ (1 / (2 : ℝ)) < 1 + (31 : ℝ) ^ (1 / (2 : ℝ)) := by
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
      refine (Real.sqrt_lt' (by positivity)).mpr ?_
      have hsq : (Real.sqrt 31) ^ 2 = 31 := Real.sq_sqrt (by norm_num)
      rw [← Real.sqrt_eq_rpow] at h31_gt
      nlinarith
    have h16_eq : (16 : ℝ) ^ (1 / (2 : ℝ)) = 4 := by
      rw [← Real.sqrt_eq_rpow, show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h25_eq : (25 : ℝ) ^ (1 / (2 : ℝ)) = 5 := by
      rw [← Real.sqrt_eq_rpow, show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h1_eq : (1 : ℝ) ^ (1 / (2 : ℝ)) = 1 := Real.one_rpow _
    norm_num at h16_eq h25_eq h1_eq ⊢
    linarith
  have hY₁_pos : ∀ᵐ p ∂P, 0 < p.1 + V₁ p.1 * p.2 :=
    two_dirac_prod_ae_eval (hmY₁ measurableSet_Ioi)
      (by dsimp only [V₁]; norm_num) (by dsimp only [V₁]; norm_num)
      (by dsimp only [V₁]; norm_num) (by dsimp only [V₁]; norm_num)
  have hY₂_pos : ∀ᵐ p ∂P, 0 < p.1 + V₂ p.1 * p.2 :=
    two_dirac_prod_ae_eval (hmY₂ measurableSet_Ioi)
      (by dsimp only [V₂]; norm_num) (by dsimp only [V₂]; norm_num)
      (by dsimp only [V₂]; norm_num) (by dsimp only [V₂]; norm_num)
  have hpos₂ : 0 ≤ ∫ p, (p.1 + V₂ p.1 * p.2) ^ (1 / (2 : ℝ)) ∂P := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hY₂_pos] with p hp
    exact Real.rpow_nonneg hp.le _
  exact ⟨hind, by rw [hW_eval.2]; norm_num, hW2_eval.1, by rw [hW2_eval.2]; norm_num,
    fun _ => by norm_num [V₁], fun _ => by norm_num [V₁, V₂], hY₁_pos, hY₂_pos, hlt,
    pow_lt_pow_left₀ hlt hpos₂ (by norm_num)⟩

end ApplicationWitness

end Papers.spiegelman_univariate_extension_jensens_inequality_1980

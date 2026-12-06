module

public import Mathlib.MeasureTheory.Measure.Support
public import PaperLib.MeasureTheory.Integral.NormalIntegrand
public import Papers.spiegelman_univariate_extension_jensens_inequality_1980.Defs

import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Tactic.Linarith

/-!
# Spiegelman's Univariate Extension of Jensen's Inequality

Formalization of the main Theorem of Clifford H. Spiegelman's paper
*"A Univariate Extension of Jensen's Inequality"* (1980, `main.tex:33-47, 122-129, 146-148`).

## Main results

* `spiegelman_theorem_ereal`: unconditional extended-real (`EReal`) inequality
  `MeasureTheory.erealIntegral μF (fun x => (L x : EReal)) ≤`
  `MeasureTheory.erealIntegral μG (fun x => (L x : EReal))` for any concave function `L` on any
  convex set `I : Set ℝ` supporting `μF` and `μG` a.e., under `ConditionCSharp μF μG μ`
  (covering both Case 1 `∫ |L| dG = ∞` and Case 2 `∫ |L| dG < ∞` of `main.tex:122-141`).
* `spiegelman_theorem_of_integrable_left`: one-sided integrability strengthening showing
  `Integrable L μF → Integrable L μG ∧ ∫ x, L x ∂μF ≤ ∫ x, L x ∂μG`.
* `spiegelman_theorem`: exact 1-to-1 Bochner-integral statement of the Theorem (`main.tex:33-45`)
  on an open interval `I` containing `μF.support` and `μG.support` under `ConditionC μF μG μ`.
* `spiegelman_theorem_any_interval`: extension to arbitrary intervals `I` (`main.tex:148`).
* `spiegelman_theorem_stieltjes`: `StieltjesFunction ℝ` distribution-function version.
* `jensen_of_spiegelman`: reduction to Jensen's inequality when `μG = Measure.dirac μ`
  (`main.tex:47`) using `ConditionCSharp`.
* `dirac_conditionC_counterexample`: counterexample showing literal `ConditionC` (`X ≤ μ` and
  `X ≥ μ`) fails at `X = μ` for `μF = (1/2)(δ_{-1} + δ_1)` and `μG = δ_0`.
-/

public section

open MeasureTheory Set Filter Function
open scoped ENNReal Topology ProbabilityTheory

namespace Papers.spiegelman_univariate_extension_jensens_inequality_1980

/-! ### Ray-measure dominance from `ConditionCSharp` -/

section RayDominance

private lemma measure_Iic_ge_of_conditionCSharp {μF μG : Measure ℝ}
    [IsProbabilityMeasure μF] [IsProbabilityMeasure μG] {μ : ℝ}
    (hC : ConditionCSharp μF μG μ) {t : ℝ} (ht : t < μ) :
    μG (Iic t) ≤ μF (Iic t) := by
  rw [← ProbabilityTheory.ofReal_cdf μG t, ← ProbabilityTheory.ofReal_cdf μF t]
  exact ENNReal.ofReal_le_ofReal (hC.1 t ht)

private lemma measure_Iio_ge_of_conditionCSharp {μF μG : Measure ℝ}
    [IsProbabilityMeasure μF] [IsProbabilityMeasure μG] {μ : ℝ}
    (hC : ConditionCSharp μF μG μ) {t : ℝ} (ht : t ≤ μ) :
    μG (Iio t) ≤ μF (Iio t) := by
  let s : ℕ → Set ℝ := fun n => Iic (t - 1 / ((n : ℝ) + 1))
  have hs_union : Iio t = ⋃ n : ℕ, s n := by
    ext x
    simp only [mem_Iio, mem_iUnion, mem_Iic, s]
    constructor
    · intro hxt
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hxt)
      exact ⟨n, by linarith⟩
    · rintro ⟨n, hn⟩
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  have hs_mono : Monotone s := by
    intro m n hmn
    refine Iic_subset_Iic.mpr ?_
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hle : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
    have hdiv : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := one_div_le_one_div_of_le hm_pos hle
    linarith
  rw [hs_union, hs_mono.measure_iUnion]
  refine iSup_le fun n => ?_
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have hlt_μ : t - 1 / ((n : ℝ) + 1) < μ := by linarith
  exact (measure_Iic_ge_of_conditionCSharp hC hlt_μ).trans
    (measure_mono (subset_iUnion s n))

private lemma measure_Ioi_ge_of_conditionCSharp {μF μG : Measure ℝ}
    [IsProbabilityMeasure μF] [IsProbabilityMeasure μG] {μ : ℝ}
    (hC : ConditionCSharp μF μG μ) {t : ℝ} (ht : μ ≤ t) :
    μG (Ioi t) ≤ μF (Ioi t) := by
  have hcompl : Ioi t = (Iic t)ᶜ := by ext x; simp
  rw [hcompl, measure_compl measurableSet_Iic (measure_ne_top μG _),
    measure_compl measurableSet_Iic (measure_ne_top μF _), measure_univ, measure_univ]
  refine tsub_le_tsub_left ?_ 1
  rw [← ProbabilityTheory.ofReal_cdf μF t, ← ProbabilityTheory.ofReal_cdf μG t]
  exact ENNReal.ofReal_le_ofReal (hC.2 t ht)

private lemma measure_Ici_ge_of_conditionCSharp {μF μG : Measure ℝ}
    [IsProbabilityMeasure μF] [IsProbabilityMeasure μG] {μ : ℝ}
    (hC : ConditionCSharp μF μG μ) {t : ℝ} (ht : μ < t) :
    μG (Ici t) ≤ μF (Ici t) := by
  let s : ℕ → Set ℝ := fun n => Ioi (t - (t - μ) / ((n : ℝ) + 2))
  have hs_inter : Ici t = ⋂ n : ℕ, s n := by
    ext x
    simp only [mem_Ici, mem_iInter, mem_Ioi, s]
    constructor
    · intro htx n
      have hpos : (0 : ℝ) < (t - μ) / ((n : ℝ) + 2) :=
        div_pos (sub_pos.mpr ht) (by positivity)
      linarith
    · intro hx
      by_contra hlt
      push Not at hlt
      have hpos : 0 < t - x := sub_pos.mpr hlt
      obtain ⟨n, hn⟩ := exists_nat_gt ((t - μ) / (t - x))
      have hden : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hdiv : (t - μ) / ((n : ℝ) + 2) < t - x := by
        rw [div_lt_iff₀ hden]
        have h1 : t - μ < (n : ℝ) * (t - x) := (div_lt_iff₀ hpos).mp hn
        nlinarith
      have hxn := hx n
      linarith
  have hs_anti : Antitone s := by
    intro m n hmn
    refine Ioi_subset_Ioi ?_
    have hm_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have hle : (m : ℝ) + 2 ≤ (n : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right hmn 2
    have hdiv : (t - μ) / ((n : ℝ) + 2) ≤ (t - μ) / ((m : ℝ) + 2) :=
      div_le_div_of_nonneg_left (sub_nonneg.mpr ht.le) hm_pos hle
    linarith
  have hm : ∀ n, MeasurableSet (s n) := fun _ => measurableSet_Ioi
  rw [hs_inter, hs_anti.measure_iInter (fun n => (hm n).nullMeasurableSet)
    ⟨0, measure_ne_top μG _⟩, hs_anti.measure_iInter (fun n => (hm n).nullMeasurableSet)
    ⟨0, measure_ne_top μF _⟩]
  refine le_iInf fun n => ?_
  have hle_μ : μ ≤ t - (t - μ) / ((n : ℝ) + 2) := by
    have h2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hdiv : (t - μ) / ((n : ℝ) + 2) ≤ (t - μ) / 2 :=
      div_le_div_of_nonneg_left (sub_nonneg.mpr ht.le) (by norm_num) h2
    linarith
  exact (iInf_le _ n).trans (measure_Ioi_ge_of_conditionCSharp hC hle_μ)

end RayDominance

/-! ### Layer-cake ray monotonicity -/

section LayerCakeRay

private lemma measurableSet_convex {I : Set ℝ} (hI : Convex ℝ I) : MeasurableSet I := by
  have heq : I = interior I ∪ (I \ interior I) := by
    ext x
    by_cases hx : x ∈ interior I
    · simp [hx, interior_subset hx]
    · simp [hx]
  rw [heq]
  exact isOpen_interior.measurableSet.union (finite_convex_diff_interior hI).measurableSet

private lemma lintegral_Iio_antitone_le {μF μG : Measure ℝ}
    [IsProbabilityMeasure μF] [IsProbabilityMeasure μG] {I : Set ℝ} {μ : ℝ} {g : ℝ → ℝ}
    (hI : Convex ℝ I) (hF : ∀ᵐ x ∂μF, x ∈ I) (hG : ∀ᵐ x ∂μG, x ∈ I)
    (hC : ConditionCSharp μF μG μ) (hg_anti : AntitoneOn g (I ∩ Iio μ))
    (hg_nn : ∀ x ∈ I ∩ Iio μ, 0 ≤ g x)
    (hmF : AEMeasurable g (μF.restrict (Iio μ)))
    (hmG : AEMeasurable g (μG.restrict (Iio μ))) :
    ∫⁻ x in Iio μ, ENNReal.ofReal (g x) ∂μG ≤
      ∫⁻ x in Iio μ, ENNReal.ofReal (g x) ∂μF := by
  have hF_nn : 0 ≤ᵐ[μF.restrict (Iio μ)] g := by
    filter_upwards [ae_restrict_of_ae hF, ae_restrict_mem measurableSet_Iio] with x hxI hxμ
    exact hg_nn x ⟨hxI, hxμ⟩
  have hG_nn : 0 ≤ᵐ[μG.restrict (Iio μ)] g := by
    filter_upwards [ae_restrict_of_ae hG, ae_restrict_mem measurableSet_Iio] with x hxI hxμ
    exact hg_nn x ⟨hxI, hxμ⟩
  rw [lintegral_eq_lintegral_meas_le (μG.restrict (Iio μ)) hG_nn hmG,
    lintegral_eq_lintegral_meas_le (μF.restrict (Iio μ)) hF_nn hmF]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _ht
  set S : Set ℝ := {x ∈ I ∩ Iio μ | t ≤ g x}
  have hS_meas : MeasurableSet S := by
    by_cases hne : S.Nonempty
    · have hbdd : BddAbove S := ⟨μ, fun x hx => hx.1.2.le⟩
      set c : ℝ := sSup S
      have hc_le : c ≤ μ := csSup_le hne fun x hx => hx.1.2.le
      by_cases hc_mem : c ∈ S
      · have hS_eq : S = I ∩ Iic c := by
          ext x
          constructor
          · intro hx
            exact ⟨hx.1.1, le_csSup hbdd hx⟩
          · rintro ⟨hxI, hxc⟩
            exact ⟨⟨hxI, hxc.trans_lt hc_mem.1.2⟩,
              hc_mem.2.trans (hg_anti ⟨hxI, hxc.trans_lt hc_mem.1.2⟩ hc_mem.1 hxc)⟩
        rw [hS_eq]
        exact (measurableSet_convex hI).inter measurableSet_Iic
      · have hS_eq : S = I ∩ Iio c := by
          ext x
          constructor
          · intro hx
            refine ⟨hx.1.1, lt_of_le_of_ne (le_csSup hbdd hx) ?_⟩
            rintro rfl
            exact hc_mem hx
          · rintro ⟨hxI, hxc⟩
            obtain ⟨y, hyS, hxy⟩ := (lt_csSup_iff hbdd hne).mp hxc
            exact ⟨⟨hxI, hxc.trans_le hc_le⟩,
              hyS.2.trans (hg_anti ⟨hxI, hxc.trans_le hc_le⟩ hyS.1 hxy.le)⟩
        rw [hS_eq]
        exact (measurableSet_convex hI).inter measurableSet_Iio
    · rw [not_nonempty_iff_eq_empty.mp hne]
      exact MeasurableSet.empty
  have hcongrG : (μG.restrict (Iio μ)) {x | t ≤ g x} = (μG.restrict (Iio μ)) S := by
    refine measure_congr ?_
    filter_upwards [ae_restrict_of_ae hG, ae_restrict_mem measurableSet_Iio] with x hxI hxμ
    exact ⟨fun htx => ⟨⟨hxI, hxμ⟩, htx⟩, fun hxS => hxS.2⟩
  have hcongrF : (μF.restrict (Iio μ)) {x | t ≤ g x} = (μF.restrict (Iio μ)) S := by
    refine measure_congr ?_
    filter_upwards [ae_restrict_of_ae hF, ae_restrict_mem measurableSet_Iio] with x hxI hxμ
    exact ⟨fun htx => ⟨⟨hxI, hxμ⟩, htx⟩, fun hxS => hxS.2⟩
  rw [hcongrG, hcongrF, Measure.restrict_apply hS_meas, Measure.restrict_apply hS_meas]
  have hS_sub : S ∩ Iio μ = S := inter_eq_left.mpr fun _ hx => hx.1.2
  rw [hS_sub]
  by_cases hne : S.Nonempty
  · have hbdd : BddAbove S := ⟨μ, fun x hx => hx.1.2.le⟩
    set c : ℝ := sSup S
    have hc_le : c ≤ μ := csSup_le hne fun x hx => hx.1.2.le
    by_cases hc_mem : c ∈ S
    · have hS_eq : S = I ∩ Iic c := by
        ext x
        constructor
        · intro hx; exact ⟨hx.1.1, le_csSup hbdd hx⟩
        · rintro ⟨hxI, hxc⟩
          exact ⟨⟨hxI, hxc.trans_lt hc_mem.1.2⟩,
            hc_mem.2.trans (hg_anti ⟨hxI, hxc.trans_lt hc_mem.1.2⟩ hc_mem.1 hxc)⟩
      have hGF_eq : μG (I ∩ Iic c) = μG (Iic c) := measure_congr (by
        filter_upwards [hG] with x hx; exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩)
      have hFF_eq : μF (I ∩ Iic c) = μF (Iic c) := measure_congr (by
        filter_upwards [hF] with x hx; exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩)
      rw [hS_eq, hGF_eq, hFF_eq]
      exact measure_Iic_ge_of_conditionCSharp hC hc_mem.1.2
    · have hS_eq : S = I ∩ Iio c := by
        ext x
        constructor
        · intro hx
          refine ⟨hx.1.1, lt_of_le_of_ne (le_csSup hbdd hx) ?_⟩
          rintro rfl
          exact hc_mem hx
        · rintro ⟨hxI, hxc⟩
          obtain ⟨y, hyS, hxy⟩ := (lt_csSup_iff hbdd hne).mp hxc
          exact ⟨⟨hxI, hxc.trans_le hc_le⟩,
            hyS.2.trans (hg_anti ⟨hxI, hxc.trans_le hc_le⟩ hyS.1 hxy.le)⟩
      have hGF_eq : μG (I ∩ Iio c) = μG (Iio c) := measure_congr (by
        filter_upwards [hG] with x hx; exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩)
      have hFF_eq : μF (I ∩ Iio c) = μF (Iio c) := measure_congr (by
        filter_upwards [hF] with x hx; exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩)
      rw [hS_eq, hGF_eq, hFF_eq]
      exact measure_Iio_ge_of_conditionCSharp hC hc_le
  · rw [not_nonempty_iff_eq_empty.mp hne]
    simp

private lemma lintegral_Ioi_monotone_le {μF μG : Measure ℝ}
    [IsProbabilityMeasure μF] [IsProbabilityMeasure μG] {I : Set ℝ} {μ : ℝ} {g : ℝ → ℝ}
    (hI : Convex ℝ I) (hF : ∀ᵐ x ∂μF, x ∈ I) (hG : ∀ᵐ x ∂μG, x ∈ I)
    (hC : ConditionCSharp μF μG μ) (hg_mono : MonotoneOn g (I ∩ Ioi μ))
    (hg_nn : ∀ x ∈ I ∩ Ioi μ, 0 ≤ g x)
    (hmF : AEMeasurable g (μF.restrict (Ioi μ)))
    (hmG : AEMeasurable g (μG.restrict (Ioi μ))) :
    ∫⁻ x in Ioi μ, ENNReal.ofReal (g x) ∂μG ≤
      ∫⁻ x in Ioi μ, ENNReal.ofReal (g x) ∂μF := by
  have hF_nn : 0 ≤ᵐ[μF.restrict (Ioi μ)] g := by
    filter_upwards [ae_restrict_of_ae hF, ae_restrict_mem measurableSet_Ioi] with x hxI hxμ
    exact hg_nn x ⟨hxI, hxμ⟩
  have hG_nn : 0 ≤ᵐ[μG.restrict (Ioi μ)] g := by
    filter_upwards [ae_restrict_of_ae hG, ae_restrict_mem measurableSet_Ioi] with x hxI hxμ
    exact hg_nn x ⟨hxI, hxμ⟩
  rw [lintegral_eq_lintegral_meas_le (μG.restrict (Ioi μ)) hG_nn hmG,
    lintegral_eq_lintegral_meas_le (μF.restrict (Ioi μ)) hF_nn hmF]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _ht
  set S : Set ℝ := {x ∈ I ∩ Ioi μ | t ≤ g x}
  have hS_meas : MeasurableSet S := by
    by_cases hne : S.Nonempty
    · have hbdd : BddBelow S := ⟨μ, fun x hx => hx.1.2.le⟩
      set c : ℝ := sInf S
      have hc_ge : μ ≤ c := le_csInf hne fun x hx => hx.1.2.le
      by_cases hc_mem : c ∈ S
      · have hS_eq : S = I ∩ Ici c := by
          ext x
          constructor
          · intro hx
            exact ⟨hx.1.1, csInf_le hbdd hx⟩
          · rintro ⟨hxI, hcx⟩
            exact ⟨⟨hxI, hc_mem.1.2.trans_le hcx⟩,
              hc_mem.2.trans (hg_mono hc_mem.1 ⟨hxI, hc_mem.1.2.trans_le hcx⟩ hcx)⟩
        rw [hS_eq]
        exact (measurableSet_convex hI).inter measurableSet_Ici
      · have hS_eq : S = I ∩ Ioi c := by
          ext x
          constructor
          · intro hx
            refine ⟨hx.1.1, lt_of_le_of_ne (csInf_le hbdd hx) ?_⟩
            rintro rfl
            exact hc_mem hx
          · rintro ⟨hxI, hcx⟩
            obtain ⟨y, hyS, hyx⟩ := (csInf_lt_iff hbdd hne).mp hcx
            exact ⟨⟨hxI, hc_ge.trans_lt hcx⟩,
              hyS.2.trans (hg_mono hyS.1 ⟨hxI, hc_ge.trans_lt hcx⟩ hyx.le)⟩
        rw [hS_eq]
        exact (measurableSet_convex hI).inter measurableSet_Ioi
    · rw [not_nonempty_iff_eq_empty.mp hne]
      exact MeasurableSet.empty
  have hcongrG : (μG.restrict (Ioi μ)) {x | t ≤ g x} = (μG.restrict (Ioi μ)) S := by
    refine measure_congr ?_
    filter_upwards [ae_restrict_of_ae hG, ae_restrict_mem measurableSet_Ioi] with x hxI hxμ
    exact ⟨fun htx => ⟨⟨hxI, hxμ⟩, htx⟩, fun hxS => hxS.2⟩
  have hcongrF : (μF.restrict (Ioi μ)) {x | t ≤ g x} = (μF.restrict (Ioi μ)) S := by
    refine measure_congr ?_
    filter_upwards [ae_restrict_of_ae hF, ae_restrict_mem measurableSet_Ioi] with x hxI hxμ
    exact ⟨fun htx => ⟨⟨hxI, hxμ⟩, htx⟩, fun hxS => hxS.2⟩
  rw [hcongrG, hcongrF, Measure.restrict_apply hS_meas, Measure.restrict_apply hS_meas]
  have hS_sub : S ∩ Ioi μ = S := inter_eq_left.mpr fun _ hx => hx.1.2
  rw [hS_sub]
  by_cases hne : S.Nonempty
  · have hbdd : BddBelow S := ⟨μ, fun x hx => hx.1.2.le⟩
    set c : ℝ := sInf S
    have hc_ge : μ ≤ c := le_csInf hne fun x hx => hx.1.2.le
    by_cases hc_mem : c ∈ S
    · have hS_eq : S = I ∩ Ici c := by
        ext x
        constructor
        · intro hx; exact ⟨hx.1.1, csInf_le hbdd hx⟩
        · rintro ⟨hxI, hcx⟩
          exact ⟨⟨hxI, hc_mem.1.2.trans_le hcx⟩,
            hc_mem.2.trans (hg_mono hc_mem.1 ⟨hxI, hc_mem.1.2.trans_le hcx⟩ hcx)⟩
      have hGF_eq : μG (I ∩ Ici c) = μG (Ici c) := measure_congr (by
        filter_upwards [hG] with x hx; exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩)
      have hFF_eq : μF (I ∩ Ici c) = μF (Ici c) := measure_congr (by
        filter_upwards [hF] with x hx; exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩)
      rw [hS_eq, hGF_eq, hFF_eq]
      exact measure_Ici_ge_of_conditionCSharp hC hc_mem.1.2
    · have hS_eq : S = I ∩ Ioi c := by
        ext x
        constructor
        · intro hx
          refine ⟨hx.1.1, lt_of_le_of_ne (csInf_le hbdd hx) ?_⟩
          rintro rfl
          exact hc_mem hx
        · rintro ⟨hxI, hcx⟩
          obtain ⟨y, hyS, hyx⟩ := (csInf_lt_iff hbdd hne).mp hcx
          exact ⟨⟨hxI, hc_ge.trans_lt hcx⟩,
            hyS.2.trans (hg_mono hyS.1 ⟨hxI, hc_ge.trans_lt hcx⟩ hyx.le)⟩
      have hGF_eq : μG (I ∩ Ioi c) = μG (Ioi c) := measure_congr (by
        filter_upwards [hG] with x hx; exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩)
      have hFF_eq : μF (I ∩ Ioi c) = μF (Ioi c) := measure_congr (by
        filter_upwards [hF] with x hx; exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩)
      rw [hS_eq, hGF_eq, hFF_eq]
      exact measure_Ioi_ge_of_conditionCSharp hC hc_ge
  · rw [not_nonempty_iff_eq_empty.mp hne]
    simp

private lemma lintegral_split_Iio_Ioi_le {μF μG : Measure ℝ}
    [IsProbabilityMeasure μF] [IsProbabilityMeasure μG] {I : Set ℝ} {μ : ℝ} {g : ℝ → ℝ}
    (hI : Convex ℝ I) (hF : ∀ᵐ x ∂μF, x ∈ I) (hG : ∀ᵐ x ∂μG, x ∈ I)
    (hC : ConditionCSharp μF μG μ) (hg_anti : AntitoneOn g (I ∩ Iio μ))
    (hg_mono : MonotoneOn g (I ∩ Ioi μ)) (hg_nn : ∀ x ∈ I, 0 ≤ g x)
    (hg_zero : g μ = 0)
    (hmF : AEMeasurable g μF) (hmG : AEMeasurable g μG) :
    ∫⁻ x, ENNReal.ofReal (g x) ∂μG ≤ ∫⁻ x, ENNReal.ofReal (g x) ∂μF := by
  have hsplit : ∀ ν : Measure ℝ,
      ∫⁻ x, ENNReal.ofReal (g x) ∂ν =
        (∫⁻ x in Iio μ, ENNReal.ofReal (g x) ∂ν) +
          (∫⁻ x in Ioi μ, ENNReal.ofReal (g x) ∂ν) := by
    intro ν
    have h1 : ∫⁻ x, ENNReal.ofReal (g x) ∂ν =
        (∫⁻ x in Iio μ, ENNReal.ofReal (g x) ∂ν) +
          (∫⁻ x in Ici μ, ENNReal.ofReal (g x) ∂ν) := by
      have hcompl : (Iio μ)ᶜ = Ici μ := by ext x; simp
      rw [← hcompl]
      exact (lintegral_add_compl (fun x => ENNReal.ofReal (g x)) measurableSet_Iio).symm
    have h2 : ∫⁻ x in Ici μ, ENNReal.ofReal (g x) ∂ν =
        ∫⁻ x in Ioi μ, ENNReal.ofReal (g x) ∂ν := by
      have hdisj : Ici μ = {μ} ∪ Ioi μ := by
        ext x; simp [le_iff_eq_or_lt]
      rw [hdisj, lintegral_union measurableSet_Ioi (by simp)]
      have hpt : ∫⁻ x in ({μ} : Set ℝ), ENNReal.ofReal (g x) ∂ν = 0 := by
        rw [lintegral_singleton, hg_zero, ENNReal.ofReal_zero, zero_mul]
      rw [hpt, zero_add]
    rw [h1, h2]
  rw [hsplit μG, hsplit μF]
  refine add_le_add ?_ ?_
  · exact lintegral_Iio_antitone_le hI hF hG hC hg_anti (fun x hx => hg_nn x hx.1)
      hmF.restrict hmG.restrict
  · exact lintegral_Ioi_monotone_le hI hF hG hC hg_mono (fun x hx => hg_nn x hx.1)
      hmF.restrict hmG.restrict

end LayerCakeRay

/-! ### Core gap inequality and Spiegelman's Theorem -/

section MainTheorems

/-- Core supporting-affine gap comparison: for `μ ∈ interior I` and a supergradient `c` of `L`
at `μ`, the nonnegative convex gap `g x = L μ + c * (x - μ) - L x` satisfies
`∫⁻ g ∂μG ≤ ∫⁻ g ∂μF`. -/
private lemma lintegral_gap_le_of_conditionCSharp {μF μG : Measure ℝ}
    [IsProbabilityMeasure μF] [IsProbabilityMeasure μG] {I : Set ℝ} {L : ℝ → ℝ} {μ : ℝ}
    (hL : ConcaveOn ℝ I L) (hμ_int : μ ∈ interior I)
    (hF : ∀ᵐ x ∂μF, x ∈ I) (hG : ∀ᵐ x ∂μG, x ∈ I)
    (hC : ConditionCSharp μF μG μ) :
    ∃ c : ℝ,
      (∀ x ∈ I, L x ≤ L μ + c * (x - μ)) ∧
      ∫⁻ x, ENNReal.ofReal (L μ + c * (x - μ) - L x) ∂μG ≤
        ∫⁻ x, ENNReal.ofReal (L μ + c * (x - μ) - L x) ∂μF := by
  obtain ⟨c, hc⟩ := exists_supergradient_of_concaveOn_interior hL hμ_int
  refine ⟨c, hc, ?_⟩
  let g : ℝ → ℝ := fun x => L μ + c * (x - μ) - L x
  have hμ_mem : μ ∈ I := interior_subset hμ_int
  have hg_nn : ∀ x ∈ I, 0 ≤ g x := fun x hx => sub_nonneg.mpr (hc x hx)
  have hg_zero : g μ = 0 := by simp [g]
  have hg_cvx : ConvexOn ℝ I g := by
    have haff : ConvexOn ℝ I (fun x => L μ + c * (x - μ)) := by
      refine ⟨hL.1, fun x _ y _ a b _ _ hab => ?_⟩
      simp only [smul_eq_mul]
      have h1 : a * (L μ + c * (x - μ)) + b * (L μ + c * (y - μ)) =
          (a + b) * L μ + c * (a * x + b * y - (a + b) * μ) := by ring
      rw [h1, hab, one_mul, one_mul]
    exact haff.add hL.neg
  have hg_anti : AntitoneOn g (I ∩ Iio μ) := by
    intro x hx y hy hxy
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · exact le_rfl
    have hθ_pos : 0 < (y - x) / (μ - x) := div_pos (sub_pos.mpr hlt) (sub_pos.mpr hx.2)
    have hθ_lt : (y - x) / (μ - x) < 1 :=
      (div_lt_one (sub_pos.mpr hx.2)).mpr (sub_lt_sub_right hy.2 x)
    set θ : ℝ := (y - x) / (μ - x)
    have hcombo : (1 - θ) • x + θ • μ = y := by
      simp only [smul_eq_mul, θ]
      have hne : μ - x ≠ 0 := ne_of_gt (sub_pos.mpr hx.2)
      field_simp [hne]
      ring
    have hcvx := hg_cvx.2 hx.1 hμ_mem (sub_nonneg.mpr hθ_lt.le) hθ_pos.le (by ring)
    rw [hcombo] at hcvx
    simp only [smul_eq_mul, hg_zero, mul_zero, add_zero] at hcvx
    have h1 : (1 - θ) * g x ≤ 1 * g x :=
      mul_le_mul_of_nonneg_right (by linarith) (hg_nn x hx.1)
    linarith
  have hg_mono : MonotoneOn g (I ∩ Ioi μ) := by
    intro x hx y hy hxy
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · exact le_rfl
    have hθ_pos : 0 < (x - μ) / (y - μ) := div_pos (sub_pos.mpr hx.2) (sub_pos.mpr hy.2)
    have hθ_lt : (x - μ) / (y - μ) < 1 := (div_lt_one (sub_pos.mpr hy.2)).mpr (by linarith)
    set θ : ℝ := (x - μ) / (y - μ)
    have hcombo : (1 - θ) • μ + θ • y = x := by
      simp only [smul_eq_mul, θ]
      have hne : y - μ ≠ 0 := ne_of_gt (sub_pos.mpr hy.2)
      field_simp [hne]
      ring
    have hcvx := hg_cvx.2 hμ_mem hy.1 (sub_nonneg.mpr hθ_lt.le) hθ_pos.le (by ring)
    rw [hcombo] at hcvx
    simp only [smul_eq_mul, hg_zero, mul_zero, zero_add] at hcvx
    have h1 : θ * g y ≤ 1 * g y :=
      mul_le_mul_of_nonneg_right hθ_lt.le (hg_nn y hy.1)
    linarith
  have hmF : AEMeasurable g μF :=
    (measurable_const.add
      (measurable_const.mul (measurable_id.sub measurable_const))).aemeasurable.sub
      (aestronglyMeasurable_of_concaveOn hL hF).aemeasurable
  have hmG : AEMeasurable g μG :=
    (measurable_const.add
      (measurable_const.mul (measurable_id.sub measurable_const))).aemeasurable.sub
      (aestronglyMeasurable_of_concaveOn hL hG).aemeasurable
  exact lintegral_split_Iio_Ioi_le hL.1 hF hG hC hg_anti hg_mono hg_nn hg_zero hmF hmG

/-- Interior case (`μ ∈ interior I`) of `spiegelman_theorem_of_integrable_left`. -/
private lemma spiegelman_theorem_of_mem_interior {μF μG : Measure ℝ}
    [IsProbabilityMeasure μF] [IsProbabilityMeasure μG] {I : Set ℝ} {L : ℝ → ℝ} {μ : ℝ}
    (hL : ConcaveOn ℝ I L) (hF : ∀ᵐ x ∂μF, x ∈ I) (hG : ∀ᵐ x ∂μG, x ∈ I)
    (hidF : Integrable id μF) (hidG : Integrable id μG)
    (hmeanF : ∫ x, x ∂μF = μ) (hmeanG : ∫ x, x ∂μG = μ)
    (hC : ConditionCSharp μF μG μ) (hμ_int : μ ∈ interior I) (hLF : Integrable L μF) :
    Integrable L μG ∧ ∫ x, L x ∂μF ≤ ∫ x, L x ∂μG := by
  obtain ⟨c, hc, hgap⟩ := lintegral_gap_le_of_conditionCSharp hL hμ_int hF hG hC
  let A : ℝ → ℝ := fun x => L μ + c * (x - μ)
  let g : ℝ → ℝ := fun x => A x - L x
  have hAF : Integrable A μF :=
    (integrable_const (L μ)).add ((hidF.sub (integrable_const μ)).const_mul c)
  have hAG : Integrable A μG :=
    (integrable_const (L μ)).add ((hidG.sub (integrable_const μ)).const_mul c)
  have hmean_AF : ∫ x, A x ∂μF = L μ := by
    have hidF' : Integrable (fun x : ℝ => x) μF := hidF
    have hsub : Integrable (fun x : ℝ => x - μ) μF := hidF'.sub (integrable_const μ)
    calc ∫ x, (L μ + c * (x - μ)) ∂μF
        = (∫ _ : ℝ, L μ ∂μF) + ∫ x, c * (x - μ) ∂μF :=
          integral_add (integrable_const _) (hsub.const_mul c)
      _ = L μ + c * ∫ x, (x - μ) ∂μF := by
          simp [integral_const, integral_const_mul]
      _ = L μ + c * (∫ x, x ∂μF - μ) := by
          rw [integral_sub hidF' (integrable_const μ)]
          simp [integral_const]
      _ = L μ := by rw [hmeanF, sub_self, mul_zero, add_zero]
  have hmean_AG : ∫ x, A x ∂μG = L μ := by
    have hidG' : Integrable (fun x : ℝ => x) μG := hidG
    have hsub : Integrable (fun x : ℝ => x - μ) μG := hidG'.sub (integrable_const μ)
    calc ∫ x, (L μ + c * (x - μ)) ∂μG
        = (∫ _ : ℝ, L μ ∂μG) + ∫ x, c * (x - μ) ∂μG :=
          integral_add (integrable_const _) (hsub.const_mul c)
      _ = L μ + c * ∫ x, (x - μ) ∂μG := by
          simp [integral_const, integral_const_mul]
      _ = L μ + c * (∫ x, x ∂μG - μ) := by
          rw [integral_sub hidG' (integrable_const μ)]
          simp [integral_const]
      _ = L μ := by rw [hmeanG, sub_self, mul_zero, add_zero]
  have hgF : Integrable g μF := hAF.sub hLF
  have hgF_nn : 0 ≤ᵐ[μF] g := by
    filter_upwards [hF] with x hx
    exact sub_nonneg.mpr (hc x hx)
  have hgG_nn : 0 ≤ᵐ[μG] g := by
    filter_upwards [hG] with x hx
    exact sub_nonneg.mpr (hc x hx)
  have hlint_F_eq : ∫⁻ x, ENNReal.ofReal (g x) ∂μF = ENNReal.ofReal (∫ x, g x ∂μF) :=
    (ofReal_integral_eq_lintegral_ofReal hgF hgF_nn).symm
  have hlint_G_lt : ∫⁻ x, ENNReal.ofReal (g x) ∂μG < ⊤ :=
    lt_of_le_of_lt hgap (hlint_F_eq ▸ ENNReal.ofReal_lt_top)
  have hgG_aestr : AEStronglyMeasurable g μG :=
    hAG.aestronglyMeasurable.sub (aestronglyMeasurable_of_concaveOn hL hG)
  have hgG : Integrable g μG := by
    refine ⟨hgG_aestr, ?_⟩
    have hnorm : ∫⁻ x, ‖g x‖ₑ ∂μG = ∫⁻ x, ENNReal.ofReal (g x) ∂μG := by
      refine lintegral_congr_ae ?_
      filter_upwards [hgG_nn] with x hx
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hx]
    rw [HasFiniteIntegral, hnorm]
    exact hlint_G_lt
  have hLG : Integrable L μG := by
    have hL_eq : L = fun x => A x - g x := by ext x; simp [g]
    rw [hL_eq]
    exact hAG.sub hgG
  refine ⟨hLG, ?_⟩
  have hlint_G_eq : ∫⁻ x, ENNReal.ofReal (g x) ∂μG = ENNReal.ofReal (∫ x, g x ∂μG) :=
    (ofReal_integral_eq_lintegral_ofReal hgG hgG_nn).symm
  have hg_le : ∫ x, g x ∂μG ≤ ∫ x, g x ∂μF := by
    rw [hlint_G_eq, hlint_F_eq] at hgap
    exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae hgF_nn)).mp hgap
  have hLF_eq : ∫ x, L x ∂μF = L μ - ∫ x, g x ∂μF := by
    have hsub : ∫ x, g x ∂μF = ∫ x, A x ∂μF - ∫ x, L x ∂μF := integral_sub hAF hLF
    linarith
  have hLG_eq : ∫ x, L x ∂μG = L μ - ∫ x, g x ∂μG := by
    have hsub : ∫ x, g x ∂μG = ∫ x, A x ∂μG - ∫ x, L x ∂μG := integral_sub hAG hLG
    linarith
  linarith

/-- One-sided integrability strengthening of Spiegelman's theorem under `ConditionCSharp` on an
arbitrary convex set `I : Set ℝ`: if `L` is `μF`-integrable, then `L` is automatically
`μG`-integrable and `∫ x, L x ∂μF ≤ ∫ x, L x ∂μG`. -/
theorem spiegelman_theorem_of_integrable_left {μF μG : Measure ℝ}
    [IsProbabilityMeasure μF] [IsProbabilityMeasure μG] {I : Set ℝ} {L : ℝ → ℝ} {μ : ℝ}
    (hL : ConcaveOn ℝ I L) (hF : ∀ᵐ x ∂μF, x ∈ I) (hG : ∀ᵐ x ∂μG, x ∈ I)
    (hidF : Integrable id μF) (hidG : Integrable id μG)
    (hmeanF : ∫ x, x ∂μF = μ) (hmeanG : ∫ x, x ∂μG = μ)
    (hC : ConditionCSharp μF μG μ) (hLF : Integrable L μF) :
    Integrable L μG ∧ ∫ x, L x ∂μF ≤ ∫ x, L x ∂μG := by
  by_cases hμ_int : μ ∈ interior I
  · exact spiegelman_theorem_of_mem_interior hL hF hG hidF hidG hmeanF hmeanG hC hμ_int hLF
  · have hnotF : (∫ x, x ∂μF) ∉ interior I := hmeanF ▸ hμ_int
    have hnotG : (∫ x, x ∂μG) ∉ interior I := hmeanG ▸ hμ_int
    have haeF := ae_eq_const_of_convex_notMem_interior hL.1 hF hidF hnotF
    have haeG := ae_eq_const_of_convex_notMem_interior hL.1 hG hidG hnotG
    rw [hmeanF] at haeF
    rw [hmeanG] at haeG
    have hLG_ae : L =ᵐ[μG] fun _ => L μ := haeG.mono fun x hx => by simp [hx]
    have hLF_ae : L =ᵐ[μF] fun _ => L μ := haeF.mono fun x hx => by simp [hx]
    have hLG : Integrable L μG := (integrable_const (L μ)).congr hLG_ae.symm
    refine ⟨hLG, ?_⟩
    rw [integral_congr_ae hLF_ae, integral_congr_ae hLG_ae]
    simp

/-- Unconditional extended-real (`EReal`) version of Spiegelman's Theorem (`main.tex:33-45,
122-141, 148`), covering both Case 1 (`∫ |L| dG = ∞`, where both sides equal `-∞`) and Case 2
(`∫ |L| dG < ∞`) on any convex set `I : Set ℝ`. -/
theorem spiegelman_theorem_ereal {μF μG : Measure ℝ}
    [IsProbabilityMeasure μF] [IsProbabilityMeasure μG] {I : Set ℝ} {L : ℝ → ℝ} {μ : ℝ}
    (hL : ConcaveOn ℝ I L) (hF : ∀ᵐ x ∂μF, x ∈ I) (hG : ∀ᵐ x ∂μG, x ∈ I)
    (hidF : Integrable id μF) (hidG : Integrable id μG)
    (hmeanF : ∫ x, x ∂μF = μ) (hmeanG : ∫ x, x ∂μG = μ)
    (hC : ConditionCSharp μF μG μ) :
    MeasureTheory.erealIntegral μF (fun x => (L x : EReal)) ≤
      MeasureTheory.erealIntegral μG (fun x => (L x : EReal)) := by
  by_cases hμ_int : μ ∈ interior I
  · obtain ⟨c, hc, _⟩ := lintegral_gap_le_of_conditionCSharp hL hμ_int hF hG hC
    let A : ℝ → ℝ := fun x => L μ + c * (x - μ)
    have hAF : Integrable A μF :=
      (integrable_const (L μ)).add ((hidF.sub (integrable_const μ)).const_mul c)
    have hpos_F : ∫⁻ x, ENNReal.ofReal (L x) ∂μF < ⊤ := by
      have hle : ∫⁻ x, ENNReal.ofReal (L x) ∂μF ≤ ∫⁻ x, ENNReal.ofReal (A x) ∂μF := by
        refine lintegral_mono_ae ?_
        filter_upwards [hF] with x hx
        exact ENNReal.ofReal_le_ofReal (hc x hx)
      have hA_top : ∫⁻ x, ENNReal.ofReal (A x) ∂μF < ⊤ := by
        refine lt_of_le_of_lt (lintegral_mono fun x => ?_) hAF.hasFiniteIntegral
        rw [Real.eNorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal (le_abs_self _)
      exact lt_of_le_of_lt hle hA_top
    by_cases hneg_F : ∫⁻ x, ENNReal.ofReal (-L x) ∂μF < ⊤
    · have hLF : Integrable L μF := by
        refine ⟨aestronglyMeasurable_of_concaveOn hL hF, ?_⟩
        have hle : ∫⁻ x, ‖L x‖ₑ ∂μF ≤
            (∫⁻ x, ENNReal.ofReal (L x) ∂μF) + (∫⁻ x, ENNReal.ofReal (-L x) ∂μF) := by
          have hadd := lintegral_add_left'
            (ENNReal.measurable_ofReal.comp_aemeasurable
              (aestronglyMeasurable_of_concaveOn hL hF).aemeasurable)
            (fun x => ENNReal.ofReal (-L x))
          simp only [Function.comp_apply] at hadd
          rw [← hadd]
          refine lintegral_mono fun x => ?_
          rw [Real.eNorm_eq_ofReal_abs]
          rcases le_total 0 (L x) with hx | hx
          · rw [abs_of_nonneg hx, ENNReal.ofReal_of_nonpos (neg_nonpos.mpr hx), add_zero]
          · rw [abs_of_nonpos hx, ENNReal.ofReal_of_nonpos hx, zero_add]
        exact lt_of_le_of_lt hle (ENNReal.add_lt_top.mpr ⟨hpos_F, hneg_F⟩)
      obtain ⟨hLG, hle⟩ :=
        spiegelman_theorem_of_integrable_left hL hF hG hidF hidG hmeanF hmeanG hC hLF
      rw [MeasureTheory.erealIntegral_coe_eq_integral hLF,
        MeasureTheory.erealIntegral_coe_eq_integral hLG]
      exact EReal.coe_le_coe_iff.mpr hle
    · have htop : ∫⁻ x, ENNReal.ofReal (-L x) ∂μF = ⊤ :=
        top_le_iff.mp (not_lt.mp hneg_F)
      have hbot : MeasureTheory.erealIntegral μF (fun x => (L x : EReal)) = ⊥ := by
        rw [MeasureTheory.erealIntegral_def]
        have hp_eq : ∫⁻ x, ((L x : EReal)).toENNReal ∂μF = ∫⁻ x, ENNReal.ofReal (L x) ∂μF :=
          lintegral_congr fun x => by simp
        have hn_eq : ∫⁻ x, (-(L x : EReal)).toENNReal ∂μF = ∫⁻ x, ENNReal.ofReal (-L x) ∂μF :=
          lintegral_congr fun x => by rw [← EReal.coe_neg]; simp
        rw [hp_eq, hn_eq, htop, EReal.coe_ennreal_top]
        generalize hp : ∫⁻ x, ENNReal.ofReal (L x) ∂μF = p at hpos_F ⊢
        cases p with
        | top => simp at hpos_F
        | coe r => simp
      rw [hbot]
      exact bot_le
  · have hnotF : (∫ x, x ∂μF) ∉ interior I := hmeanF ▸ hμ_int
    have hnotG : (∫ x, x ∂μG) ∉ interior I := hmeanG ▸ hμ_int
    have haeF := ae_eq_const_of_convex_notMem_interior hL.1 hF hidF hnotF
    have haeG := ae_eq_const_of_convex_notMem_interior hL.1 hG hidG hnotG
    rw [hmeanF] at haeF
    rw [hmeanG] at haeG
    have hLF_ae : L =ᵐ[μF] fun _ => L μ := haeF.mono fun x hx => by simp [hx]
    have hLG_ae : L =ᵐ[μG] fun _ => L μ := haeG.mono fun x hx => by simp [hx]
    have hLF : Integrable L μF := (integrable_const (L μ)).congr hLF_ae.symm
    have hLG : Integrable L μG := (integrable_const (L μ)).congr hLG_ae.symm
    rw [MeasureTheory.erealIntegral_coe_eq_integral hLF,
      MeasureTheory.erealIntegral_coe_eq_integral hLG,
      integral_congr_ae hLF_ae, integral_congr_ae hLG_ae]
    simp

/-- **Spiegelman's Theorem** (`main.tex:33-45`): for Borel probability measures `μF, μG` on `ℝ`
with equal finite means `μ`, satisfying `ConditionC μF μG μ`, and any concave function `L` on an
open interval `I` containing the supports of `μF` and `μG`,
`∫ L(X) dF(X) ≤ ∫ L(X) dG(X)`. -/
theorem spiegelman_theorem {μF μG : Measure ℝ}
    [IsProbabilityMeasure μF] [IsProbabilityMeasure μG] {I : Set ℝ} {L : ℝ → ℝ} {μ : ℝ}
    (hidF : Integrable id μF) (hidG : Integrable id μG)
    (hmeanF : ∫ x, x ∂μF = μ) (hmeanG : ∫ x, x ∂μG = μ)
    (hC : ConditionC μF μG μ)
    (hI_open : IsOpen I) (hL : ConcaveOn ℝ I L)
    (hsuppF : μF.support ⊆ I) (hsuppG : μG.support ⊆ I)
    (hLF : Integrable L μF) :
    ∫ x, L x ∂μF ≤ ∫ x, L x ∂μG := by
  have hF : ∀ᵐ x ∂μF, x ∈ I := (ae_iff.mpr μF.measure_compl_support).mono fun _ hx => hsuppF hx
  have hG : ∀ᵐ x ∂μG, x ∈ I := (ae_iff.mpr μG.measure_compl_support).mono fun _ hx => hsuppG hx
  have hμ_int : μ ∈ interior I := by
    by_cases h : μ ∈ interior I
    · exact h
    · have haeF := ae_eq_const_of_convex_notMem_interior hL.1 hF hidF (hmeanF ▸ h)
      obtain ⟨x, hxI, hxeq⟩ := (hF.and haeF).exists
      rw [hmeanF] at hxeq
      dsimp only at hxeq
      rw [hI_open.interior_eq, ← hxeq]
      exact hxI
  exact (spiegelman_theorem_of_mem_interior hL hF hG hidF hidG hmeanF hmeanG hC.to_sharp
    hμ_int hLF).2

/-- Extension of Spiegelman's Theorem to **any interval** (arbitrary convex set `I : Set ℝ`,
possibly closed or half-open with boundary discontinuities), formalizing the comment at
`main.tex:148`. -/
theorem spiegelman_theorem_any_interval {μF μG : Measure ℝ}
    [IsProbabilityMeasure μF] [IsProbabilityMeasure μG] {I : Set ℝ} {L : ℝ → ℝ} {μ : ℝ}
    (hidF : Integrable id μF) (hidG : Integrable id μG)
    (hmeanF : ∫ x, x ∂μF = μ) (hmeanG : ∫ x, x ∂μG = μ)
    (hC : ConditionCSharp μF μG μ)
    (hL : ConcaveOn ℝ I L)
    (hsuppF : μF.support ⊆ I) (hsuppG : μG.support ⊆ I)
    (hLF : Integrable L μF) :
    ∫ x, L x ∂μF ≤ ∫ x, L x ∂μG :=
  (spiegelman_theorem_of_integrable_left hL
    ((ae_iff.mpr μF.measure_compl_support).mono fun _ hx => hsuppF hx)
    ((ae_iff.mpr μG.measure_compl_support).mono fun _ hx => hsuppG hx)
    hidF hidG hmeanF hmeanG hC hLF).2

/-- `StieltjesFunction ℝ` version of Spiegelman's Theorem (`main.tex:33-45`): for distribution
functions `F, G : StieltjesFunction ℝ` tending to `0` at `-∞` and `1` at `+∞` with equal finite
means `μ` and satisfying `ConditionCFun F G μ`, `∫ L(X) dF.measure(X) ≤ ∫ L(X) dG.measure(X)`. -/
theorem spiegelman_theorem_stieltjes {F G : StieltjesFunction ℝ}
    (hF0 : Tendsto F atBot (𝓝 0)) (hF1 : Tendsto F atTop (𝓝 1))
    (hG0 : Tendsto G atBot (𝓝 0)) (hG1 : Tendsto G atTop (𝓝 1))
    {I : Set ℝ} {L : ℝ → ℝ} {μ : ℝ}
    (hidF : Integrable id F.measure) (hidG : Integrable id G.measure)
    (hmeanF : ∫ x, x ∂F.measure = μ) (hmeanG : ∫ x, x ∂G.measure = μ)
    (hC : ConditionCFun F G μ)
    (hI_open : IsOpen I) (hL : ConcaveOn ℝ I L)
    (hsuppF : F.measure.support ⊆ I) (hsuppG : G.measure.support ⊆ I)
    (hLF : Integrable L F.measure) :
    ∫ x, L x ∂F.measure ≤ ∫ x, L x ∂G.measure := by
  have hPF : IsProbabilityMeasure F.measure :=
    ⟨by simp [StieltjesFunction.measure_univ _ hF0 hF1]⟩
  have hPG : IsProbabilityMeasure G.measure :=
    ⟨by simp [StieltjesFunction.measure_univ _ hG0 hG1]⟩
  have hC_meas : ConditionC F.measure G.measure μ := by
    rw [conditionC_iff]
    have hFcdf : (ProbabilityTheory.cdf F.measure : ℝ → ℝ) = (F : ℝ → ℝ) :=
      congrArg (fun (f : StieltjesFunction ℝ) => (f : ℝ → ℝ))
        (ProbabilityTheory.cdf_measure_stieltjesFunction F hF0 hF1)
    have hGcdf : (ProbabilityTheory.cdf G.measure : ℝ → ℝ) = (G : ℝ → ℝ) :=
      congrArg (fun (f : StieltjesFunction ℝ) => (f : ℝ → ℝ))
        (ProbabilityTheory.cdf_measure_stieltjesFunction G hG0 hG1)
    rw [hFcdf, hGcdf]
    exact hC
  exact spiegelman_theorem hidF hidG hmeanF hmeanG hC_meas hI_open hL hsuppF hsuppG hLF

end MainTheorems

/-! ### Reduction to Jensen's inequality and Dirac endpoint remark -/

section JensenReduction

/-- Every Borel measure `μF` on `ℝ` satisfies `ConditionCSharp μF (Measure.dirac μ) μ` against the
point mass at `μ`. -/
lemma conditionCSharp_dirac {μF : Measure ℝ} (μ : ℝ) :
    ConditionCSharp μF (Measure.dirac μ) μ := by
  rw [conditionCSharp_iff]
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · have hG : ProbabilityTheory.cdf (Measure.dirac μ) x = 0 := by
      have h0 : (Measure.dirac μ) (Iic x) = 0 := by
        rw [Measure.dirac_apply' _ measurableSet_Iic,
          indicator_of_notMem (fun h => not_le_of_gt hx h)]
      rw [ProbabilityTheory.cdf_eq_real, measureReal_def, h0, ENNReal.toReal_zero]
    rw [hG]
    exact ProbabilityTheory.cdf_nonneg μF x
  · have hG : ProbabilityTheory.cdf (Measure.dirac μ) x = 1 := by
      have h1 : (Measure.dirac μ) (Iic x) = 1 := by
        rw [Measure.dirac_apply' _ measurableSet_Iic, indicator_of_mem hx]
        rfl
      rw [ProbabilityTheory.cdf_eq_real, measureReal_def, h1, ENNReal.toReal_one]
    rw [hG]
    exact ProbabilityTheory.cdf_le_one μF x

/-- **Reduction to Jensen's inequality** (`main.tex:47`): when `G` concentrates all its mass at
`μ` (`μG = Measure.dirac μ`), `spiegelman_theorem_of_integrable_left` yields Jensen's inequality
`∫ x, L x ∂μF ≤ L μ` for any concave function `L` on a convex set `I` containing `μF` a.e. -/
theorem jensen_of_spiegelman {μF : Measure ℝ} [IsProbabilityMeasure μF]
    {I : Set ℝ} {L : ℝ → ℝ} {μ : ℝ}
    (hidF : Integrable id μF) (hmeanF : ∫ x, x ∂μF = μ)
    (hL : ConcaveOn ℝ I L) (hF : ∀ᵐ x ∂μF, x ∈ I)
    (hμ_mem : μ ∈ I) (hLF : Integrable L μF) :
    ∫ x, L x ∂μF ≤ L μ := by
  have hG : ∀ᵐ x ∂Measure.dirac μ, x ∈ I :=
    (ae_dirac_iff (measurableSet_convex hL.1)).mpr hμ_mem
  have hidG : Integrable id (Measure.dirac μ) := integrable_dirac (by simp)
  have hmeanG : ∫ x, x ∂Measure.dirac μ = μ := integral_dirac (fun x : ℝ => x) μ
  have hle := (spiegelman_theorem_of_integrable_left hL hF hG hidF hidG hmeanF hmeanG
    (conditionCSharp_dirac μ) hLF).2
  simpa using hle

/-- Discrepancy witness for the literal endpoint `X ≤ μ` of `ConditionC` in the Dirac-mass remark
(`main.tex:47`): `μF = (1/2) δ_{-1} + (1/2) δ_1` and `μG = δ_0` both have mean `0` and satisfy
`ConditionCSharp μF μG 0` (and Jensen's inequality), yet literal `ConditionC μF μG 0` fails at
`x = 0` since `cdf μF 0 = 1/2 < 1 = cdf μG 0`. -/
theorem dirac_conditionC_counterexample :
    ∃ μF μG : Measure ℝ, IsProbabilityMeasure μF ∧ IsProbabilityMeasure μG ∧
      Integrable id μF ∧ Integrable id μG ∧ (∫ x, x ∂μF = 0) ∧ (∫ x, x ∂μG = 0) ∧
      ConditionCSharp μF μG 0 ∧ ¬ ConditionC μF μG 0 := by
  let μF : Measure ℝ := (1 / 2 : ℝ≥0∞) • Measure.dirac (-1) + (1 / 2 : ℝ≥0∞) • Measure.dirac 1
  let μG : Measure ℝ := Measure.dirac 0
  have hPF : IsProbabilityMeasure μF := by
    refine ⟨?_⟩
    simp only [μF, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one, one_div]
    exact ENNReal.inv_two_add_inv_two
  have hPG : IsProbabilityMeasure μG := inferInstance
  have hidF : Integrable id μF := by
    refine Integrable.add_measure ?_ ?_ <;>
      exact (integrable_dirac (by simp)).smul_measure (by norm_num)
  have hidG : Integrable id μG := integrable_dirac (by simp)
  have hmeanF : ∫ x, x ∂μF = 0 := by
    simp only [μF]
    rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure (by norm_num))
      ((integrable_dirac (by simp)).smul_measure (by norm_num)),
      integral_smul_measure, integral_smul_measure,
      integral_dirac (fun x : ℝ => x) (-1), integral_dirac (fun x : ℝ => x) 1]
    simp [ENNReal.toReal_inv]
  have hmeanG : ∫ x, x ∂μG = 0 := integral_dirac (fun x : ℝ => x) 0
  have hC_sharp : ConditionCSharp μF μG 0 := conditionCSharp_dirac 0
  have hnotC : ¬ ConditionC μF μG 0 := by
    intro hC
    have hle : ProbabilityTheory.cdf μG 0 ≤ ProbabilityTheory.cdf μF 0 := hC.1 0 le_rfl
    have hG0 : ProbabilityTheory.cdf μG 0 = 1 := by
      have h1 : μG (Iic 0) = 1 := by simp [μG]
      rw [ProbabilityTheory.cdf_eq_real, measureReal_def, h1, ENNReal.toReal_one]
    have hF0 : ProbabilityTheory.cdf μF 0 = 1 / 2 := by
      have hm : μF (Iic 0) = 1 / 2 := by
        simp only [μF, add_apply, smul_apply, smul_eq_mul]
        have h1 : Measure.dirac (-1 : ℝ) (Iic 0) = 1 := by
          rw [Measure.dirac_apply' _ measurableSet_Iic, indicator_of_mem (by norm_num)]
          rfl
        have h2 : Measure.dirac (1 : ℝ) (Iic 0) = 0 := by
          rw [Measure.dirac_apply' _ measurableSet_Iic, indicator_of_notMem (by norm_num)]
        rw [h1, h2, mul_one, mul_zero, add_zero]
      rw [ProbabilityTheory.cdf_eq_real, measureReal_def, hm, ENNReal.toReal_div,
        ENNReal.toReal_one, ENNReal.toReal_ofNat]
    linarith
  exact ⟨μF, μG, hPF, hPG, hidF, hidG, hmeanF, hmeanG, hC_sharp, hnotC⟩

end JensenReduction

end Papers.spiegelman_univariate_extension_jensens_inequality_1980

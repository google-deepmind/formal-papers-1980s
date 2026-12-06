module

public import Papers.spiegelman_univariate_inequality_medians_1982.Medians
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

namespace Papers.spiegelman_univariate_inequality_medians_1982

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal

/-!
# Partial Converse of Spiegelman's Inequality, Test-Function Counterexample, and Conjecture

Formalizes the class `Ψ` of indicator-complement test functions (`main.tex:43`), Condition `(3)`
(`main.tex:65-68`), the Partial Converse Theorem (`main.tex:64-70`) together with its
random-variable formulation, a discrete counterexample showing that Spiegelman's specific test
functions `ψ₁, ψ₂` (`main.tex:130-145`) can fail when the median is unique (`a = b`), an
unconditional joint-hypothesis non-vacuity witness, and Jackson's `L^p`-quantile conjecture
(`main.tex:151`) as an explicit `Prop` predicate.
-/

section Definitions

/-- A subset `I : Set ℝ` is a bounded interval if it is bounded and order-connected
(`main.tex:43`). -/
def IsBoundedInterval (I : Set ℝ) : Prop :=
  Bornology.IsBounded I ∧ Set.OrdConnected I

/-- The class-`Ψ` test function `ψ = 1 - χ_I` associated to a subset `I : Set ℝ`
(`main.tex:43`). -/
noncomputable def psiOfInterval (I : Set ℝ) (z : ℝ) : ℝ := by
  classical exact if z ∈ I then 0 else 1

/-- Stochastic dominance: `μ` is stochastically larger than `ν` if `μ (t, ∞) ≥ ν (t, ∞)` for
all `t : ℝ` (`main.tex:70`). -/
def HasStochDom (μ ν : Measure ℝ) : Prop :=
  ∀ t : ℝ, ν.real (Set.Ioi t) ≤ μ.real (Set.Ioi t)

/-- Spiegelman's Condition `(3)` (`main.tex:65-68`): for some `p`-median `M` of `μ` (`p ∈ [0, 1]`),
either the right limit `ψ(M+)` or the left limit `ψ(M-)` equals `0`. -/
def SatisfiesCond3 (μ : Measure ℝ) (ψ : ℝ → ℝ) : Prop :=
  ∃ p ∈ Set.Icc (0 : ℝ) 1,
    Tendsto ψ (𝓝[>] (pMedian μ p)) (𝓝 0) ∨ Tendsto ψ (𝓝[<] (pMedian μ p)) (𝓝 0)

/-- Characterization of `IsBoundedInterval`. -/
lemma isBoundedInterval_iff (I : Set ℝ) :
    IsBoundedInterval I ↔ Bornology.IsBounded I ∧ Set.OrdConnected I :=
  Iff.rfl

/-- Evaluation of `psiOfInterval I` inside `I`. -/
lemma psiOfInterval_of_mem {I : Set ℝ} {z : ℝ} (hz : z ∈ I) :
    psiOfInterval I z = 0 := by
  classical simp [psiOfInterval, hz]

/-- Evaluation of `psiOfInterval I` outside `I`. -/
lemma psiOfInterval_of_notMem {I : Set ℝ} {z : ℝ} (hz : z ∉ I) :
    psiOfInterval I z = 1 := by
  classical simp [psiOfInterval, hz]

/-- Characterization of stochastic dominance `HasStochDom`. -/
lemma hasStochDom_iff (μ ν : Measure ℝ) :
    HasStochDom μ ν ↔ ∀ t : ℝ, ν.real (Set.Ioi t) ≤ μ.real (Set.Ioi t) :=
  Iff.rfl

/-- Reflexivity of stochastic dominance. -/
lemma HasStochDom.refl (μ : Measure ℝ) : HasStochDom μ μ :=
  fun _ => le_rfl

/-- Characterization of Spiegelman's Condition `(3)`. -/
lemma satisfiesCond3_iff (μ : Measure ℝ) (ψ : ℝ → ℝ) :
    SatisfiesCond3 μ ψ ↔
      ∃ p ∈ Set.Icc (0 : ℝ) 1,
        Tendsto ψ (𝓝[>] (pMedian μ p)) (𝓝 0) ∨ Tendsto ψ (𝓝[<] (pMedian μ p)) (𝓝 0) :=
  Iff.rfl

end Definitions

section Helpers

private lemma measurable_psiOfInterval {I : Set ℝ} (hI : Set.OrdConnected I) :
    Measurable (psiOfInterval I) := by
  classical
  have h_eq : psiOfInterval I = fun z => if z ∈ I then (0 : ℝ) else 1 := by
    ext z
    simp [psiOfInterval]
  rw [h_eq]
  exact Measurable.ite hI.measurableSet measurable_const measurable_const

private lemma measureReal_le_of_stochDom_psiOfInterval {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {I : Set ℝ} (hI : Set.OrdConnected I)
    (hdom : HasStochDom (μ.map (psiOfInterval I)) (ν.map (psiOfInterval I))) :
    μ.real I ≤ ν.real I := by
  have hmeas : Measurable (psiOfInterval I) := measurable_psiOfInterval hI
  have hpre : psiOfInterval I ⁻¹' Set.Ioi (1 / 2 : ℝ) = Iᶜ := by
    ext z
    classical
    simp only [psiOfInterval, Set.mem_preimage, Set.mem_Ioi, Set.mem_compl_iff]
    split_ifs with hz
    · constructor
      · intro h; norm_num at h
      · intro h; exact absurd hz h
    · constructor
      · intro _; exact hz
      · intro _; norm_num
  have h_eq : ∀ (ρ : Measure ℝ) [IsProbabilityMeasure ρ],
      (ρ.map (psiOfInterval I)).real (Set.Ioi (1 / 2 : ℝ)) = 1 - ρ.real I := by
    intro ρ _
    rw [measureReal_def, Measure.map_apply hmeas measurableSet_Ioi, hpre]
    have hprob := measureReal_compl (μ := ρ) hI.measurableSet
    have huniv : ρ.real Set.univ = 1 := probReal_univ
    rw [huniv] at hprob
    rw [← measureReal_def]
    linarith
  have h12 := hdom (1 / 2 : ℝ)
  rw [h_eq μ, h_eq ν] at h12
  linarith

private lemma isBoundedInterval_Icc {u v : ℝ} : IsBoundedInterval (Set.Icc u v) :=
  ⟨Metric.isBounded_Icc u v, Set.ordConnected_Icc⟩

private lemma isBoundedInterval_Ioc {u v : ℝ} : IsBoundedInterval (Set.Ioc u v) :=
  ⟨Metric.isBounded_Ioc u v, Set.ordConnected_Ioc⟩

private lemma satisfiesCond3_of_nhds_nhdsWithin_Ioo {μ : Measure ℝ}
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) {I : Set ℝ} {u v : ℝ}
    (hI : Set.Ioo u v ⊆ I) (hu : u < pMedian μ p) (hv : pMedian μ p < v) :
    SatisfiesCond3 μ (psiOfInterval I) := by
  refine ⟨p, hp, Or.inl ?_⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds ⟨hu, hv⟩)] with z hz
  classical
  simp [psiOfInterval, hI hz]

private lemma satisfiesCond3_of_Ioo_right {μ : Measure ℝ}
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) {I : Set ℝ} {v : ℝ}
    (hI : Set.Ioo (pMedian μ p) v ⊆ I) (hv : pMedian μ p < v) :
    SatisfiesCond3 μ (psiOfInterval I) := by
  refine ⟨p, hp, Or.inl ?_⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT_of_mem ⟨le_rfl, hv⟩] with z hz
  classical
  simp [psiOfInterval, hI hz]

private lemma satisfiesCond3_of_Ioo_left {μ : Measure ℝ}
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) {I : Set ℝ} {u : ℝ}
    (hI : Set.Ioo u (pMedian μ p) ⊆ I) (hu : u < pMedian μ p) :
    SatisfiesCond3 μ (psiOfInterval I) := by
  refine ⟨p, hp, Or.inr ?_⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT_of_mem ⟨hu, le_rfl⟩] with z hz
  classical
  simp [psiOfInterval, hI hz]

private lemma measureReal_Icc_eq_cdf_sub {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {u v : ℝ} (huv : u ≤ v) :
    μ.real (Set.Icc u v) = cdf μ v - μ.real (Set.Iio u) := by
  have hsub : Set.Iio u ⊆ Set.Iic v := Set.Iio_subset_Iic huv
  have hdiff : Set.Iic v \ Set.Iio u = Set.Icc u v := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_Iic, Set.mem_Iio, not_lt, Set.mem_Icc]
    exact and_comm
  have hmeas := measureReal_sdiff hsub measurableSet_Iio (measure_ne_top μ _)
  rw [hdiff, measureReal_Iic_eq_cdf] at hmeas
  exact hmeas

private lemma measureReal_Icc_eq_Ici_sub {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {u v : ℝ} (huv : u ≤ v) :
    μ.real (Set.Icc u v) = μ.real (Set.Ici u) - μ.real (Set.Ioi v) := by
  have hsub : Set.Ioi v ⊆ Set.Ici u := Set.Ioi_subset_Ici huv
  have hdiff : Set.Ici u \ Set.Ioi v = Set.Icc u v := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_Ici, Set.mem_Ioi, not_lt, Set.mem_Icc]
  have hmeas := measureReal_sdiff hsub measurableSet_Ioi (measure_ne_top μ _)
  rw [hdiff] at hmeas
  exact hmeas

private lemma tendsto_measureReal_Ioi_atTop (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Tendsto (fun K : ℝ => μ.real (Set.Ioi K)) atTop (𝓝 0) := by
  simp_rw [Measure.measureReal_Ioi_eq_one_sub_cdf]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_cdf_atTop μ)

private lemma exists_large_measureReal_Iio_lt (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {ε : ℝ} (hε : 0 < ε) (M : ℝ) :
    ∃ K : ℝ, M < K ∧ μ.real (Set.Iio (-K)) < ε := by
  have hev := (tendsto_cdf_atBot μ).eventually (Iio_mem_nhds hε)
  rcases eventually_atBot.mp hev with ⟨y, hy⟩
  refine ⟨max (M + 1) (-y + 1), by linarith [le_max_left (M + 1) (-y + 1)], ?_⟩
  have hle_y : -max (M + 1) (-y + 1) ≤ y := by linarith [le_max_right (M + 1) (-y + 1)]
  have hle_cdf : μ.real (Set.Iio (-max (M + 1) (-y + 1))) ≤ cdf μ (-max (M + 1) (-y + 1)) := by
    rw [← measureReal_Iic_eq_cdf]
    exact measureReal_mono Set.Iio_subset_Iic_self (measure_ne_top μ _)
  exact hle_cdf.trans_lt (hy _ hle_y)

end Helpers

section ConverseTheorems

/-- **Partial Converse of Spiegelman's Inequality (`main.tex:64-70`)**:
Suppose `μ` and `ν` are probability measures on `ℝ` such that:
1. For every bounded interval `I` whose indicator complement `ψ = 1 - χ_I` satisfies Condition `(3)`
   for `μ`, `ψ(X)` stochastically dominates `ψ(Y)`.
2. For every monotonic function `φ : ℝ → ℝ` (`Monotone` or `Antitone`), the direct inequality `(2)`
   holds for all `p ∈ [0, 1]`.

Then `μ` and `ν` share the same median interval (`lowerMedian μ = lowerMedian ν` and
`upperMedian μ = upperMedian ν`) and satisfy Spiegelman's tail conditions `(1a)` and `(1b)`. -/
theorem partial_converse {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hdom : ∀ I : Set ℝ, IsBoundedInterval I →
      SatisfiesCond3 μ (psiOfInterval I) →
      HasStochDom (μ.map (psiOfInterval I)) (ν.map (psiOfInterval I)))
    (hmono : ∀ φ : ℝ → ℝ, (Monotone φ ∨ Antitone φ) →
      ∀ p ∈ Set.Icc (0 : ℝ) 1, ∃ q ∈ Set.Icc (0 : ℝ) 1,
        pMedian (ν.map φ) p ≤ pMedian (μ.map φ) q) :
    lowerMedian μ = lowerMedian ν ∧
    upperMedian μ = upperMedian ν ∧
    (∀ t ≤ lowerMedian μ, cdf ν t ≤ cdf μ t) ∧
    (∀ t ≥ upperMedian μ, cdf μ t ≤ cdf ν t) := by
  have hb_le : upperMedian ν ≤ upperMedian μ := by
    rcases hmono id (Or.inl monotone_id) 0 ⟨le_rfl, zero_le_one⟩ with ⟨q, hq, hle⟩
    rw [Measure.map_id, Measure.map_id, pMedian_zero] at hle
    exact hle.trans (by rw [← pMedian_zero μ]; exact pMedian_antitone hq.1)
  have ha_ge : lowerMedian μ ≤ lowerMedian ν := by
    rcases hmono Neg.neg (Or.inr fun _ _ h => neg_le_neg h) 0 ⟨le_rfl, zero_le_one⟩ with
      ⟨q, hq, hle⟩
    rw [pMedian_map_neg, pMedian_map_neg] at hle
    simp only [sub_zero, pMedian_one] at hle
    have hle_low : lowerMedian μ ≤ pMedian μ (1 - q) :=
      (pMedian_mem_Icc ⟨sub_nonneg.mpr hq.2, sub_le_self 1 hq.1⟩).1
    linarith
  have ha_eq : lowerMedian μ = lowerMedian ν := by
    by_contra hne
    have hlt : lowerMedian μ < lowerMedian ν := lt_of_le_of_ne ha_ge hne
    rcases exists_between hlt with ⟨t, ht1, ht2⟩
    have hc_μ : (1 / 2 : ℝ) ≤ cdf μ t := (lowerMedian_le_iff μ t).mp ht1.le
    have hc_ν : cdf ν t < (1 / 2 : ℝ) := (lt_lowerMedian_iff ν t).mp ht2
    have hε : 0 < (1 / 2 : ℝ) - cdf ν t := sub_pos.mpr hc_ν
    rcases exists_large_measureReal_Iio_lt μ hε (max (-lowerMedian μ) (-t)) with
      ⟨K, hK_gt, hK_lt⟩
    have hKa : -K < lowerMedian μ := by linarith [le_max_left (-lowerMedian μ) (-t)]
    have hKt : -K ≤ t := by linarith [le_max_right (-lowerMedian μ) (-t)]
    let I : Set ℝ := Set.Icc (-K) t
    have hI_cond3 : SatisfiesCond3 μ (psiOfInterval I) := by
      refine satisfiesCond3_of_nhds_nhdsWithin_Ioo ⟨zero_le_one, le_rfl⟩ (u := -K) (v := t)
        Set.Ioo_subset_Icc_self ?_ ?_
      · rwa [pMedian_one]
      · rwa [pMedian_one]
    have hI_le : μ.real I ≤ ν.real I :=
      measureReal_le_of_stochDom_psiOfInterval Set.ordConnected_Icc
        (hdom I isBoundedInterval_Icc hI_cond3)
    rw [measureReal_Icc_eq_cdf_sub hKt, measureReal_Icc_eq_cdf_sub hKt] at hI_le
    have hν_nonneg : 0 ≤ ν.real (Set.Iio (-K)) := measureReal_nonneg
    linarith
  have hb_eq : upperMedian ν = upperMedian μ := by
    by_contra hne
    have hlt : upperMedian ν < upperMedian μ := lt_of_le_of_ne hb_le hne
    rcases exists_between hlt with ⟨t, ht1, ht2⟩
    have hc_μ : (1 / 2 : ℝ) ≤ μ.real (Set.Ici t) := (le_upperMedian_iff (μ := μ) t).mp ht2.le
    have hc_ν : ν.real (Set.Ici t) < (1 / 2 : ℝ) := (upperMedian_lt_iff (μ := ν) t).mp ht1
    have hε : 0 < (1 / 2 : ℝ) - ν.real (Set.Ici t) := sub_pos.mpr hc_ν
    have hev := (tendsto_measureReal_Ioi_atTop μ).eventually (Iio_mem_nhds hε)
    rcases eventually_atTop.mp hev with ⟨K₀, hK₀⟩
    set K := max (max K₀ (upperMedian μ + 1)) (t + 1)
    have hK_lt : μ.real (Set.Ioi K) < (1 / 2 : ℝ) - ν.real (Set.Ici t) :=
      hK₀ K (le_trans (le_max_left K₀ _) (le_max_left _ _))
    have hbK : upperMedian μ < K := by
      linarith [le_max_right K₀ (upperMedian μ + 1),
        le_max_left (max K₀ (upperMedian μ + 1)) (t + 1)]
    have htK : t ≤ K := by linarith [le_max_right (max K₀ (upperMedian μ + 1)) (t + 1)]
    let I : Set ℝ := Set.Icc t K
    have hI_cond3 : SatisfiesCond3 μ (psiOfInterval I) := by
      refine satisfiesCond3_of_nhds_nhdsWithin_Ioo ⟨le_rfl, zero_le_one⟩ (u := t) (v := K)
        Set.Ioo_subset_Icc_self ?_ ?_
      · rwa [pMedian_zero]
      · rwa [pMedian_zero]
    have hI_le : μ.real I ≤ ν.real I :=
      measureReal_le_of_stochDom_psiOfInterval Set.ordConnected_Icc
        (hdom I isBoundedInterval_Icc hI_cond3)
    rw [measureReal_Icc_eq_Ici_sub htK, measureReal_Icc_eq_Ici_sub htK] at hI_le
    have hν_nonneg : 0 ≤ ν.real (Set.Ioi K) := measureReal_nonneg
    linarith
  have h1a : ∀ t ≤ lowerMedian μ, cdf ν t ≤ cdf μ t := by
    intro t ht
    have hIoc_le : ∀ K : ℝ, upperMedian μ < K → t ≤ upperMedian μ →
        SatisfiesCond3 μ (psiOfInterval (Set.Ioc t K)) →
        cdf μ K - cdf μ t ≤ cdf ν K - cdf ν t := by
      intro K hK ht_le hcond
      have htK : t ≤ K := ht_le.trans hK.le
      have h_le : μ.real (Set.Ioc t K) ≤ ν.real (Set.Ioc t K) :=
        measureReal_le_of_stochDom_psiOfInterval Set.ordConnected_Ioc
          (hdom (Set.Ioc t K) isBoundedInterval_Ioc hcond)
      rwa [Measure.measureReal_Ioc_eq_cdf_sub _ htK,
        Measure.measureReal_Ioc_eq_cdf_sub _ htK] at h_le
    have h_diff_tend : ∀ t₀ : ℝ,
        (∀ᶠ K in atTop, cdf μ K - cdf μ t₀ ≤ cdf ν K - cdf ν t₀) →
        cdf ν t₀ ≤ cdf μ t₀ := by
      intro t₀ hev
      have htend_μ : Tendsto (fun K => cdf μ K - cdf μ t₀) atTop (𝓝 (1 - cdf μ t₀)) :=
        (tendsto_cdf_atTop μ).sub tendsto_const_nhds
      have htend_ν : Tendsto (fun K => cdf ν K - cdf ν t₀) atTop (𝓝 (1 - cdf ν t₀)) :=
        (tendsto_cdf_atTop ν).sub tendsto_const_nhds
      have hlim := le_of_tendsto_of_tendsto htend_μ htend_ν hev
      linarith
    rcases lt_or_eq_of_le ht with hlt | rfl
    · refine h_diff_tend t (eventually_atTop.mpr ⟨upperMedian μ + 1, fun K hK => ?_⟩)
      have hK_gt : upperMedian μ < K := by linarith
      have ht_le : t ≤ upperMedian μ := hlt.le.trans lowerMedian_le_upperMedian
      refine hIoc_le K hK_gt ht_le ?_
      refine satisfiesCond3_of_Ioo_left ⟨le_rfl, zero_le_one⟩ (u := t) (I := Set.Ioc t K) ?_ ?_
      · intro x hx
        rw [pMedian_zero] at hx
        exact ⟨hx.1, hx.2.le.trans hK_gt.le⟩
      · rw [pMedian_zero]
        exact hlt.trans_le lowerMedian_le_upperMedian
    · rcases eq_or_lt_of_le (lowerMedian_le_upperMedian (μ := μ)) with heq | hlt_ab
      · refine h_diff_tend (lowerMedian μ)
          (eventually_atTop.mpr ⟨upperMedian μ + 1, fun K hK => ?_⟩)
        have hK_gt : upperMedian μ < K := by linarith
        refine hIoc_le K hK_gt (le_of_eq heq) ?_
        refine satisfiesCond3_of_Ioo_right ⟨le_rfl, zero_le_one⟩
          (v := K) (I := Set.Ioc (lowerMedian μ) K) ?_ ?_
        · intro x hx
          rw [pMedian_zero, ← heq] at hx
          exact ⟨hx.1, hx.2.le⟩
        · rw [pMedian_zero]
          exact hK_gt
      · have hc1 : cdf μ (lowerMedian μ) = 1 / 2 :=
          cdf_eq_half_on_Ico isMedian_iff_mem_Icc ⟨le_rfl, hlt_ab⟩
        have hc2 : cdf ν (lowerMedian μ) = 1 / 2 := by
          rw [ha_eq]
          exact cdf_eq_half_on_Ico isMedian_iff_mem_Icc
            ⟨le_rfl, ha_eq ▸ hb_eq.symm ▸ hlt_ab⟩
        linarith
  have h1b : ∀ t ≥ upperMedian μ, cdf μ t ≤ cdf ν t := by
    have h_gt : ∀ t : ℝ, upperMedian μ < t → cdf μ t ≤ cdf ν t := by
      intro t ht
      have h_sub_le : ∀ K : ℝ, -K < lowerMedian μ →
          cdf μ t - μ.real (Set.Iio (-K)) ≤ cdf ν t - ν.real (Set.Iio (-K)) := by
        intro K hK
        have hKt : -K ≤ t := hK.le.trans (lowerMedian_le_upperMedian.trans ht.le)
        let I : Set ℝ := Set.Icc (-K) t
        have hcond : SatisfiesCond3 μ (psiOfInterval I) := by
          refine satisfiesCond3_of_nhds_nhdsWithin_Ioo ⟨zero_le_one, le_rfl⟩
            (u := -K) (v := t) Set.Ioo_subset_Icc_self ?_ ?_
          · rwa [pMedian_one]
          · rw [pMedian_one]
            exact lowerMedian_le_upperMedian.trans_lt ht
        have h_le : μ.real I ≤ ν.real I :=
          measureReal_le_of_stochDom_psiOfInterval Set.ordConnected_Icc
            (hdom I isBoundedInterval_Icc hcond)
        rwa [measureReal_Icc_eq_cdf_sub hKt, measureReal_Icc_eq_cdf_sub hKt] at h_le
      have htend_Iio : ∀ (ρ : Measure ℝ) [IsProbabilityMeasure ρ],
          Tendsto (fun K : ℝ => ρ.real (Set.Iio (-K))) atTop (𝓝 0) := by
        intro ρ _
        rw [Metric.tendsto_atTop]
        intro ε hε
        have hev := (tendsto_cdf_atBot ρ).eventually (Iio_mem_nhds hε)
        rcases eventually_atBot.mp hev with ⟨y, hy⟩
        refine ⟨-y, fun K hK => ?_⟩
        rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
        have hle_cdf : ρ.real (Set.Iio (-K)) ≤ cdf ρ (-K) := by
          rw [← measureReal_Iic_eq_cdf]
          exact measureReal_mono Set.Iio_subset_Iic_self (measure_ne_top ρ _)
        exact hle_cdf.trans_lt (hy (-K) (by linarith))
      have hev : ∀ᶠ K in atTop,
          cdf μ t - μ.real (Set.Iio (-K)) ≤ cdf ν t - ν.real (Set.Iio (-K)) :=
        eventually_atTop.mpr ⟨-lowerMedian μ + 1, fun K hK => h_sub_le K (by linarith)⟩
      have hlim_μ : Tendsto (fun K => cdf μ t - μ.real (Set.Iio (-K))) atTop (𝓝 (cdf μ t - 0)) :=
        tendsto_const_nhds.sub (htend_Iio μ)
      have hlim_ν : Tendsto (fun K => cdf ν t - ν.real (Set.Iio (-K))) atTop (𝓝 (cdf ν t - 0)) :=
        tendsto_const_nhds.sub (htend_Iio ν)
      have hlim := le_of_tendsto_of_tendsto hlim_μ hlim_ν hev
      linarith
    intro t ht
    rcases lt_or_eq_of_le ht with hlt | rfl
    · exact h_gt t hlt
    · have htend_μ : Tendsto (cdf μ) (𝓝[>] (upperMedian μ)) (𝓝 (cdf μ (upperMedian μ))) :=
        ((cdf μ).right_continuous (upperMedian μ)).mono_left
          (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)
      have htend_ν : Tendsto (cdf ν) (𝓝[>] (upperMedian μ)) (𝓝 (cdf ν (upperMedian μ))) :=
        ((cdf ν).right_continuous (upperMedian μ)).mono_left
          (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)
      have hev : ∀ᶠ s in 𝓝[>] (upperMedian μ), cdf μ s ≤ cdf ν s :=
        eventually_nhdsWithin_of_forall fun s hs => h_gt s hs
      exact le_of_tendsto_of_tendsto htend_μ htend_ν hev
  exact ⟨ha_eq, hb_eq.symm, h1a, h1b⟩

/-- Random-variable formulation of **Spiegelman's Partial Converse (`main.tex:64-70`)** for
`AEMeasurable` random variables `X, Y : Ω → ℝ` on a probability space `(Ω, P)`. -/
theorem partial_converse_rv {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hdom : ∀ I : Set ℝ, IsBoundedInterval I →
      SatisfiesCond3 (P.map X) (psiOfInterval I) →
      HasStochDom (P.map (psiOfInterval I ∘ X)) (P.map (psiOfInterval I ∘ Y)))
    (hmono : ∀ φ : ℝ → ℝ, (Monotone φ ∨ Antitone φ) → Measurable φ →
      ∀ p ∈ Set.Icc (0 : ℝ) 1, ∃ q ∈ Set.Icc (0 : ℝ) 1,
        rvPMedian P (φ ∘ Y) p ≤ rvPMedian P (φ ∘ X) q) :
    lowerMedian (P.map X) = lowerMedian (P.map Y) ∧
    upperMedian (P.map X) = upperMedian (P.map Y) ∧
    (∀ t ≤ lowerMedian (P.map X), cdf (P.map Y) t ≤ cdf (P.map X) t) ∧
    (∀ t ≥ upperMedian (P.map X), cdf (P.map X) t ≤ cdf (P.map Y) t) := by
  refine partial_converse (μ := P.map X) (ν := P.map Y) ?_ ?_
  · intro I hI hcond
    have hmeas : Measurable (psiOfInterval I) := measurable_psiOfInterval hI.2
    have h1 : (P.map X).map (psiOfInterval I) = P.map (psiOfInterval I ∘ X) :=
      AEMeasurable.map_map_of_aemeasurable hmeas.aemeasurable hX
    have h2 : (P.map Y).map (psiOfInterval I) = P.map (psiOfInterval I ∘ Y) :=
      AEMeasurable.map_map_of_aemeasurable hmeas.aemeasurable hY
    rw [h1, h2]
    exact hdom I hI hcond
  · intro φ hφ p hp
    have hmeas : Measurable φ := by
      rcases hφ with h | h
      · exact h.measurable
      · exact h.measurable
    rcases hmono φ hφ hmeas p hp with ⟨q, hq, hle⟩
    refine ⟨q, hq, ?_⟩
    simpa only [rvPMedian_eq, ← AEMeasurable.map_map_of_aemeasurable hmeas.aemeasurable hX,
      ← AEMeasurable.map_map_of_aemeasurable hmeas.aemeasurable hY] using hle

end ConverseTheorems

section CounterexampleAndWitness

/-- **Counterexample to Spiegelman's Converse Proof Test Functions `ψ₁, ψ₂` (`main.tex:130-145`)**:
When `X` and `Y` share a unique median `a = b = 0`, `G(t) > F(t)` at `t = -2 < 0` does NOT force
`ψ₁(Y)` or `ψ₂(Y)` (with upper endpoint `b = 0`) to be stochastically larger than `ψ₁(X)` or
`ψ₂(X)`; in fact BOTH `ψ₁(X)` stochastically dominates `ψ₁(Y)` AND `ψ₂(X)` stochastically dominates
`ψ₂(Y)` strictly at `1 / 2`. Replacing upper endpoint `b` by large `K > b` repairs the proof. -/
theorem counterexample_psi1_psi2_when_unique_median :
    ∃ (μ ν : Measure ℝ) (_ : IsProbabilityMeasure μ) (_ : IsProbabilityMeasure ν)
      (b t : ℝ),
      (∀ M : ℝ, IsMedian μ M ↔ M ∈ Set.Icc b b) ∧
      (∀ M : ℝ, IsMedian ν M ↔ M ∈ Set.Icc b b) ∧
      t < b ∧
      cdf μ t < cdf ν t ∧
      let ψ₁ := psiOfInterval (Set.Ioc t b)
      let ψ₂ := psiOfInterval (Set.Ioo t b)
      HasStochDom (μ.map ψ₁) (ν.map ψ₁) ∧
      HasStochDom (μ.map ψ₂) (ν.map ψ₂) ∧
      (ν.map ψ₁).real (Set.Ioi (1 / 2 : ℝ)) < (μ.map ψ₁).real (Set.Ioi (1 / 2 : ℝ)) ∧
      (ν.map ψ₂).real (Set.Ioi (1 / 2 : ℝ)) < (μ.map ψ₂).real (Set.Ioi (1 / 2 : ℝ)) := by
  classical
  let μ : Measure ℝ :=
    ENNReal.ofReal (2 / 10) • Measure.dirac (-2 : ℝ) +
      ENNReal.ofReal (2 / 10) • Measure.dirac (-1 : ℝ) +
      ENNReal.ofReal (2 / 10) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (4 / 10) • Measure.dirac (1 : ℝ)
  let ν : Measure ℝ :=
    ENNReal.ofReal (25 / 100) • Measure.dirac (-2 : ℝ) +
      ENNReal.ofReal (24 / 100) • Measure.dirac (-1 : ℝ) +
      ENNReal.ofReal (46 / 100) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (5 / 100) • Measure.dirac (1 : ℝ)
  have h_prob_μ : IsProbabilityMeasure μ := by
    constructor
    simp only [μ, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      measure_univ, mul_one]
    rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp)]
    rw [ENNReal.toReal_add (by simp) (by simp), ENNReal.toReal_add (by simp) (by simp),
      ENNReal.toReal_add (by simp) (by simp)]
    norm_num
  have h_prob_ν : IsProbabilityMeasure ν := by
    constructor
    simp only [ν, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      measure_univ, mul_one]
    rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp)]
    rw [ENNReal.toReal_add (by simp) (by simp), ENNReal.toReal_add (by simp) (by simp),
      ENNReal.toReal_add (by simp) (by simp)]
    norm_num
  have h_eval_μ : ∀ S : Set ℝ, MeasurableSet S →
      μ.real S = (if (-2 : ℝ) ∈ S then 2 / 10 else 0) +
        (if (-1 : ℝ) ∈ S then 2 / 10 else 0) +
        (if (0 : ℝ) ∈ S then 2 / 10 else 0) +
        (if (1 : ℝ) ∈ S then 4 / 10 else 0) := by
    intro S hS
    simp only [μ, measureReal_def, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ hS, Set.indicator_apply, Pi.one_apply]
    rw [ENNReal.toReal_add (by split_ifs <;> simp) (by split_ifs <;> simp),
      ENNReal.toReal_add (by split_ifs <;> simp) (by split_ifs <;> simp),
      ENNReal.toReal_add (by split_ifs <;> simp) (by split_ifs <;> simp)]
    simp only [ENNReal.toReal_mul]
    split_ifs <;> norm_num
  have h_eval_ν : ∀ S : Set ℝ, MeasurableSet S →
      ν.real S = (if (-2 : ℝ) ∈ S then 25 / 100 else 0) +
        (if (-1 : ℝ) ∈ S then 24 / 100 else 0) +
        (if (0 : ℝ) ∈ S then 46 / 100 else 0) +
        (if (1 : ℝ) ∈ S then 5 / 100 else 0) := by
    intro S hS
    simp only [ν, measureReal_def, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ hS, Set.indicator_apply, Pi.one_apply]
    rw [ENNReal.toReal_add (by split_ifs <;> simp) (by split_ifs <;> simp),
      ENNReal.toReal_add (by split_ifs <;> simp) (by split_ifs <;> simp),
      ENNReal.toReal_add (by split_ifs <;> simp) (by split_ifs <;> simp)]
    simp only [ENNReal.toReal_mul]
    split_ifs <;> norm_num
  have hmed_μ : ∀ M : ℝ, IsMedian μ M ↔ M ∈ Set.Icc (0 : ℝ) 0 := by
    intro M
    simp only [isMedian_iff, Set.mem_Icc]
    rw [h_eval_μ _ measurableSet_Ici, h_eval_μ _ measurableSet_Iic]
    simp only [Set.mem_Ici, Set.mem_Iic]
    constructor
    · rintro ⟨h1, h2⟩
      constructor
      · by_contra hlt
        have hlt' : M < 0 := not_le.mp hlt
        split_ifs at h2 <;> linarith
      · by_contra hgt
        have hgt' : 0 < M := not_le.mp hgt
        split_ifs at h1 <;> linarith
    · rintro ⟨h1, h2⟩
      have hM : M = 0 := le_antisymm h2 h1
      subst hM
      norm_num
  have hmed_ν : ∀ M : ℝ, IsMedian ν M ↔ M ∈ Set.Icc (0 : ℝ) 0 := by
    intro M
    simp only [isMedian_iff, Set.mem_Icc]
    rw [h_eval_ν _ measurableSet_Ici, h_eval_ν _ measurableSet_Iic]
    simp only [Set.mem_Ici, Set.mem_Iic]
    constructor
    · rintro ⟨h1, h2⟩
      constructor
      · by_contra hlt
        have hlt' : M < 0 := not_le.mp hlt
        split_ifs at h2 <;> linarith
      · by_contra hgt
        have hgt' : 0 < M := not_le.mp hgt
        split_ifs at h1 <;> linarith
    · rintro ⟨h1, h2⟩
      have hM : M = 0 := le_antisymm h2 h1
      subst hM
      norm_num
  have h_cdf : cdf μ (-2) < cdf ν (-2) := by
    rw [← measureReal_Iic_eq_cdf, ← measureReal_Iic_eq_cdf,
      h_eval_μ _ measurableSet_Iic, h_eval_ν _ measurableSet_Iic]
    simp only [Set.mem_Iic]
    norm_num
  have h_stoch_dom : ∀ (I : Set ℝ), Set.OrdConnected I →
      ν.real Iᶜ ≤ μ.real Iᶜ →
      HasStochDom (μ.map (psiOfInterval I)) (ν.map (psiOfInterval I)) := by
    intro I hI hle s
    have hmeas := measurable_psiOfInterval hI
    rw [measureReal_def, Measure.map_apply hmeas measurableSet_Ioi,
      measureReal_def, Measure.map_apply hmeas measurableSet_Ioi,
      ← measureReal_def, ← measureReal_def]
    by_cases hs0 : s < 0
    · have huniv : psiOfInterval I ⁻¹' Set.Ioi s = Set.univ := by
        ext z
        simp only [psiOfInterval, Set.mem_preimage, Set.mem_Ioi, Set.mem_univ, iff_true]
        split_ifs <;> linarith
      rw [huniv, probReal_univ, probReal_univ]
    · by_cases hs1 : s < 1
      · have hs0' : 0 ≤ s := not_lt.mp hs0
        have hpre : psiOfInterval I ⁻¹' Set.Ioi s = Iᶜ := by
          ext z
          simp only [psiOfInterval, Set.mem_preimage, Set.mem_Ioi, Set.mem_compl_iff]
          split_ifs with hz
          · constructor
            · intro h; linarith
            · intro h; exact absurd hz h
          · constructor
            · intro _; exact hz
            · intro _; exact hs1
        rw [hpre]
        exact hle
      · have hemp : psiOfInterval I ⁻¹' Set.Ioi s = ∅ := by
          ext z
          simp only [psiOfInterval, Set.mem_preimage, Set.mem_Ioi, Set.mem_empty_iff_false,
            iff_false, not_lt]
          have hs1' : 1 ≤ s := not_lt.mp hs1
          split_ifs <;> linarith
        rw [hemp]
        simp
  refine ⟨μ, ν, h_prob_μ, h_prob_ν, 0, -2, hmed_μ, hmed_ν, by norm_num, h_cdf, ?_⟩
  dsimp only
  have h_Ioc_le : ν.real (Set.Ioc (-2 : ℝ) 0)ᶜ < μ.real (Set.Ioc (-2 : ℝ) 0)ᶜ := by
    rw [h_eval_ν _ measurableSet_Ioc.compl, h_eval_μ _ measurableSet_Ioc.compl]
    simp only [Set.mem_compl_iff, Set.mem_Ioc]
    norm_num
  have h_Ioo_le : ν.real (Set.Ioo (-2 : ℝ) 0)ᶜ < μ.real (Set.Ioo (-2 : ℝ) 0)ᶜ := by
    rw [h_eval_ν _ measurableSet_Ioo.compl, h_eval_μ _ measurableSet_Ioo.compl]
    simp only [Set.mem_compl_iff, Set.mem_Ioo]
    norm_num
  have h_pre_half : ∀ (I : Set ℝ), psiOfInterval I ⁻¹' Set.Ioi (1 / 2 : ℝ) = Iᶜ := by
    intro I
    ext z
    simp only [psiOfInterval, Set.mem_preimage, Set.mem_Ioi, Set.mem_compl_iff]
    split_ifs with hz
    · constructor
      · intro h; norm_num at h
      · intro h; exact absurd hz h
    · constructor
      · intro _; exact hz
      · intro _; norm_num
  refine ⟨h_stoch_dom _ Set.ordConnected_Ioc h_Ioc_le.le,
    h_stoch_dom _ Set.ordConnected_Ioo h_Ioo_le.le, ?_, ?_⟩
  · rw [measureReal_def, Measure.map_apply (measurable_psiOfInterval Set.ordConnected_Ioc)
      measurableSet_Ioi, measureReal_def,
      Measure.map_apply (measurable_psiOfInterval Set.ordConnected_Ioc) measurableSet_Ioi,
      ← measureReal_def, ← measureReal_def, h_pre_half]
    exact h_Ioc_le
  · rw [measureReal_def, Measure.map_apply (measurable_psiOfInterval Set.ordConnected_Ioo)
      measurableSet_Ioi, measureReal_def,
      Measure.map_apply (measurable_psiOfInterval Set.ordConnected_Ioo) measurableSet_Ioi,
      ← measureReal_def, ← measureReal_def, h_pre_half]
    exact h_Ioo_le

private noncomputable def fourAtomMeasure (x₁ x₂ x₃ x₄ : ℝ) : Measure ℝ :=
  (1 / 4 : ℝ≥0∞) • Measure.dirac x₁ + (1 / 4 : ℝ≥0∞) • Measure.dirac x₂ +
    (1 / 4 : ℝ≥0∞) • Measure.dirac x₃ + (1 / 4 : ℝ≥0∞) • Measure.dirac x₄

private lemma fourAtomMeasure_rev (x₁ x₂ x₃ x₄ : ℝ) :
    fourAtomMeasure x₁ x₂ x₃ x₄ = fourAtomMeasure x₄ x₃ x₂ x₁ := by
  simp only [fourAtomMeasure]
  abel

private lemma isProbabilityMeasure_fourAtom (x₁ x₂ x₃ x₄ : ℝ) :
    IsProbabilityMeasure (fourAtomMeasure x₁ x₂ x₃ x₄) := by
  constructor
  simp only [fourAtomMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp)]
  rw [ENNReal.toReal_add (by simp) (by simp), ENNReal.toReal_add (by simp) (by simp),
    ENNReal.toReal_add (by simp) (by simp)]
  norm_num

private lemma fourAtomMeasure_real (x₁ x₂ x₃ x₄ : ℝ) {S : Set ℝ} (hS : MeasurableSet S) :
    (fourAtomMeasure x₁ x₂ x₃ x₄).real S =
      S.indicator (fun _ => (1 / 4 : ℝ)) x₁ + S.indicator (fun _ => (1 / 4 : ℝ)) x₂ +
        S.indicator (fun _ => (1 / 4 : ℝ)) x₃ + S.indicator (fun _ => (1 / 4 : ℝ)) x₄ := by
  classical
  simp only [fourAtomMeasure, measureReal_def, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ hS, Set.indicator_apply, Pi.one_apply]
  rw [ENNReal.toReal_add (by split_ifs <;> simp) (by split_ifs <;> simp),
    ENNReal.toReal_add (by split_ifs <;> simp) (by split_ifs <;> simp),
    ENNReal.toReal_add (by split_ifs <;> simp) (by split_ifs <;> simp)]
  simp only [ENNReal.toReal_mul]
  split_ifs <;> norm_num

private lemma isMedian_fourAtom_map_iff {x₁ x₂ x₃ x₄ : ℝ} {f : ℝ → ℝ}
    (hf : Measurable f) (h12 : f x₁ ≤ f x₂) (h23 : f x₂ ≤ f x₃) (h34 : f x₃ ≤ f x₄)
    (M : ℝ) :
    IsMedian ((fourAtomMeasure x₁ x₂ x₃ x₄).map f) M ↔ M ∈ Set.Icc (f x₂) (f x₃) := by
  rw [isMedian_iff, measureReal_def, measureReal_def,
    Measure.map_apply hf measurableSet_Ici, Measure.map_apply hf measurableSet_Iic,
    ← measureReal_def, ← measureReal_def,
    fourAtomMeasure_real _ _ _ _ (hf measurableSet_Ici),
    fourAtomMeasure_real _ _ _ _ (hf measurableSet_Iic)]
  simp only [Set.mem_Icc]
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · by_contra hlt
      have hlt' : M < f x₂ := not_le.mp hlt
      have ha : (f ⁻¹' Set.Iic M).indicator (fun _ => (1 / 4 : ℝ)) x₂ = 0 :=
        Set.indicator_of_notMem (by simp [not_le.mpr hlt']) _
      have hb : (f ⁻¹' Set.Iic M).indicator (fun _ => (1 / 4 : ℝ)) x₃ = 0 :=
        Set.indicator_of_notMem (by simp [not_le.mpr (hlt'.trans_le h23)]) _
      have hc : (f ⁻¹' Set.Iic M).indicator (fun _ => (1 / 4 : ℝ)) x₄ = 0 :=
        Set.indicator_of_notMem (by simp [not_le.mpr (hlt'.trans_le (h23.trans h34))]) _
      have hd : (f ⁻¹' Set.Iic M).indicator (fun _ => (1 / 4 : ℝ)) x₁ ≤ 1 / 4 :=
        Set.indicator_le' (fun _ _ => le_rfl) (fun _ _ => by norm_num) _
      linarith
    · by_contra hgt
      have hgt' : f x₃ < M := not_le.mp hgt
      have ha : (f ⁻¹' Set.Ici M).indicator (fun _ => (1 / 4 : ℝ)) x₃ = 0 :=
        Set.indicator_of_notMem (by simp [not_le.mpr hgt']) _
      have hb : (f ⁻¹' Set.Ici M).indicator (fun _ => (1 / 4 : ℝ)) x₂ = 0 :=
        Set.indicator_of_notMem (by simp [not_le.mpr (h23.trans_lt hgt')]) _
      have hc : (f ⁻¹' Set.Ici M).indicator (fun _ => (1 / 4 : ℝ)) x₁ = 0 :=
        Set.indicator_of_notMem (by simp [not_le.mpr ((h12.trans h23).trans_lt hgt')]) _
      have hd : (f ⁻¹' Set.Ici M).indicator (fun _ => (1 / 4 : ℝ)) x₄ ≤ 1 / 4 :=
        Set.indicator_le' (fun _ _ => le_rfl) (fun _ _ => by norm_num) _
      linarith
  · rintro ⟨h1, h2⟩
    constructor
    · have ha : (f ⁻¹' Set.Ici M).indicator (fun _ => (1 / 4 : ℝ)) x₃ = 1 / 4 :=
        Set.indicator_of_mem (by simp [h2]) _
      have hb : (f ⁻¹' Set.Ici M).indicator (fun _ => (1 / 4 : ℝ)) x₄ = 1 / 4 :=
        Set.indicator_of_mem (by simp [h2.trans h34]) _
      have hc : 0 ≤ (f ⁻¹' Set.Ici M).indicator (fun _ => (1 / 4 : ℝ)) x₁ :=
        Set.indicator_nonneg (fun _ _ => by norm_num) _
      have hd : 0 ≤ (f ⁻¹' Set.Ici M).indicator (fun _ => (1 / 4 : ℝ)) x₂ :=
        Set.indicator_nonneg (fun _ _ => by norm_num) _
      linarith
    · have ha : (f ⁻¹' Set.Iic M).indicator (fun _ => (1 / 4 : ℝ)) x₁ = 1 / 4 :=
        Set.indicator_of_mem (by simp [h12.trans h1]) _
      have hb : (f ⁻¹' Set.Iic M).indicator (fun _ => (1 / 4 : ℝ)) x₂ = 1 / 4 :=
        Set.indicator_of_mem (by simp [h1]) _
      have hc : 0 ≤ (f ⁻¹' Set.Iic M).indicator (fun _ => (1 / 4 : ℝ)) x₃ :=
        Set.indicator_nonneg (fun _ _ => by norm_num) _
      have hd : 0 ≤ (f ⁻¹' Set.Iic M).indicator (fun _ => (1 / 4 : ℝ)) x₄ :=
        Set.indicator_nonneg (fun _ _ => by norm_num) _
      linarith

/-- **Unconditional Joint-Hypothesis Non-Vacuity Witness** for `partial_converse`:
exhibits distinct non-degenerate probability measures `μ ≠ ν` with non-singleton median interval
`[0, 1]` satisfying all hypotheses of `partial_converse` and verifying the conclusion. -/
theorem nonvacuity_partial_converse :
    ∃ (μ ν : Measure ℝ) (_ : IsProbabilityMeasure μ) (_ : IsProbabilityMeasure ν),
      μ ≠ ν ∧
      lowerMedian μ < upperMedian μ ∧
      (∀ I : Set ℝ, IsBoundedInterval I →
        SatisfiesCond3 μ (psiOfInterval I) →
        HasStochDom (μ.map (psiOfInterval I)) (ν.map (psiOfInterval I))) ∧
      (∀ φ : ℝ → ℝ, (Monotone φ ∨ Antitone φ) →
        ∀ p ∈ Set.Icc (0 : ℝ) 1, ∃ q ∈ Set.Icc (0 : ℝ) 1,
          pMedian (ν.map φ) p ≤ pMedian (μ.map φ) q) ∧
      lowerMedian μ = lowerMedian ν ∧
      upperMedian μ = upperMedian ν := by
  let μ : Measure ℝ := fourAtomMeasure (-1) 0 1 2
  let ν : Measure ℝ := fourAtomMeasure (-1 / 2) 0 1 (3 / 2)
  have h_prob_μ : IsProbabilityMeasure μ := isProbabilityMeasure_fourAtom (-1) 0 1 2
  have h_prob_ν : IsProbabilityMeasure ν := isProbabilityMeasure_fourAtom (-1 / 2) 0 1 (3 / 2)
  have hmed_μ : ∀ M : ℝ, IsMedian μ M ↔ M ∈ Set.Icc (0 : ℝ) 1 := by
    intro M
    simpa [μ, Measure.map_id] using
      isMedian_fourAtom_map_iff (x₁ := -1) (x₂ := 0) (x₃ := 1) (x₄ := 2)
        measurable_id (by norm_num) (by norm_num) (by norm_num) M
  have hmed_ν : ∀ M : ℝ, IsMedian ν M ↔ M ∈ Set.Icc (0 : ℝ) 1 := by
    intro M
    simpa [ν, Measure.map_id] using
      isMedian_fourAtom_map_iff (x₁ := -1 / 2) (x₂ := 0) (x₃ := 1) (x₄ := 3 / 2)
        measurable_id (by norm_num) (by norm_num) (by norm_num) M
  have ha_μ : lowerMedian μ = 0 := lowerMedian_eq_of_isMedian_iff hmed_μ
  have hb_μ : upperMedian μ = 1 := upperMedian_eq_of_isMedian_iff hmed_μ
  have ha_ν : lowerMedian ν = 0 := lowerMedian_eq_of_isMedian_iff hmed_ν
  have hb_ν : upperMedian ν = 1 := upperMedian_eq_of_isMedian_iff hmed_ν
  have h_ne : μ ≠ ν := by
    intro heq
    have h_pt : μ {(-1 : ℝ)} = ν {(-1 : ℝ)} := congrArg (fun m => m {(-1 : ℝ)}) heq
    simp only [μ, ν, fourAtomMeasure, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (measurableSet_singleton (-1 : ℝ)), Set.indicator_apply,
      Set.mem_singleton_iff, Pi.one_apply] at h_pt
    norm_num at h_pt
  have hdom : ∀ I : Set ℝ, IsBoundedInterval I →
      SatisfiesCond3 μ (psiOfInterval I) →
      HasStochDom (μ.map (psiOfInterval I)) (ν.map (psiOfInterval I)) := by
    intro I hI hcond
    rcases hcond with ⟨p, hp, hlim⟩
    have hM_mem : pMedian μ p ∈ Set.Icc (0 : ℝ) 1 := by
      simpa [ha_μ, hb_μ] using pMedian_mem_Icc (μ := μ) hp
    have hx_ex : ∃ x ∈ I, x ∈ Set.Ioo (-1 / 2 : ℝ) (3 / 2) := by
      rcases hlim with hR | hL
      · have hev1 : psiOfInterval I ⁻¹' Set.Iio (1 / 2 : ℝ) ∈ 𝓝[>] (pMedian μ p) :=
          hR (Iio_mem_nhds (by norm_num))
        have hev2 : Set.Ioo (pMedian μ p) (pMedian μ p + 1 / 4) ∈ 𝓝[>] (pMedian μ p) :=
          Ioo_mem_nhdsGT_of_mem ⟨le_rfl, by linarith⟩
        rcases Filter.nonempty_of_mem (Filter.inter_mem hev1 hev2) with ⟨x, hx1, hx2⟩
        have hxI : x ∈ I := by
          by_contra hxnot
          have h1 : psiOfInterval I x = 1 := psiOfInterval_of_notMem hxnot
          have hlt : psiOfInterval I x < 1 / 2 := hx1
          linarith
        refine ⟨x, hxI, by linarith [hM_mem.1, hx2.1], by linarith [hM_mem.2, hx2.2]⟩
      · have hev1 : psiOfInterval I ⁻¹' Set.Iio (1 / 2 : ℝ) ∈ 𝓝[<] (pMedian μ p) :=
          hL (Iio_mem_nhds (by norm_num))
        have hev2 : Set.Ioo (pMedian μ p - 1 / 4) (pMedian μ p) ∈ 𝓝[<] (pMedian μ p) :=
          Ioo_mem_nhdsLT_of_mem ⟨by linarith, le_rfl⟩
        rcases Filter.nonempty_of_mem (Filter.inter_mem hev1 hev2) with ⟨x, hx1, hx2⟩
        have hxI : x ∈ I := by
          by_contra hxnot
          have h1 : psiOfInterval I x = 1 := psiOfInterval_of_notMem hxnot
          have hlt : psiOfInterval I x < 1 / 2 := hx1
          linarith
        refine ⟨x, hxI, by linarith [hM_mem.1, hx2.1], by linarith [hM_mem.2, hx2.2]⟩
    rcases hx_ex with ⟨x, hxI, hx_low, hx_upp⟩
    have hm1 : (-1 : ℝ) ∈ I → (-1 / 2 : ℝ) ∈ I := fun h =>
      hI.2.out h hxI ⟨by norm_num, hx_low.le⟩
    have h2 : (2 : ℝ) ∈ I → (3 / 2 : ℝ) ∈ I := fun h =>
      hI.2.out hxI h ⟨hx_upp.le, by norm_num⟩
    have hI_le : μ.real I ≤ ν.real I := by
      rw [fourAtomMeasure_real _ _ _ _ hI.2.measurableSet,
        fourAtomMeasure_real _ _ _ _ hI.2.measurableSet]
      have h1 : I.indicator (fun _ => (1 / 4 : ℝ)) (-1) ≤
          I.indicator (fun _ => (1 / 4 : ℝ)) (-1 / 2) := by
        by_cases ha : (-1 : ℝ) ∈ I
        · rw [Set.indicator_of_mem ha, Set.indicator_of_mem (hm1 ha)]
        · rw [Set.indicator_of_notMem ha]
          exact Set.indicator_nonneg (fun _ _ => by norm_num) _
      have h2' : I.indicator (fun _ => (1 / 4 : ℝ)) 2 ≤
          I.indicator (fun _ => (1 / 4 : ℝ)) (3 / 2) := by
        by_cases ha : (2 : ℝ) ∈ I
        · rw [Set.indicator_of_mem ha, Set.indicator_of_mem (h2 ha)]
        · rw [Set.indicator_of_notMem ha]
          exact Set.indicator_nonneg (fun _ _ => by norm_num) _
      linarith
    intro s
    have hmeas := measurable_psiOfInterval hI.2
    rw [measureReal_def, Measure.map_apply hmeas measurableSet_Ioi,
      measureReal_def, Measure.map_apply hmeas measurableSet_Ioi,
      ← measureReal_def, ← measureReal_def]
    by_cases hs0 : s < 0
    · have huniv : psiOfInterval I ⁻¹' Set.Ioi s = Set.univ := by
        ext z
        simp only [psiOfInterval, Set.mem_preimage, Set.mem_Ioi, Set.mem_univ, iff_true]
        split_ifs <;> linarith
      rw [huniv, probReal_univ, probReal_univ]
    · by_cases hs1 : s < 1
      · have hs0' : 0 ≤ s := not_lt.mp hs0
        have hpre : psiOfInterval I ⁻¹' Set.Ioi s = Iᶜ := by
          ext z
          simp only [psiOfInterval, Set.mem_preimage, Set.mem_Ioi, Set.mem_compl_iff]
          split_ifs with hz
          · exact ⟨fun h => by linarith, fun h => absurd hz h⟩
          · exact ⟨fun _ => hz, fun _ => hs1⟩
        rw [hpre, measureReal_compl hI.2.measurableSet, measureReal_compl hI.2.measurableSet,
          probReal_univ, probReal_univ]
        linarith
      · have hemp : psiOfInterval I ⁻¹' Set.Ioi s = ∅ := by
          ext z
          simp only [psiOfInterval, Set.mem_preimage, Set.mem_Ioi, Set.mem_empty_iff_false,
            iff_false, not_lt]
          have hs1' : 1 ≤ s := not_lt.mp hs1
          split_ifs <;> linarith
        rw [hemp]
        simp
  have hmono : ∀ φ : ℝ → ℝ, (Monotone φ ∨ Antitone φ) →
      ∀ p ∈ Set.Icc (0 : ℝ) 1, ∃ q ∈ Set.Icc (0 : ℝ) 1,
        pMedian (ν.map φ) p ≤ pMedian (μ.map φ) q := by
    intro φ hφ p hp
    refine ⟨p, hp, ?_⟩
    rcases hφ with h_up | h_dn
    · have hmed_φ_μ : ∀ M : ℝ, IsMedian (μ.map φ) M ↔ M ∈ Set.Icc (φ 0) (φ 1) :=
        isMedian_fourAtom_map_iff h_up.measurable
          (h_up (by norm_num)) (h_up (by norm_num)) (h_up (by norm_num))
      have hmed_φ_ν : ∀ M : ℝ, IsMedian (ν.map φ) M ↔ M ∈ Set.Icc (φ 0) (φ 1) :=
        isMedian_fourAtom_map_iff h_up.measurable
          (h_up (by norm_num)) (h_up (by norm_num)) (h_up (by norm_num))
      rw [pMedian_eq, pMedian_eq,
        lowerMedian_eq_of_isMedian_iff hmed_φ_μ, upperMedian_eq_of_isMedian_iff hmed_φ_μ,
        lowerMedian_eq_of_isMedian_iff hmed_φ_ν, upperMedian_eq_of_isMedian_iff hmed_φ_ν]
    · have hmed_φ_μ : ∀ M : ℝ, IsMedian (μ.map φ) M ↔ M ∈ Set.Icc (φ 1) (φ 0) := by
        intro M
        have h := isMedian_fourAtom_map_iff h_dn.measurable
          (h_dn (show (1 : ℝ) ≤ 2 by norm_num))
          (h_dn (show (0 : ℝ) ≤ 1 by norm_num))
          (h_dn (show (-1 : ℝ) ≤ 0 by norm_num)) M
        simpa only [μ, fourAtomMeasure_rev (-1) 0 1 2] using h
      have hmed_φ_ν : ∀ M : ℝ, IsMedian (ν.map φ) M ↔ M ∈ Set.Icc (φ 1) (φ 0) := by
        intro M
        have h := isMedian_fourAtom_map_iff h_dn.measurable
          (h_dn (show (1 : ℝ) ≤ 3 / 2 by norm_num))
          (h_dn (show (0 : ℝ) ≤ 1 by norm_num))
          (h_dn (show (-1 / 2 : ℝ) ≤ 0 by norm_num)) M
        simpa only [ν, fourAtomMeasure_rev (-1 / 2) 0 1 (3 / 2)] using h
      rw [pMedian_eq, pMedian_eq,
        lowerMedian_eq_of_isMedian_iff hmed_φ_μ, upperMedian_eq_of_isMedian_iff hmed_φ_μ,
        lowerMedian_eq_of_isMedian_iff hmed_φ_ν, upperMedian_eq_of_isMedian_iff hmed_φ_ν]
  refine ⟨μ, ν, h_prob_μ, h_prob_ν, h_ne, ?_, hdom, hmono, ?_, ?_⟩
  · rw [ha_μ, hb_μ]; norm_num
  · rw [ha_μ, ha_ν]
  · rw [hb_μ, hb_ν]

end CounterexampleAndWitness

section Conjecture

/-- Asymmetric `L^p` loss function `L_{c,p}` from Spiegelman's closing conjecture
(`main.tex:151`): `L(x) = (1 - c) * x ^ p` for `x ≥ 0` and `c * (-x) ^ p` for `x < 0`. -/
noncomputable def jacksonAsymmetricLoss (c p x : ℝ) : ℝ :=
  if 0 ≤ x then (1 - c) * x ^ p else c * (-x) ^ p

/-- Predicate asserting that `a` minimizes `∫ x, jacksonAsymmetricLoss c p (x - a) ∂μ` among all
`b : ℝ` for which the expected loss is finite (`main.tex:151`). -/
def IsJacksonMinimizer (μ : Measure ℝ) (c p a : ℝ) : Prop :=
  Integrable (fun x => jacksonAsymmetricLoss c p (x - a)) μ ∧
  ∀ b : ℝ, Integrable (fun x => jacksonAsymmetricLoss c p (x - b)) μ →
    ∫ x, jacksonAsymmetricLoss c p (x - a) ∂μ ≤ ∫ x, jacksonAsymmetricLoss c p (x - b) ∂μ

/-- **Jackson `L^p`-Quantile Conjecture (`main.tex:151`)**: for `0 < c < 1`, any probability
measure `μ`, and any measurable convex function `φ : ℝ → ℝ`, if `A(p)` and `A_φ(p)` minimize the
asymmetric `L^p` loss for `μ` and `μ.map φ` respectively for `p > 1`, then
`lim_{p → 1⁺} φ(A(p)) ≤ lim_{p → 1⁺} A_φ(p)` whenever these limits exist. Formulated explicitly
as a `Prop` predicate. -/
def jacksonQuantileConjecture : Prop :=
  ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] (c : ℝ),
    c ∈ Set.Ioo (0 : ℝ) 1 →
    ∀ (φ : ℝ → ℝ), ConvexOn ℝ Set.univ φ → Measurable φ →
    ∀ (A Aφ : ℝ → ℝ),
      (∀ p > 1, IsJacksonMinimizer μ c p (A p)) →
      (∀ p > 1, IsJacksonMinimizer (μ.map φ) c p (Aφ p)) →
      ∀ L₁ L₂ : ℝ,
        Tendsto A (𝓝[>] 1) (𝓝 L₁) →
        Tendsto Aφ (𝓝[>] 1) (𝓝 L₂) →
        φ L₁ ≤ L₂

/-- Value of `jacksonAsymmetricLoss` for `x ≥ 0`. -/
lemma jacksonAsymmetricLoss_of_nonneg (c p : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    jacksonAsymmetricLoss c p x = (1 - c) * x ^ p := by
  simp [jacksonAsymmetricLoss, hx]

/-- Value of `jacksonAsymmetricLoss` for `x < 0`. -/
lemma jacksonAsymmetricLoss_of_neg (c p : ℝ) {x : ℝ} (hx : x < 0) :
    jacksonAsymmetricLoss c p x = c * (-x) ^ p := by
  simp [jacksonAsymmetricLoss, not_le.mpr hx]

/-- Characterization of `IsJacksonMinimizer`. -/
lemma isJacksonMinimizer_iff (μ : Measure ℝ) (c p a : ℝ) :
    IsJacksonMinimizer μ c p a ↔
      Integrable (fun x => jacksonAsymmetricLoss c p (x - a)) μ ∧
      ∀ b : ℝ, Integrable (fun x => jacksonAsymmetricLoss c p (x - b)) μ →
        ∫ x, jacksonAsymmetricLoss c p (x - a) ∂μ ≤
          ∫ x, jacksonAsymmetricLoss c p (x - b) ∂μ :=
  Iff.rfl

/-- Characterization of `jacksonQuantileConjecture`. -/
lemma jacksonQuantileConjecture_iff :
    jacksonQuantileConjecture ↔
      ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] (c : ℝ),
        c ∈ Set.Ioo (0 : ℝ) 1 →
        ∀ (φ : ℝ → ℝ), ConvexOn ℝ Set.univ φ → Measurable φ →
        ∀ (A Aφ : ℝ → ℝ),
          (∀ p > 1, IsJacksonMinimizer μ c p (A p)) →
          (∀ p > 1, IsJacksonMinimizer (μ.map φ) c p (Aφ p)) →
          ∀ L₁ L₂ : ℝ,
            Tendsto A (𝓝[>] 1) (𝓝 L₁) →
            Tendsto Aφ (𝓝[>] 1) (𝓝 L₂) →
            φ L₁ ≤ L₂ :=
  Iff.rfl

end Conjecture

end

end Papers.spiegelman_univariate_inequality_medians_1982

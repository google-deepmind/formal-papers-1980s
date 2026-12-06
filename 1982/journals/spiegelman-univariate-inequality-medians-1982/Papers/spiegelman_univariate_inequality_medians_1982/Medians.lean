module

public import Mathlib.Probability.CDF
public import TauCeti.Probability.Quantile
import TauCeti.Probability.Cdf

namespace Papers.spiegelman_univariate_inequality_medians_1982

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

/-!
# Medians, Median Intervals, and `p`-Medians

Formalizes Clifford Spiegelman's definitions of medians, largest closed median intervals `[a, b]`,
and `p`-medians `p * a + (1 - p) * b` (`main.tex:31-41`), together with their characterization in
terms of cumulative distribution functions (`ProbabilityTheory.cdf`) and quantiles
(`TauCeti.Probability.Quantile`), tail-comparison lemmas for distributions sharing a median
interval under conditions `(1a)` and `(1b)` (`main.tex:49-55`), and behavior under negation and
Dirac laws.
-/

/-- A real number `M` is a median of a Borel probability measure `μ` on `ℝ` if
`μ [M, ∞) ≥ 1 / 2` and `μ (-∞, M] ≥ 1 / 2` (`main.tex:31-34`). -/
def IsMedian (μ : Measure ℝ) (M : ℝ) : Prop :=
  (1 / 2 : ℝ) ≤ μ.real (Set.Ici M) ∧ (1 / 2 : ℝ) ≤ μ.real (Set.Iic M)

/-- A real number `M` is a median of a random variable `X : Ω → ℝ` under `P` if
`P {ω | M ≤ X ω} ≥ 1 / 2` and `P {ω | X ω ≤ M} ≥ 1 / 2` (`main.tex:31-34`). -/
def IsRVMedian {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ) (M : ℝ) : Prop :=
  (1 / 2 : ℝ) ≤ P.real {ω | M ≤ X ω} ∧ (1 / 2 : ℝ) ≤ P.real {ω | X ω ≤ M}

/-- For an `AEMeasurable` random variable `X : Ω → ℝ`, `IsRVMedian P X M` coincides with
`IsMedian (P.map X) M`. -/
theorem isRVMedian_iff_isMedian_map {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {X : Ω → ℝ} (hX : AEMeasurable X P) (M : ℝ) :
    IsRVMedian P X M ↔ IsMedian (P.map X) M := by
  simp only [IsRVMedian, IsMedian, measureReal_def]
  rw [Measure.map_apply_of_aemeasurable hX measurableSet_Ici,
    Measure.map_apply_of_aemeasurable hX measurableSet_Iic]
  rfl

/-- The lower endpoint `a = μ.quantile (1 / 2)` (`sInf {x : ℝ | 1 / 2 ≤ cdf μ x}`) of the
median interval of `μ` (`main.tex:36-41`). -/
noncomputable abbrev lowerMedian (μ : Measure ℝ) : ℝ :=
  MeasureTheory.Measure.quantile μ (1 / 2)

/-- The upper endpoint `b = μ.upperQuantile (1 / 2)` of the median interval of `μ`
(`main.tex:36-41`). -/
noncomputable abbrev upperMedian (μ : Measure ℝ) : ℝ :=
  MeasureTheory.Measure.upperQuantile μ (1 / 2)

/-- The `p`-median of a Borel measure `μ` on `ℝ`, defined for `0 ≤ p ≤ 1` as
`p * a + (1 - p) * b`, where `[a, b]` is the median interval of `μ` (`main.tex:36-41`). -/
noncomputable def pMedian (μ : Measure ℝ) (p : ℝ) : ℝ :=
  p * lowerMedian μ + (1 - p) * upperMedian μ

/-- The `p`-median of a real-valued random variable `X : Ω → ℝ` under `P` (`main.tex:41`). -/
noncomputable def rvPMedian {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ)
    (p : ℝ) : ℝ :=
  pMedian (P.map X) p

lemma isMedian_iff (μ : Measure ℝ) (M : ℝ) :
    IsMedian μ M ↔ (1 / 2 : ℝ) ≤ μ.real (Set.Ici M) ∧ (1 / 2 : ℝ) ≤ μ.real (Set.Iic M) :=
  Iff.rfl

lemma IsMedian.half_le_Ici {μ : Measure ℝ} {M : ℝ} (h : IsMedian μ M) :
    (1 / 2 : ℝ) ≤ μ.real (Set.Ici M) :=
  h.1

lemma IsMedian.half_le_Iic {μ : Measure ℝ} {M : ℝ} (h : IsMedian μ M) :
    (1 / 2 : ℝ) ≤ μ.real (Set.Iic M) :=
  h.2

lemma isRVMedian_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ) (M : ℝ) :
    IsRVMedian P X M ↔ (1 / 2 : ℝ) ≤ P.real {ω | M ≤ X ω} ∧ (1 / 2 : ℝ) ≤ P.real {ω | X ω ≤ M} :=
  Iff.rfl

lemma pMedian_eq (μ : Measure ℝ) (p : ℝ) :
    pMedian μ p = p * lowerMedian μ + (1 - p) * upperMedian μ := by
  simp [pMedian]

lemma rvPMedian_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ) (p : ℝ) :
    rvPMedian P X p = pMedian (P.map X) p := by
  simp [rvPMedian]

section BasicProperties

variable {μ : Measure ℝ}

lemma measureReal_Iic_eq_cdf [IsProbabilityMeasure μ] (x : ℝ) :
    μ.real (Set.Iic x) = cdf μ x :=
  (cdf_eq_real μ x).symm

lemma measureReal_Ici_add_measureReal_Iio [IsProbabilityMeasure μ] (x : ℝ) :
    μ.real (Set.Ici x) + μ.real (Set.Iio x) = 1 := by
  have hpart : μ (Set.Ici x) + μ (Set.Iio x) = 1 := by
    have hdisj : Disjoint (Set.Ici x) (Set.Iio x) :=
      Set.disjoint_left.mpr fun _ hy1 hy2 => not_le.mpr hy2 hy1
    have huniv : Set.Ici x ∪ Set.Iio x = Set.univ := by
      ext y
      simp only [Set.mem_union, Set.mem_Ici, Set.mem_Iio, Set.mem_univ, iff_true]
      exact le_or_gt x y
    rw [← measure_union hdisj measurableSet_Iio, huniv, measure_univ]
  have h1 : μ (Set.Ici x) ≠ ⊤ := measure_ne_top μ _
  have h2 : μ (Set.Iio x) ≠ ⊤ := measure_ne_top μ _
  simpa [measureReal_def, ← ENNReal.toReal_add h1 h2] using congrArg ENNReal.toReal hpart

lemma half_le_measureReal_Ici_iff [IsProbabilityMeasure μ] (x : ℝ) :
    (1 / 2 : ℝ) ≤ μ.real (Set.Ici x) ↔ μ.real (Set.Iio x) ≤ (1 / 2 : ℝ) := by
  have h := measureReal_Ici_add_measureReal_Iio (μ := μ) x
  constructor <;> intro h' <;> linarith

theorem half_le_cdf_lowerMedian (μ : Measure ℝ) :
    (1 / 2 : ℝ) ≤ cdf μ (lowerMedian μ) :=
  Measure.le_cdf_quantile μ (by norm_num)

theorem lowerMedian_le_iff (μ : Measure ℝ) (x : ℝ) :
    lowerMedian μ ≤ x ↔ (1 / 2 : ℝ) ≤ cdf μ x :=
  Measure.quantile_le_iff μ (by norm_num) (by norm_num)

theorem lt_lowerMedian_iff (μ : Measure ℝ) (x : ℝ) :
    x < lowerMedian μ ↔ cdf μ x < (1 / 2 : ℝ) :=
  Measure.lt_quantile_iff μ (by norm_num) (by norm_num)

theorem measureReal_Iio_le_half_at_upperMedian [IsProbabilityMeasure μ] :
    μ.real (Set.Iio (upperMedian μ)) ≤ (1 / 2 : ℝ) :=
  Measure.measureReal_Iio_upperQuantile_le μ (by norm_num)

theorem le_upperMedian_iff [IsProbabilityMeasure μ] (x : ℝ) :
    x ≤ upperMedian μ ↔ (1 / 2 : ℝ) ≤ μ.real (Set.Ici x) := by
  rw [Measure.le_upperQuantile_iff μ (by norm_num) (by norm_num), half_le_measureReal_Ici_iff]

theorem upperMedian_lt_iff [IsProbabilityMeasure μ] (x : ℝ) :
    upperMedian μ < x ↔ μ.real (Set.Ici x) < (1 / 2 : ℝ) := by
  rw [← not_le, le_upperMedian_iff, not_le]

theorem isMedian_iff_mem_Icc [IsProbabilityMeasure μ] (M : ℝ) :
    IsMedian μ M ↔ M ∈ Set.Icc (lowerMedian μ) (upperMedian μ) := by
  have h := (Measure.mem_Icc_quantile_upperQuantile_iff (μ := μ) (t := 1 / 2) (x := M)
    (by norm_num) (by norm_num)).symm
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, and_comm] at h
  exact h

theorem lowerMedian_le_upperMedian :
    lowerMedian μ ≤ upperMedian μ :=
  Measure.quantile_le_upperQuantile μ (by norm_num) (by norm_num)

theorem lowerMedian_eq_of_isMedian_iff [IsProbabilityMeasure μ] {a b : ℝ}
    (h : ∀ M : ℝ, IsMedian μ M ↔ M ∈ Set.Icc a b) : lowerMedian μ = a := by
  have ha : a ∈ Set.Icc a b := by
    have hmed := (isMedian_iff_mem_Icc (μ := μ) (lowerMedian μ)).mpr
      ⟨le_rfl, lowerMedian_le_upperMedian⟩
    have hle : a ≤ lowerMedian μ := ((h _).mp hmed).1
    have hle2 : lowerMedian μ ≤ b := ((h _).mp hmed).2
    exact ⟨le_rfl, hle.trans hle2⟩
  have hmed_a : IsMedian μ a := (h a).mpr ha
  have h1 : lowerMedian μ ≤ a := ((isMedian_iff_mem_Icc (μ := μ) a).mp hmed_a).1
  have hmed_l : IsMedian μ (lowerMedian μ) :=
    (isMedian_iff_mem_Icc (μ := μ) (lowerMedian μ)).mpr ⟨le_rfl, lowerMedian_le_upperMedian⟩
  have h2 : a ≤ lowerMedian μ := ((h (lowerMedian μ)).mp hmed_l).1
  exact le_antisymm h1 h2

theorem upperMedian_eq_of_isMedian_iff [IsProbabilityMeasure μ] {a b : ℝ}
    (h : ∀ M : ℝ, IsMedian μ M ↔ M ∈ Set.Icc a b) : upperMedian μ = b := by
  have hb : b ∈ Set.Icc a b := by
    have hmed := (isMedian_iff_mem_Icc (μ := μ) (upperMedian μ)).mpr
      ⟨lowerMedian_le_upperMedian, le_rfl⟩
    exact ⟨((h _).mp hmed).1.trans ((h _).mp hmed).2, le_rfl⟩
  have hmed_b : IsMedian μ b := (h b).mpr hb
  have h1 : b ≤ upperMedian μ := ((isMedian_iff_mem_Icc (μ := μ) b).mp hmed_b).2
  have hmed_u : IsMedian μ (upperMedian μ) :=
    (isMedian_iff_mem_Icc (μ := μ) (upperMedian μ)).mpr ⟨lowerMedian_le_upperMedian, le_rfl⟩
  have h2 : upperMedian μ ≤ b := ((h (upperMedian μ)).mp hmed_u).2
  exact le_antisymm h2 h1

theorem lowerMedian_le_of_isMedian [IsProbabilityMeasure μ] {M : ℝ} (hM : IsMedian μ M) :
    lowerMedian μ ≤ M :=
  ((isMedian_iff_mem_Icc (μ := μ) M).mp hM).1

theorem le_upperMedian_of_isMedian [IsProbabilityMeasure μ] {M : ℝ} (hM : IsMedian μ M) :
    M ≤ upperMedian μ :=
  ((isMedian_iff_mem_Icc (μ := μ) M).mp hM).2

theorem pMedian_zero (μ : Measure ℝ) : pMedian μ 0 = upperMedian μ := by
  simp [pMedian]

theorem pMedian_one (μ : Measure ℝ) : pMedian μ 1 = lowerMedian μ := by
  simp [pMedian]

theorem pMedian_mem_Icc {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    pMedian μ p ∈ Set.Icc (lowerMedian μ) (upperMedian μ) := by
  have hle : lowerMedian μ ≤ upperMedian μ := lowerMedian_le_upperMedian
  rcases hp with ⟨hp0, hp1⟩
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  constructor
  · calc lowerMedian μ
        = p * lowerMedian μ + (1 - p) * lowerMedian μ := by ring
      _ ≤ p * lowerMedian μ + (1 - p) * upperMedian μ := by gcongr
  · calc p * lowerMedian μ + (1 - p) * upperMedian μ
        ≤ p * upperMedian μ + (1 - p) * upperMedian μ := by gcongr
      _ = upperMedian μ := by ring

theorem isMedian_pMedian [IsProbabilityMeasure μ] {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    IsMedian μ (pMedian μ p) :=
  (isMedian_iff_mem_Icc (μ := μ) (pMedian μ p)).mpr (pMedian_mem_Icc hp)

theorem pMedian_antitone {p₁ p₂ : ℝ} (hp : p₁ ≤ p₂) :
    pMedian μ p₂ ≤ pMedian μ p₁ := by
  have hle : lowerMedian μ ≤ upperMedian μ := lowerMedian_le_upperMedian
  unfold pMedian
  nlinarith

theorem pMedian_dirac (c p : ℝ) : pMedian (Measure.dirac c) p = c := by
  have hmed : ∀ M : ℝ, IsMedian (Measure.dirac c) M ↔ M ∈ Set.Icc c c := by
    intro M
    simp only [IsMedian, measureReal_def, Measure.dirac_apply' _ measurableSet_Ici,
      Measure.dirac_apply' _ measurableSet_Iic, Set.mem_Icc]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hc1 : c ∈ Set.Ici M
      · by_cases hc2 : c ∈ Set.Iic M
        · exact ⟨hc2, hc1⟩
        · simp [hc2] at h2
          norm_num at h2
      · simp [hc1] at h1
        norm_num at h1
    · rintro ⟨h1, h2⟩
      have hc : c = M := le_antisymm h1 h2
      subst hc
      norm_num
  rw [pMedian, lowerMedian_eq_of_isMedian_iff hmed, upperMedian_eq_of_isMedian_iff hmed]
  ring

theorem isMedian_map_neg_iff (M : ℝ) :
    IsMedian (μ.map Neg.neg) M ↔ IsMedian μ (-M) := by
  simp only [IsMedian, measureReal_def]
  rw [Measure.map_apply measurable_neg measurableSet_Ici,
    Measure.map_apply measurable_neg measurableSet_Iic]
  have h1 : Neg.neg ⁻¹' Set.Ici M = Set.Iic (-M) := by
    ext x
    simp
  have h2 : Neg.neg ⁻¹' Set.Iic M = Set.Ici (-M) := by
    ext x
    simp
  rw [h1, h2, and_comm]

theorem pMedian_map_neg [IsProbabilityMeasure μ] (p : ℝ) :
    pMedian (μ.map Neg.neg) p = -pMedian μ (1 - p) := by
  have hmed : ∀ M : ℝ,
      IsMedian (μ.map Neg.neg) M ↔ M ∈ Set.Icc (-upperMedian μ) (-lowerMedian μ) := by
    intro M
    rw [isMedian_map_neg_iff, isMedian_iff_mem_Icc]
    simp only [Set.mem_Icc, neg_le, le_neg]
    exact and_comm
  rw [pMedian, lowerMedian_eq_of_isMedian_iff hmed, upperMedian_eq_of_isMedian_iff hmed, pMedian]
  ring

/-!
### Tail-Comparison Lemmas Under Spiegelman's Assumptions `(1a)` and `(1b)`
-/

lemma measureReal_Iio_le_of_cdf_le {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {t : ℝ} (h : ∀ s < t, cdf ν s ≤ cdf μ s) :
    ν.real (Set.Iio t) ≤ μ.real (Set.Iio t) :=
  (Measure.measureReal_Iio_le_iff_forall_cdf_le ν).mpr fun s hs =>
    (h s hs).trans <| by
      rw [← measureReal_Iic_eq_cdf]
      exact measureReal_mono (Set.Iic_subset_Iio.mpr hs) (measure_ne_top μ _)

lemma measureReal_Ici_le_of_cdf_le {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {t : ℝ} (h : ∀ s < t, cdf μ s ≤ cdf ν s) :
    ν.real (Set.Ici t) ≤ μ.real (Set.Ici t) := by
  have hio := measureReal_Iio_le_of_cdf_le (μ := ν) (ν := μ) h
  have h1 := measureReal_Ici_add_measureReal_Iio (μ := μ) t
  have h2 := measureReal_Ici_add_measureReal_Iio (μ := ν) t
  linarith

lemma measureReal_Iic_add_measureReal_Ioi [IsProbabilityMeasure μ] (t : ℝ) :
    μ.real (Set.Iic t) + μ.real (Set.Ioi t) = 1 := by
  rw [measureReal_Iic_eq_cdf, Measure.measureReal_Ioi_eq_one_sub_cdf]
  ring

lemma measureReal_Ioi_le_of_cdf_le {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {t : ℝ} (h : cdf μ t ≤ cdf ν t) :
    ν.real (Set.Ioi t) ≤ μ.real (Set.Ioi t) := by
  rw [Measure.measureReal_Ioi_eq_one_sub_cdf, Measure.measureReal_Ioi_eq_one_sub_cdf]
  linarith

lemma cdf_eq_half_on_Ico [IsProbabilityMeasure μ] {a b : ℝ}
    (hmed : ∀ M : ℝ, IsMedian μ M ↔ M ∈ Set.Icc a b) {t : ℝ} (ht : t ∈ Set.Ico a b) :
    cdf μ t = (1 / 2 : ℝ) := by
  have ha : lowerMedian μ = a := lowerMedian_eq_of_isMedian_iff hmed
  have hb : upperMedian μ = b := upperMedian_eq_of_isMedian_iff hmed
  have h1 : (1 / 2 : ℝ) ≤ cdf μ t := by
    rw [← lowerMedian_le_iff, ha]
    exact ht.1
  have h2 : cdf μ t ≤ (1 / 2 : ℝ) := by
    have hlt : t < upperMedian μ := hb ▸ ht.2
    have hci : (1 / 2 : ℝ) ≤ μ.real (Set.Ici b) := by
      rw [← le_upperMedian_iff, hb]
    have hio : μ.real (Set.Iio b) ≤ (1 / 2 : ℝ) := (half_le_measureReal_Ici_iff b).mp hci
    have hsub : Set.Iic t ⊆ Set.Iio b := Set.Iic_subset_Iio.mpr ht.2
    have hle := (measureReal_mono hsub (measure_ne_top μ _)).trans hio
    rwa [measureReal_Iic_eq_cdf] at hle
  exact le_antisymm h2 h1

end BasicProperties

end

end Papers.spiegelman_univariate_inequality_medians_1982

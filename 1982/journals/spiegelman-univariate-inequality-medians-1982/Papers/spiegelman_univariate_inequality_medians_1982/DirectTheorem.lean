module

public import Papers.spiegelman_univariate_inequality_medians_1982.Medians
public import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Continuous
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

namespace Papers.spiegelman_univariate_inequality_medians_1982

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal

/-!
# Direct Part of Spiegelman's Inequality, Tomkins' Inequality, and Sharpness

Formalizes the direct part of Clifford Spiegelman's univariate inequality for medians
(`main.tex:49-62`), Marshall's quasiconvex extension (`main.tex:149`), Tomkins' unconditional
median inequality (`main.tex:72`), the sharp equal-`p` theorem for continuous convex functions
(in particular convex functions on open supports or all of `ℝ`), a counterexample showing that the
literal `q = p` "In addition" clause (`main.tex:62`) fails for discontinuous convex functions on
closed supports, and an unconditional non-vacuity witness.
-/

section Helpers

private lemma convex_sublevel_lt_of_convexOn {J : Set ℝ} {φ : ℝ → ℝ}
    (hφ : ConvexOn ℝ J φ) (c : ℝ) :
    Convex ℝ {x ∈ J | φ x < c} := by
  intro x hx y hy a b ha hb hab
  refine ⟨hφ.1 hx.1 hy.1 ha hb hab, ?_⟩
  have hle : φ (a • x + b • y) ≤ a • φ x + b • φ y := hφ.2 hx.1 hy.1 ha hb hab
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp only [zero_add] at hab
    subst hab
    simpa using hy.2
  · have hlt : a • φ x + b • φ y < a • c + b • c := by
      rcases eq_or_lt_of_le hb with rfl | hb_pos
      · simp only [add_zero] at hab
        subst hab
        simpa using hx.2
      · exact add_lt_add (smul_lt_smul_of_pos_left hx.2 ha_pos)
          (smul_lt_smul_of_pos_left hy.2 hb_pos)
    have hsum : a • c + b • c = c := by
      simp only [smul_eq_mul]
      linear_combination c * hab
    exact hle.trans_lt (hlt.trans_eq hsum)

private lemma convex_sublevel_le_of_convexOn {J : Set ℝ} {φ : ℝ → ℝ}
    (hφ : ConvexOn ℝ J φ) (c : ℝ) :
    Convex ℝ {x ∈ J | φ x ≤ c} := by
  intro x hx y hy a b ha hb hab
  refine ⟨hφ.1 hx.1 hy.1 ha hb hab, ?_⟩
  have hle : φ (a • x + b • y) ≤ a • φ x + b • φ y := hφ.2 hx.1 hy.1 ha hb hab
  have hle2 : a • φ x + b • φ y ≤ a • c + b • c :=
    add_le_add (smul_le_smul_of_nonneg_left hx.2 ha) (smul_le_smul_of_nonneg_left hy.2 hb)
  have hsum : a • c + b • c = c := by
    simp only [smul_eq_mul]
    linear_combination c * hab
  exact hle.trans (hle2.trans_eq hsum)

private lemma Icc_median_subset_of_compl_null {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {J : Set ℝ} (hJ : Convex ℝ J) (hμJ : μ Jᶜ = 0) :
    Set.Icc (lowerMedian μ) (upperMedian μ) ⊆ J := by
  have h_pos_low : 0 < μ (Set.Iic (lowerMedian μ)) := by
    have h1 : (1 / 2 : ℝ) ≤ μ.real (Set.Iic (lowerMedian μ)) := by
      rw [measureReal_Iic_eq_cdf]
      exact half_le_cdf_lowerMedian μ
    rw [measureReal_def] at h1
    by_contra h0
    have h0' : μ (Set.Iic (lowerMedian μ)) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
    simp [h0'] at h1
    norm_num at h1
  have h_pos_upp : 0 < μ (Set.Ici (upperMedian μ)) := by
    have h1 : (1 / 2 : ℝ) ≤ μ.real (Set.Ici (upperMedian μ)) :=
      (le_upperMedian_iff (μ := μ) (upperMedian μ)).mp le_rfl
    rw [measureReal_def] at h1
    by_contra h0
    have h0' : μ (Set.Ici (upperMedian μ)) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
    simp [h0'] at h1
    norm_num at h1
  have h_inter_low : (J ∩ Set.Iic (lowerMedian μ)).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hsub : Set.Iic (lowerMedian μ) ⊆ Jᶜ := fun x hx hxJ =>
      Set.eq_empty_iff_forall_notMem.mp hemp x ⟨hxJ, hx⟩
    have hz : μ (Set.Iic (lowerMedian μ)) = 0 := measure_mono_null hsub hμJ
    exact absurd hz h_pos_low.ne'
  have h_inter_upp : (J ∩ Set.Ici (upperMedian μ)).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hsub : Set.Ici (upperMedian μ) ⊆ Jᶜ := fun x hx hxJ =>
      Set.eq_empty_iff_forall_notMem.mp hemp x ⟨hxJ, hx⟩
    have hz : μ (Set.Ici (upperMedian μ)) = 0 := measure_mono_null hsub hμJ
    exact absurd hz h_pos_upp.ne'
  rcases h_inter_low with ⟨x₀, hx₀J, hx₀_le⟩
  rcases h_inter_upp with ⟨x₁, hx₁J, hx₁_ge⟩
  intro z hz
  exact hJ.ordConnected.out hx₀J hx₁J ⟨hx₀_le.trans hz.1, hz.2.trans hx₁_ge⟩

private lemma measureReal_eq_of_subset_compl_null {μ : Measure ℝ}
    {A B J : Set ℝ} (hBA : B ⊆ A) (hAB : A \ B ⊆ Jᶜ) (hμJ : μ Jᶜ = 0) :
    μ.real B = μ.real A := by
  have hnull : μ (A \ B) = 0 := measure_mono_null hAB hμJ
  have h_eq : μ B = μ A := by
    rw [← sdiff_sdiff_eq_self hBA, measure_sdiff_null hnull]
  simp [measureReal_def, h_eq]

private lemma measureReal_le_of_downwardClosed_Iio {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {J L : Set ℝ} (hμJ : μ Jᶜ = 0) (hνJ : ν Jᶜ = 0)
    {u : ℝ} (hcdf : ∀ s < u, cdf ν s ≤ cdf μ s)
    (hLu : L ⊆ Set.Iio u)
    (hdown : ∀ x ∈ L, ∀ y ∈ J, y ≤ x → y ∈ L) :
    ν.real L ≤ μ.real L := by
  let L₀ : Set ℝ := {x : ℝ | ∃ y ∈ L, x ≤ y}
  have hL_sub : L ⊆ L₀ := fun x hx => ⟨x, hx, le_rfl⟩
  have hL₀_diff : L₀ \ L ⊆ Jᶜ := by
    intro x ⟨⟨y, hyL, hxy⟩, hxL⟩ hxJ
    exact hxL (hdown y hyL x hxJ hxy)
  have hμ_eq : μ.real L = μ.real L₀ :=
    measureReal_eq_of_subset_compl_null hL_sub hL₀_diff hμJ
  have hν_eq : ν.real L = ν.real L₀ :=
    measureReal_eq_of_subset_compl_null hL_sub hL₀_diff hνJ
  rw [hμ_eq, hν_eq]
  by_cases hne : L₀.Nonempty
  · have hL₀u : L₀ ⊆ Set.Iio u := by
      rintro x ⟨y, hyL, hxy⟩
      exact lt_of_le_of_lt hxy (hLu hyL)
    have hbdd : BddAbove L₀ := ⟨u, fun x hx => (hL₀u hx).le⟩
    set c := sSup L₀
    have hcu : c ≤ u := csSup_le hne fun x hx => (hL₀u hx).le
    by_cases hc : c ∈ L₀
    · have hL₀_eq : L₀ = Set.Iic c := by
        ext x
        constructor
        · intro hx
          exact le_csSup hbdd hx
        · intro hx
          rcases hc with ⟨y, hyL, hcy⟩
          exact ⟨y, hyL, hx.trans hcy⟩
      have hc_lt : c < u := hL₀u hc
      rw [hL₀_eq, measureReal_Iic_eq_cdf, measureReal_Iic_eq_cdf]
      exact hcdf c hc_lt
    · have hL₀_eq : L₀ = Set.Iio c := by
        ext x
        constructor
        · intro hx
          have hle : x ≤ c := le_csSup hbdd hx
          exact lt_of_le_of_ne hle fun heq => hc (heq ▸ hx)
        · intro hx
          rcases exists_lt_of_lt_csSup hne hx with ⟨y, hyL₀, hxy⟩
          rcases hyL₀ with ⟨z, hzL, hyz⟩
          exact ⟨z, hzL, hxy.le.trans hyz⟩
      rw [hL₀_eq]
      exact measureReal_Iio_le_of_cdf_le fun s hs => hcdf s (hs.trans_le hcu)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    simp

private lemma measureReal_Ici_le_of_cdf_le_Ico {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {u d : ℝ} (hud : u < d)
    (h : ∀ s, u ≤ s → s < d → cdf μ s ≤ cdf ν s) :
    ν.real (Set.Ici d) ≤ μ.real (Set.Ici d) := by
  have h_eq : Set.Iio d = ⋃ n : ℕ, Set.Iic (d - 1 / ((n : ℝ) + 1)) := by
    ext x
    simp only [Set.mem_Iio, Set.mem_iUnion, Set.mem_Iic]
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hx)
      exact ⟨n, by linarith⟩
    · rintro ⟨n, hn⟩
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (sub_pos.mpr hud)
  have tend_ν :
      Tendsto (fun n : ℕ => ν (Set.Iic (d - 1 / ((n : ℝ) + 1)))) atTop (𝓝 (ν (Set.Iio d))) := by
    rw [h_eq]
    refine tendsto_measure_iUnion_atTop fun m n hmn => Set.Iic_subset_Iic.mpr ?_
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hmn' : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hmn
    linarith [one_div_le_one_div_of_le hm_pos hmn']
  have tend_μ :
      Tendsto (fun n : ℕ => μ (Set.Iic (d - 1 / ((n : ℝ) + 1)))) atTop (𝓝 (μ (Set.Iio d))) := by
    rw [h_eq]
    refine tendsto_measure_iUnion_atTop fun m n hmn => Set.Iic_subset_Iic.mpr ?_
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hmn' : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hmn
    linarith [one_div_le_one_div_of_le hm_pos hmn']
  have hev : ∀ᶠ n : ℕ in atTop,
      μ (Set.Iic (d - 1 / ((n : ℝ) + 1))) ≤ ν (Set.Iic (d - 1 / ((n : ℝ) + 1))) := by
    refine eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
    rw [← ofReal_cdf μ, ← ofReal_cdf ν]
    refine ENNReal.ofReal_le_ofReal (h _ ?_ ?_)
    · have hN_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      have hn' : (N : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hn
      have hdiv : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := one_div_le_one_div_of_le hN_pos hn'
      linarith
    · have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  have hio_enn : μ (Set.Iio d) ≤ ν (Set.Iio d) :=
    le_of_tendsto_of_tendsto tend_μ tend_ν hev
  have hio : μ.real (Set.Iio d) ≤ ν.real (Set.Iio d) :=
    ENNReal.toReal_mono (measure_ne_top ν _) hio_enn
  have h1 := measureReal_Ici_add_measureReal_Iio (μ := μ) d
  have h2 := measureReal_Ici_add_measureReal_Iio (μ := ν) d
  linarith

private lemma measureReal_le_of_upwardClosed_Ioi {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {J R : Set ℝ} (hμJ : μ Jᶜ = 0) (hνJ : ν Jᶜ = 0)
    {u : ℝ} (hcdf : ∀ s ≥ u, cdf μ s ≤ cdf ν s)
    (hRu : R ⊆ Set.Ioi u)
    (hup : ∀ x ∈ R, ∀ y ∈ J, x ≤ y → y ∈ R) :
    ν.real R ≤ μ.real R := by
  let R₀ : Set ℝ := {x : ℝ | ∃ y ∈ R, y ≤ x}
  have hR_sub : R ⊆ R₀ := fun x hx => ⟨x, hx, le_rfl⟩
  have hR₀_diff : R₀ \ R ⊆ Jᶜ := by
    intro x ⟨⟨y, hyR, hyx⟩, hxR⟩ hxJ
    exact hxR (hup y hyR x hxJ hyx)
  have hμ_eq : μ.real R = μ.real R₀ := by
    have hnull : μ (R₀ \ R) = 0 := measure_mono_null hR₀_diff hμJ
    have h_eq : μ R = μ R₀ := by rw [← sdiff_sdiff_eq_self hR_sub, measure_sdiff_null hnull]
    simp [measureReal_def, h_eq]
  have hν_eq : ν.real R = ν.real R₀ := by
    have hnull : ν (R₀ \ R) = 0 := measure_mono_null hR₀_diff hνJ
    have h_eq : ν R = ν R₀ := by rw [← sdiff_sdiff_eq_self hR_sub, measure_sdiff_null hnull]
    simp [measureReal_def, h_eq]
  rw [hμ_eq, hν_eq]
  by_cases hne : R₀.Nonempty
  · have hR₀u : R₀ ⊆ Set.Ioi u := by
      rintro x ⟨y, hyR, hyx⟩
      exact lt_of_lt_of_le (hRu hyR) hyx
    have hbdd : BddBelow R₀ := ⟨u, fun x hx => (hR₀u hx).le⟩
    set d := sInf R₀
    have hud : u ≤ d := le_csInf hne fun x hx => (hR₀u hx).le
    by_cases hd : d ∈ R₀
    · have hR₀_eq : R₀ = Set.Ici d := by
        ext x
        constructor
        · intro hx
          exact csInf_le hbdd hx
        · intro hx
          rcases hd with ⟨y, hyR, hyd⟩
          exact ⟨y, hyR, hyd.trans hx⟩
      have hd_gt : u < d := hR₀u hd
      rw [hR₀_eq]
      exact measureReal_Ici_le_of_cdf_le_Ico hd_gt fun s hs _ => hcdf s hs
    · have hR₀_eq : R₀ = Set.Ioi d := by
        ext x
        constructor
        · intro hx
          have hle : d ≤ x := csInf_le hbdd hx
          exact lt_of_le_of_ne hle fun heq => hd (heq ▸ hx)
        · intro hx
          rcases exists_lt_of_csInf_lt hne hx with ⟨y, hyR₀, hyx⟩
          rcases hyR₀ with ⟨z, hzR, hzy⟩
          exact ⟨z, hzR, hzy.trans hyx.le⟩
      rw [hR₀_eq]
      exact measureReal_Ioi_le_of_cdf_le (hcdf d hud)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    simp

private lemma half_le_map_Ici_of_sublevel_convex {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {a_μ b_μ a_ν b_ν : ℝ}
    (hmed_μ : ∀ M : ℝ, IsMedian μ M ↔ M ∈ Set.Icc a_μ b_μ)
    (hmed_ν : ∀ M : ℝ, IsMedian ν M ↔ M ∈ Set.Icc a_ν b_ν)
    (ha : a_μ ≤ a_ν) (hb : b_ν ≤ b_μ)
    (h1a : ∀ t < a_ν, cdf ν t ≤ cdf μ t)
    (h1b : ∀ t ≥ b_ν, cdf μ t ≤ cdf ν t)
    {J : Set ℝ} (hJ : Convex ℝ J) (hμJ : μ Jᶜ = 0) (hνJ : ν Jᶜ = 0)
    {φ : ℝ → ℝ} (hφμ : AEMeasurable φ μ) (hφν : AEMeasurable φ ν)
    {m : ℝ} (hconv : Convex ℝ {x ∈ J | φ x < m})
    (hm : (1 / 2 : ℝ) ≤ (ν.map φ).real (Set.Ici m)) :
    (1 / 2 : ℝ) ≤ (μ.map φ).real (Set.Ici m) := by
  let I : Set ℝ := {x ∈ J | φ x < m}
  let S : Set ℝ := {x ∈ J | m ≤ φ x}
  have hS_eq_μ : μ.real S = (μ.map φ).real (Set.Ici m) := by
    have hmap : μ.real (φ ⁻¹' Set.Ici m) = (μ.map φ).real (Set.Ici m) := by
      simp only [measureReal_def, Measure.map_apply_of_aemeasurable hφμ measurableSet_Ici]
    rw [← hmap]
    exact measureReal_eq_of_subset_compl_null
      (fun _ hx => hx.2) (fun _ ⟨hx1, hx2⟩ hxJ => hx2 ⟨hxJ, hx1⟩) hμJ
  have hS_eq_ν : ν.real S = (ν.map φ).real (Set.Ici m) := by
    have hmap : ν.real (φ ⁻¹' Set.Ici m) = (ν.map φ).real (Set.Ici m) := by
      simp only [measureReal_def, Measure.map_apply_of_aemeasurable hφν measurableSet_Ici]
    rw [← hmap]
    exact measureReal_eq_of_subset_compl_null
      (fun _ hx => hx.2) (fun _ ⟨hx1, hx2⟩ hxJ => hx2 ⟨hxJ, hx1⟩) hνJ
  rw [← hS_eq_μ]
  rw [← hS_eq_ν] at hm
  have hIcc_μ : Set.Icc a_μ b_μ ⊆ J := by
    rw [← lowerMedian_eq_of_isMedian_iff hmed_μ, ← upperMedian_eq_of_isMedian_iff hmed_μ]
    exact Icc_median_subset_of_compl_null hJ hμJ
  by_cases hsub : Set.Icc a_μ b_μ ⊆ I
  · have hIcc_ν : Set.Icc a_ν b_ν ⊆ I :=
      fun _ hx => hsub ⟨ha.trans hx.1, hx.2.trans hb⟩
    have hab_ν : a_ν ≤ b_ν := by
      rw [← lowerMedian_eq_of_isMedian_iff hmed_ν, ← upperMedian_eq_of_isMedian_iff hmed_ν]
      exact lowerMedian_le_upperMedian
    have ha_ν_mem : a_ν ∈ I := hIcc_ν ⟨le_rfl, hab_ν⟩
    have hb_ν_mem : b_ν ∈ I := hIcc_ν ⟨hab_ν, le_rfl⟩
    let L : Set ℝ := {x ∈ S | x < a_ν}
    let R : Set ℝ := {x ∈ S | b_ν < x}
    have hS_union : S = L ∪ R := by
      ext x
      constructor
      · intro hx
        by_contra hnot
        simp only [L, R, Set.mem_union, Set.mem_ofPred_eq, not_or, not_and, not_lt] at hnot
        have hxI : x ∈ I := hIcc_ν ⟨hnot.1 hx, hnot.2 hx⟩
        exact absurd hxI.2 (not_lt.mpr hx.2)
      · rintro (hx | hx) <;> exact hx.1
    have hL_le : ν.real L ≤ μ.real L := by
      refine measureReal_le_of_downwardClosed_Iio hμJ hνJ h1a
        (fun _ hx => hx.2) (fun x hx y hyJ hyx => ?_)
      refine ⟨⟨hyJ, ?_⟩, hyx.trans_lt hx.2⟩
      by_contra hlt
      have hyI : y ∈ I := ⟨hyJ, not_le.mp hlt⟩
      have hxI : x ∈ I := hconv.ordConnected.out hyI ha_ν_mem ⟨hyx, hx.2.le⟩
      exact absurd hxI.2 (not_lt.mpr hx.1.2)
    have hR_le : ν.real R ≤ μ.real R := by
      refine measureReal_le_of_upwardClosed_Ioi hμJ hνJ h1b
        (fun _ hx => hx.2) (fun x hx y hyJ hxy => ?_)
      refine ⟨⟨hyJ, ?_⟩, hx.2.trans_le hxy⟩
      by_contra hlt
      have hyI : y ∈ I := ⟨hyJ, not_le.mp hlt⟩
      have hxI : x ∈ I := hconv.ordConnected.out hb_ν_mem hyI ⟨hx.2.le, hxy⟩
      exact absurd hxI.2 (not_lt.mpr hx.1.2)
    have h_split : ∀ (ρ : Measure ℝ) [IsProbabilityMeasure ρ],
        ρ.real S = ρ.real L + ρ.real R := by
      intro ρ _
      let L₀ : Set ℝ := Set.Iio a_ν
      have h_L_meas : L = (L ∪ R) ∩ L₀ := by
        ext x
        simp only [L, R, L₀, Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq, Set.mem_Iio]
        constructor
        · intro h; exact ⟨Or.inl h, h.2⟩
        · rintro ⟨h1 | h2, hlt⟩
          · exact h1
          · exfalso; linarith [h2.2, hlt]
      have h_R_meas : R = (L ∪ R) \ L₀ := by
        ext x
        simp only [L, R, L₀, Set.mem_sdiff, Set.mem_union, Set.mem_ofPred_eq, Set.mem_Iio, not_lt]
        constructor
        · intro h; exact ⟨Or.inr h, hab_ν.trans h.2.le⟩
        · rintro ⟨h1 | h2, hge⟩
          · exfalso; linarith [h1.2]
          · exact h2
      have hpart := measure_inter_add_sdiff (L ∪ R) (measurableSet_Iio : MeasurableSet L₀) (μ := ρ)
      rw [← h_L_meas, ← h_R_meas] at hpart
      have h_top1 : ρ L ≠ ⊤ := measure_ne_top ρ _
      have h_top2 : ρ R ≠ ⊤ := measure_ne_top ρ _
      rw [hS_union, measureReal_def, measureReal_def, measureReal_def]
      simpa [← ENNReal.toReal_add h_top1 h_top2] using congrArg ENNReal.toReal hpart.symm
    have h_split_μ := h_split μ
    have h_split_ν := h_split ν
    linarith
  · rw [Set.not_subset] at hsub
    rcases hsub with ⟨z₀, hz₀_med, hz₀_notI⟩
    have hz₀J : z₀ ∈ J := hIcc_μ hz₀_med
    have h_dich : (∀ x ∈ I, x < z₀) ∨ (∀ x ∈ I, z₀ < x) := by
      by_contra hnot
      push Not at hnot
      rcases hnot with ⟨⟨x₁, hx₁I, hx₁_ge⟩, ⟨x₂, hx₂I, hx₂_le⟩⟩
      have hx₁_gt : z₀ < x₁ := lt_of_le_of_ne hx₁_ge fun heq => hz₀_notI (heq ▸ hx₁I)
      have hx₂_lt : x₂ < z₀ := lt_of_le_of_ne hx₂_le fun heq => hz₀_notI (heq.symm ▸ hx₂I)
      exact hz₀_notI (hconv.ordConnected.out hx₂I hx₁I ⟨hx₂_lt.le, hx₁_gt.le⟩)
    have hmed_z₀ : IsMedian μ z₀ := (hmed_μ z₀).mpr hz₀_med
    rcases h_dich with hleft | hright
    · have hsub_S : Set.Ici z₀ ∩ J ⊆ S := by
        intro x ⟨hx_ge, hxJ⟩
        refine ⟨hxJ, ?_⟩
        by_contra hlt
        have hxI : x ∈ I := ⟨hxJ, not_le.mp hlt⟩
        exact absurd (hleft x hxI) (not_lt.mpr hx_ge)
      have heq_μ : μ.real (Set.Ici z₀ ∩ J) = μ.real (Set.Ici z₀) :=
        measureReal_eq_of_subset_compl_null
          Set.inter_subset_left (fun _ ⟨h1, h2⟩ hxJ => h2 ⟨h1, hxJ⟩) hμJ
      have hle_S : μ.real (Set.Ici z₀) ≤ μ.real S := by
        rw [← heq_μ]
        exact measureReal_mono hsub_S (measure_ne_top μ _)
      exact hmed_z₀.half_le_Ici.trans hle_S
    · have hsub_S : Set.Iic z₀ ∩ J ⊆ S := by
        intro x ⟨hx_le, hxJ⟩
        refine ⟨hxJ, ?_⟩
        by_contra hlt
        have hxI : x ∈ I := ⟨hxJ, not_le.mp hlt⟩
        exact absurd (hright x hxI) (not_lt.mpr hx_le)
      have heq_μ : μ.real (Set.Iic z₀ ∩ J) = μ.real (Set.Iic z₀) :=
        measureReal_eq_of_subset_compl_null
          Set.inter_subset_left (fun _ ⟨h1, h2⟩ hxJ => h2 ⟨h1, hxJ⟩) hμJ
      have hle_S : μ.real (Set.Iic z₀) ≤ μ.real S := by
        rw [← heq_μ]
        exact measureReal_mono hsub_S (measure_ne_top μ _)
      exact hmed_z₀.half_le_Iic.trans hle_S

end Helpers

section DirectTheorems

/-- **Marshall's Quasiconvex Extension (`main.tex:149`) and Spiegelman's Direct Part
(`main.tex:49-60`)**: under common median interval `[a, b]` and tail conditions `(1a)` and `(1b)`,
for any measurable quasiconvex function `φ` on a convex set `J` supporting `μ` and `ν`, and any
`p ∈ [0, 1]`, there exists `q ∈ [0, 1]` (namely `q = 0`) such that
`q-med φ(X) ≥ p-med φ(Y)`. -/
theorem direct_theorem_quasiconvex {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {a b : ℝ}
    (hmed_μ : ∀ M : ℝ, IsMedian μ M ↔ M ∈ Set.Icc a b)
    (hmed_ν : ∀ M : ℝ, IsMedian ν M ↔ M ∈ Set.Icc a b)
    (h1a : ∀ t ≤ a, cdf ν t ≤ cdf μ t)
    (h1b : ∀ t ≥ b, cdf μ t ≤ cdf ν t)
    {J : Set ℝ} (hJ : Convex ℝ J) (hμJ : μ Jᶜ = 0) (hνJ : ν Jᶜ = 0)
    {φ : ℝ → ℝ} (hφμ : AEMeasurable φ μ) (hφν : AEMeasurable φ ν)
    (hφ : ∀ c : ℝ, Convex ℝ {x ∈ J | φ x < c})
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ∃ q ∈ Set.Icc (0 : ℝ) 1, pMedian (ν.map φ) p ≤ pMedian (μ.map φ) q := by
  refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
  rw [pMedian_zero]
  have hp_med : IsMedian (ν.map φ) (pMedian (ν.map φ) p) := isMedian_pMedian hp
  have hm_ge : (1 / 2 : ℝ) ≤ (ν.map φ).real (Set.Ici (pMedian (ν.map φ) p)) :=
    hp_med.half_le_Ici
  have hm_μ : (1 / 2 : ℝ) ≤ (μ.map φ).real (Set.Ici (pMedian (ν.map φ) p)) :=
    half_le_map_Ici_of_sublevel_convex hmed_μ hmed_ν le_rfl le_rfl
      (fun t ht => h1a t ht.le) h1b hJ hμJ hνJ hφμ hφν (hφ _) hm_ge
  exact (le_upperMedian_iff (μ := μ.map φ) (pMedian (ν.map φ) p)).mpr hm_μ

/-- **Spiegelman's Direct Theorem (`main.tex:49-60`)**: for probability distributions `μ` and `ν`
with common median interval `[a, b]` satisfying `(1a)` (`t ≤ a → cdf ν t ≤ cdf μ t`) and `(1b)`
(`t ≥ b → cdf μ t ≤ cdf ν t`), and any measurable convex function `φ` on a convex set `J`
supporting both `μ` and `ν`, for every `p ∈ [0, 1]` there exists `q ∈ [0, 1]` such that
`pMedian (ν.map φ) p ≤ pMedian (μ.map φ) q`. -/
theorem direct_theorem {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {a b : ℝ}
    (hmed_μ : ∀ M : ℝ, IsMedian μ M ↔ M ∈ Set.Icc a b)
    (hmed_ν : ∀ M : ℝ, IsMedian ν M ↔ M ∈ Set.Icc a b)
    (h1a : ∀ t ≤ a, cdf ν t ≤ cdf μ t)
    (h1b : ∀ t ≥ b, cdf μ t ≤ cdf ν t)
    {J : Set ℝ} (hμJ : μ Jᶜ = 0) (hνJ : ν Jᶜ = 0)
    {φ : ℝ → ℝ} (hφμ : AEMeasurable φ μ) (hφν : AEMeasurable φ ν) (hφ : ConvexOn ℝ J φ)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ∃ q ∈ Set.Icc (0 : ℝ) 1, pMedian (ν.map φ) p ≤ pMedian (μ.map φ) q :=
  direct_theorem_quasiconvex hmed_μ hmed_ν h1a h1b hφ.1 hμJ hνJ hφμ hφν
    (convex_sublevel_lt_of_convexOn hφ) hp

/-- Random-variable formulation of **Spiegelman's Direct Theorem (`main.tex:49-60`)** for
`AEMeasurable` random variables `X, Y : Ω → ℝ` on a probability space `(Ω, P)`. -/
theorem direct_theorem_rv {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    {a b : ℝ}
    (hmed_X : ∀ M : ℝ, IsRVMedian P X M ↔ M ∈ Set.Icc a b)
    (hmed_Y : ∀ M : ℝ, IsRVMedian P Y M ↔ M ∈ Set.Icc a b)
    (h1a : ∀ t ≤ a, cdf (P.map Y) t ≤ cdf (P.map X) t)
    (h1b : ∀ t ≥ b, cdf (P.map X) t ≤ cdf (P.map Y) t)
    {J : Set ℝ} (hXJ : P (X ⁻¹' Jᶜ) = 0) (hYJ : P (Y ⁻¹' Jᶜ) = 0)
    {φ : ℝ → ℝ} (hφ : ConvexOn ℝ J φ) (hφ_meas : Measurable φ)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ∃ q ∈ Set.Icc (0 : ℝ) 1, rvPMedian P (φ ∘ Y) p ≤ rvPMedian P (φ ∘ X) q := by
  have hmed_μ : ∀ M : ℝ, IsMedian (P.map X) M ↔ M ∈ Set.Icc a b := fun M =>
    (isRVMedian_iff_isMedian_map P hX M).symm.trans (hmed_X M)
  have hmed_ν : ∀ M : ℝ, IsMedian (P.map Y) M ↔ M ∈ Set.Icc a b := fun M =>
    (isRVMedian_iff_isMedian_map P hY M).symm.trans (hmed_Y M)
  have hμJ : (P.map X) Jᶜ = 0 := by
    rw [Measure.map_apply_of_aemeasurable hX hφ.1.ordConnected.measurableSet.compl]
    exact hXJ
  have hνJ : (P.map Y) Jᶜ = 0 := by
    rw [Measure.map_apply_of_aemeasurable hY hφ.1.ordConnected.measurableSet.compl]
    exact hYJ
  have hφμ : AEMeasurable φ (P.map X) := hφ_meas.aemeasurable
  have hφν : AEMeasurable φ (P.map Y) := hφ_meas.aemeasurable
  rcases direct_theorem hmed_μ hmed_ν h1a h1b hμJ hνJ hφμ hφν hφ hp with ⟨q, hq, hle⟩
  refine ⟨q, hq, ?_⟩
  simpa only [rvPMedian_eq, ← AEMeasurable.map_map_of_aemeasurable hφ_meas.aemeasurable hX,
    ← AEMeasurable.map_map_of_aemeasurable hφ_meas.aemeasurable hY] using hle

/-- **Sharp Equal-`p` Direct Theorem for Continuous Convex Functions**: when `φ` is both convex
and continuous on `J` (e.g., convex on an open interval or on all of `ℝ`), BOTH endpoints of the
median interval satisfy `lowerMedian (ν.map φ) ≤ lowerMedian (μ.map φ)` and
`upperMedian (ν.map φ) ≤ upperMedian (μ.map φ)`, so `q = p` holds for **every** `p ∈ [0, 1]`,
without assuming monotonicity on `[a, b]` or `p ≤ 1 / 2`. -/
theorem direct_theorem_continuous_convex {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {a b : ℝ}
    (hmed_μ : ∀ M : ℝ, IsMedian μ M ↔ M ∈ Set.Icc a b)
    (hmed_ν : ∀ M : ℝ, IsMedian ν M ↔ M ∈ Set.Icc a b)
    (h1a : ∀ t ≤ a, cdf ν t ≤ cdf μ t)
    (h1b : ∀ t ≥ b, cdf μ t ≤ cdf ν t)
    {J : Set ℝ} (hμJ : μ Jᶜ = 0) (hνJ : ν Jᶜ = 0)
    {φ : ℝ → ℝ} (hφμ : AEMeasurable φ μ) (hφν : AEMeasurable φ ν)
    (hφ : ConvexOn ℝ J φ) (hφ_cont : ContinuousOn φ J)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    pMedian (ν.map φ) p ≤ pMedian (μ.map φ) p := by
  have h_upp : upperMedian (ν.map φ) ≤ upperMedian (μ.map φ) := by
    have hm_ge : (1 / 2 : ℝ) ≤ (ν.map φ).real (Set.Ici (pMedian (ν.map φ) 0)) :=
      (isMedian_pMedian ⟨le_rfl, zero_le_one⟩).half_le_Ici
    have hm_μ := half_le_map_Ici_of_sublevel_convex hmed_μ hmed_ν le_rfl le_rfl
      (fun t ht => h1a t ht.le) h1b hφ.1 hμJ hνJ hφμ hφν
      (convex_sublevel_lt_of_convexOn hφ _) hm_ge
    rw [pMedian_zero] at hm_μ
    exact (le_upperMedian_iff (μ := μ.map φ) (upperMedian (ν.map φ))).mpr hm_μ
  have h_low : lowerMedian (ν.map φ) ≤ lowerMedian (μ.map φ) := by
    set m := lowerMedian (μ.map φ)
    have hm_μ : (1 / 2 : ℝ) ≤ (μ.map φ).real (Set.Iic m) := by
      rw [measureReal_Iic_eq_cdf]
      exact half_le_cdf_lowerMedian (μ.map φ)
    let Im : Set ℝ := {x ∈ J | φ x ≤ m}
    have hIm_eq_μ : μ.real Im = (μ.map φ).real (Set.Iic m) := by
      have hmap : μ.real (φ ⁻¹' Set.Iic m) = (μ.map φ).real (Set.Iic m) := by
        simp only [measureReal_def, Measure.map_apply_of_aemeasurable hφμ measurableSet_Iic]
      rw [← hmap]
      exact measureReal_eq_of_subset_compl_null
        (fun _ hx => hx.2) (fun _ ⟨hx1, hx2⟩ hxJ => hx2 ⟨hxJ, hx1⟩) hμJ
    have hIm_eq_ν : ν.real Im = (ν.map φ).real (Set.Iic m) := by
      have hmap : ν.real (φ ⁻¹' Set.Iic m) = (ν.map φ).real (Set.Iic m) := by
        simp only [measureReal_def, Measure.map_apply_of_aemeasurable hφν measurableSet_Iic]
      rw [← hmap]
      exact measureReal_eq_of_subset_compl_null
        (fun _ hx => hx.2) (fun _ ⟨hx1, hx2⟩ hxJ => hx2 ⟨hxJ, hx1⟩) hνJ
    have hm_μ' : (1 / 2 : ℝ) ≤ μ.real Im := hIm_eq_μ.symm ▸ hm_μ
    have hIm_conv : Convex ℝ Im := convex_sublevel_le_of_convexOn hφ m
    have hIcc_J : Set.Icc a b ⊆ J := by
      rw [← lowerMedian_eq_of_isMedian_iff hmed_μ, ← upperMedian_eq_of_isMedian_iff hmed_μ]
      exact Icc_median_subset_of_compl_null hφ.1 hμJ
    have hab : a ≤ b := by
      rw [← lowerMedian_eq_of_isMedian_iff hmed_μ, ← upperMedian_eq_of_isMedian_iff hmed_μ]
      exact lowerMedian_le_upperMedian
    have h_inter : (Im ∩ Set.Icc a b).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      have h_dich : (∀ x ∈ Im, x < a) ∨ (∀ x ∈ Im, b < x) := by
        by_contra hnot
        push Not at hnot
        rcases hnot with ⟨⟨x₁, hx₁, hx₁_ge⟩, ⟨x₂, hx₂, hx₂_le⟩⟩
        by_cases hx₁_le : x₁ ≤ b
        · exact Set.eq_empty_iff_forall_notMem.mp hemp x₁ ⟨hx₁, hx₁_ge, hx₁_le⟩
        · have hx₁_gt : b < x₁ := not_le.mp hx₁_le
          by_cases hx₂_ge : a ≤ x₂
          · exact Set.eq_empty_iff_forall_notMem.mp hemp x₂ ⟨hx₂, hx₂_ge, hx₂_le⟩
          · have hx₂_lt : x₂ < a := not_le.mp hx₂_ge
            exact Set.eq_empty_iff_forall_notMem.mp hemp a
              ⟨hIm_conv.ordConnected.out hx₂ hx₁ ⟨hx₂_lt.le, hx₁_gt.le.trans' hab⟩,
                le_rfl, hab⟩
      have ha_J : a ∈ J := hIcc_J ⟨le_rfl, hab⟩
      have hb_J : b ∈ J := hIcc_J ⟨hab, le_rfl⟩
      rcases h_dich with hleft | hright
      · have ha_not_Im : a ∉ Im := fun haI => lt_irrefl a (hleft a haI)
        have hlt_a : m < φ a := by
          by_contra hle
          exact ha_not_Im ⟨ha_J, not_lt.mp hle⟩
        have hev : ∀ᶠ x in 𝓝[J] a, m < φ x :=
          (hφ_cont a ha_J).eventually (Ioi_mem_nhds hlt_a)
        rcases Metric.mem_nhdsWithin_iff.mp hev with ⟨δ, hδ, hsub⟩
        have h_sub_Iic : Im ⊆ Set.Iic (a - δ) := by
          intro x hxIm
          have hx_lt : x < a := hleft x hxIm
          by_contra hnot
          have hx_gt : a - δ < x := not_le.mp hnot
          have hx_ball : x ∈ Metric.ball a δ := by
            rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hx_lt)]
            linarith
          exact absurd (hsub ⟨hx_ball, hxIm.1⟩) (not_lt.mpr hxIm.2)
        have h_lt_half : μ.real Im < (1 / 2 : ℝ) := by
          have h1 : μ.real Im ≤ μ.real (Set.Iic (a - δ)) :=
            measureReal_mono h_sub_Iic (measure_ne_top μ _)
          rw [measureReal_Iic_eq_cdf] at h1
          have h2 : cdf μ (a - δ) < (1 / 2 : ℝ) := by
            rw [← lt_lowerMedian_iff, lowerMedian_eq_of_isMedian_iff hmed_μ]
            linarith
          exact h1.trans_lt h2
        linarith
      · have hb_not_Im : b ∉ Im := fun hbI => lt_irrefl b (hright b hbI)
        have hlt_b : m < φ b := by
          by_contra hle
          exact hb_not_Im ⟨hb_J, not_lt.mp hle⟩
        have hev : ∀ᶠ x in 𝓝[J] b, m < φ x :=
          (hφ_cont b hb_J).eventually (Ioi_mem_nhds hlt_b)
        rcases Metric.mem_nhdsWithin_iff.mp hev with ⟨δ, hδ, hsub⟩
        have h_sub_Ici : Im ⊆ Set.Ici (b + δ) := by
          intro x hxIm
          have hx_gt : b < x := hright x hxIm
          by_contra hnot
          have hx_lt : x < b + δ := not_le.mp hnot
          have hx_ball : x ∈ Metric.ball b δ := by
            rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hx_gt)]
            linarith
          exact absurd (hsub ⟨hx_ball, hxIm.1⟩) (not_lt.mpr hxIm.2)
        have h_lt_half : μ.real Im < (1 / 2 : ℝ) := by
          have h1 : μ.real Im ≤ μ.real (Set.Ici (b + δ)) :=
            measureReal_mono h_sub_Ici (measure_ne_top μ _)
          have h2 : μ.real (Set.Ici (b + δ)) < (1 / 2 : ℝ) := by
            rw [← upperMedian_lt_iff, upperMedian_eq_of_isMedian_iff hmed_μ]
            linarith
          exact h1.trans_lt h2
        linarith
    rcases h_inter with ⟨z₀, hz₀_Im, hz₀_med⟩
    let L : Set ℝ := {x ∈ J | x < z₀ ∧ x ∉ Im}
    let R : Set ℝ := {x ∈ J | z₀ < x ∧ x ∉ Im}
    have h_cdf_b : ∀ s < b, cdf ν s ≤ cdf μ s := by
      intro s hs
      by_cases hsa : s ≤ a
      · exact h1a s hsa
      · have hs_Ico : s ∈ Set.Ico a b := ⟨(not_le.mp hsa).le, hs⟩
        rw [cdf_eq_half_on_Ico hmed_μ hs_Ico, cdf_eq_half_on_Ico hmed_ν hs_Ico]
    have h_cdf_a : ∀ s ≥ a, cdf μ s ≤ cdf ν s := by
      intro s hs
      by_cases hsb : b ≤ s
      · exact h1b s hsb
      · have hs_Ico : s ∈ Set.Ico a b := ⟨hs, not_le.mp hsb⟩
        rw [cdf_eq_half_on_Ico hmed_μ hs_Ico, cdf_eq_half_on_Ico hmed_ν hs_Ico]
    have hL_le : ν.real L ≤ μ.real L := by
      refine measureReal_le_of_downwardClosed_Iio hμJ hνJ h_cdf_b
        (fun _ hx => hx.2.1.trans_le hz₀_med.2) (fun x hx y hyJ hyx => ?_)
      refine ⟨hyJ, hyx.trans_lt hx.2.1, fun hyIm => hx.2.2 ?_⟩
      exact hIm_conv.ordConnected.out hyIm hz₀_Im ⟨hyx, hx.2.1.le⟩
    have hR_le : ν.real R ≤ μ.real R := by
      refine measureReal_le_of_upwardClosed_Ioi hμJ hνJ h_cdf_a
        (fun _ hx => hz₀_med.1.trans_lt hx.2.1) (fun x hx y hyJ hxy => ?_)
      refine ⟨hyJ, hx.2.1.trans_le hxy, fun hyIm => hx.2.2 ?_⟩
      exact hIm_conv.ordConnected.out hz₀_Im hyIm ⟨hx.2.1.le, hxy⟩
    have h_split : ∀ (ρ : Measure ℝ) [IsProbabilityMeasure ρ],
        AEMeasurable φ ρ → ρ Jᶜ = 0 →
        ρ.real L + ρ.real R = 1 - (ρ.map φ).real (Set.Iic m) := by
      intro ρ _ hφρ hρJ
      let S : Set ℝ := φ ⁻¹' Set.Ioi m ∩ J
      have hS_eq : ρ.real S = (ρ.map φ).real (Set.Ioi m) := by
        have hmap : ρ.real (φ ⁻¹' Set.Ioi m) = (ρ.map φ).real (Set.Ioi m) := by
          simp only [measureReal_def, Measure.map_apply_of_aemeasurable hφρ measurableSet_Ioi]
        rw [← hmap]
        exact measureReal_eq_of_subset_compl_null
          Set.inter_subset_left (fun _ ⟨h1, h2⟩ hxJ => h2 ⟨h1, hxJ⟩) hρJ
      have hL_eq : L = S ∩ Set.Iio z₀ := by
        ext x
        simp only [L, S, Im, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioi,
          Set.mem_Iio, Set.mem_ofPred_eq, not_and, not_le]
        exact ⟨fun ⟨hxJ, hxlt, hnot⟩ => ⟨⟨hnot hxJ, hxJ⟩, hxlt⟩,
          fun ⟨⟨hm_lt, hxJ⟩, hxlt⟩ => ⟨hxJ, hxlt, fun _ => hm_lt⟩⟩
      have hR_eq : R = S \ Set.Iio z₀ := by
        ext x
        simp only [R, S, Im, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_preimage,
          Set.mem_Ioi, Set.mem_Iio, Set.mem_ofPred_eq, not_and, not_lt, not_le]
        constructor
        · rintro ⟨hxJ, hlt, hnot⟩
          exact ⟨⟨hnot hxJ, hxJ⟩, hlt.le⟩
        · rintro ⟨⟨hm_lt, hxJ⟩, hge⟩
          refine ⟨hxJ, lt_of_le_of_ne hge fun heq => ?_, fun _ => hm_lt⟩
          subst heq
          exact absurd hz₀_Im.2 (not_le.mpr hm_lt)
      have hpart := measure_inter_add_sdiff S (measurableSet_Iio : MeasurableSet (Set.Iio z₀))
        (μ := ρ)
      rw [← hL_eq, ← hR_eq] at hpart
      have htop1 : ρ L ≠ ⊤ := measure_ne_top ρ _
      have htop2 : ρ R ≠ ⊤ := measure_ne_top ρ _
      have hsum : ρ.real L + ρ.real R = ρ.real S := by
        simpa [measureReal_def, ← ENNReal.toReal_add htop1 htop2] using
          congrArg ENNReal.toReal hpart
      have hprob := measureReal_Iic_add_measureReal_Ioi (μ := ρ.map φ) m
      linarith
    have h_split_μ := h_split μ hφμ hμJ
    have h_split_ν := h_split ν hφν hνJ
    have hm_ν' : (1 / 2 : ℝ) ≤ (ν.map φ).real (Set.Iic m) := by linarith
    rwa [measureReal_Iic_eq_cdf, ← lowerMedian_le_iff] at hm_ν'
  rcases hp with ⟨hp0, hp1⟩
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  rw [pMedian_eq, pMedian_eq]
  gcongr

/-- **Equal-`p` Direct Theorem on Open Convex Domains**: if `J` is an open convex set supporting
`μ` and `ν` (e.g., an open interval `(c, d)` or `ℝ`), any `ConvexOn ℝ J φ` is automatically
continuous on `J`, so `q = p` holds for all `p ∈ [0, 1]` (`main.tex:57-62`). -/
theorem direct_theorem_open_convex {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {a b : ℝ}
    (hmed_μ : ∀ M : ℝ, IsMedian μ M ↔ M ∈ Set.Icc a b)
    (hmed_ν : ∀ M : ℝ, IsMedian ν M ↔ M ∈ Set.Icc a b)
    (h1a : ∀ t ≤ a, cdf ν t ≤ cdf μ t)
    (h1b : ∀ t ≥ b, cdf μ t ≤ cdf ν t)
    {J : Set ℝ} (hJ_open : IsOpen J) (hμJ : μ Jᶜ = 0) (hνJ : ν Jᶜ = 0)
    {φ : ℝ → ℝ} (hφμ : AEMeasurable φ μ) (hφν : AEMeasurable φ ν) (hφ : ConvexOn ℝ J φ)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    pMedian (ν.map φ) p ≤ pMedian (μ.map φ) p :=
  direct_theorem_continuous_convex hmed_μ hmed_ν h1a h1b hμJ hνJ hφμ hφν hφ
    (hφ.continuousOn hJ_open) hp

/-- **Equal-`p` Direct Theorem for Convex Functions on `ℝ`**: every `ConvexOn ℝ Set.univ φ` is
continuous on `ℝ`, so `pMedian (ν.map φ) p ≤ pMedian (μ.map φ) p` holds for all `p ∈ [0, 1]`. -/
theorem direct_theorem_univ_convex {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {a b : ℝ}
    (hmed_μ : ∀ M : ℝ, IsMedian μ M ↔ M ∈ Set.Icc a b)
    (hmed_ν : ∀ M : ℝ, IsMedian ν M ↔ M ∈ Set.Icc a b)
    (h1a : ∀ t ≤ a, cdf ν t ≤ cdf μ t)
    (h1b : ∀ t ≥ b, cdf μ t ≤ cdf ν t)
    {φ : ℝ → ℝ} (hφ : ConvexOn ℝ Set.univ φ)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    pMedian (ν.map φ) p ≤ pMedian (μ.map φ) p := by
  have hcont : Continuous φ := continuousOn_univ.mp (hφ.continuousOn isOpen_univ)
  exact direct_theorem_open_convex hmed_μ hmed_ν h1a h1b isOpen_univ (by simp) (by simp)
    hcont.measurable.aemeasurable hcont.measurable.aemeasurable hφ hp

/-- **Tomkins' Unconditional Median Inequality (`main.tex:72`)**: for any probability measure `μ`
on `ℝ`, any convex set `J` supporting `μ`, any measurable quasiconvex (in particular convex) `φ` on
`J`, and any `p ∈ [0, 1]`, there exists `q ∈ [0, 1]` such that
`φ (pMedian μ p) ≤ pMedian (μ.map φ) q`. -/
theorem tomkins_inequality_quasiconvex {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {J : Set ℝ} (hJ : Convex ℝ J) (hμJ : μ Jᶜ = 0)
    {φ : ℝ → ℝ} (hφμ : AEMeasurable φ μ)
    (hφ : ∀ c : ℝ, Convex ℝ {x ∈ J | φ x < c})
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ∃ q ∈ Set.Icc (0 : ℝ) 1, φ (pMedian μ p) ≤ pMedian (μ.map φ) q := by
  let m := pMedian μ p
  let ν := Measure.dirac m
  have hm_med : m ∈ Set.Icc (lowerMedian μ) (upperMedian μ) := pMedian_mem_Icc hp
  have hm_J : m ∈ J := Icc_median_subset_of_compl_null hJ hμJ hm_med
  have hmed_μ : ∀ M : ℝ, IsMedian μ M ↔ M ∈ Set.Icc (lowerMedian μ) (upperMedian μ) :=
    isMedian_iff_mem_Icc
  have hmed_ν : ∀ M : ℝ, IsMedian ν M ↔ M ∈ Set.Icc m m := by
    intro M
    simp only [ν, isMedian_iff, measureReal_def, Measure.dirac_apply' _ measurableSet_Ici,
      Measure.dirac_apply' _ measurableSet_Iic, Set.mem_Icc]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hm1 : m ∈ Set.Ici M
      · by_cases hm2 : m ∈ Set.Iic M
        · exact ⟨hm2, hm1⟩
        · simp [hm2] at h2
          norm_num at h2
      · simp [hm1] at h1
        norm_num at h1
    · rintro ⟨h1, h2⟩
      have hmM : m = M := le_antisymm h1 h2
      subst hmM
      norm_num
  have h1a : ∀ t < m, cdf ν t ≤ cdf μ t := by
    intro t ht
    have h0 : cdf ν t = 0 := by
      rw [← measureReal_Iic_eq_cdf]
      simp [ν, measureReal_def, Measure.dirac_apply' _ measurableSet_Iic, not_le.mpr ht]
    rw [h0]
    exact cdf_nonneg μ t
  have h1b : ∀ t ≥ m, cdf μ t ≤ cdf ν t := by
    intro t ht
    have h1 : cdf ν t = 1 := by
      rw [← measureReal_Iic_eq_cdf]
      simp [ν, measureReal_def, Measure.dirac_apply' _ measurableSet_Iic, ht]
    rw [h1]
    exact cdf_le_one μ t
  have hνJ : ν Jᶜ = 0 := by
    simp [ν, Measure.dirac_apply' _ hJ.ordConnected.measurableSet.compl, hm_J]
  have h_ae : φ =ᵐ[ν] fun _ => φ m := by
    rw [Filter.EventuallyEq, ae_iff]
    have hsub : {x | φ x ≠ φ m} ⊆ ({m} : Set ℝ)ᶜ := fun x hx hxm => by
      rw [Set.mem_singleton_iff] at hxm
      exact hx (congrArg φ hxm)
    refine measure_mono_null hsub ?_
    rw [Measure.dirac_apply' _ (measurableSet_singleton m).compl]
    simp
  have hφν : AEMeasurable φ ν := ⟨fun _ => φ m, measurable_const, h_ae⟩
  have h_map_ν : ν.map φ = Measure.dirac (φ m) := by
    rw [Measure.map_congr h_ae, Measure.map_const, measure_univ, one_smul]
  refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
  have hm_ge : (1 / 2 : ℝ) ≤ (ν.map φ).real (Set.Ici (φ m)) := by
    rw [h_map_ν, measureReal_def, Measure.dirac_apply' _ measurableSet_Ici]
    simp
    norm_num
  have hm_μ := half_le_map_Ici_of_sublevel_convex hmed_μ hmed_ν hm_med.1 hm_med.2
    h1a h1b hJ hμJ hνJ hφμ hφν (hφ _) hm_ge
  rw [pMedian_zero]
  exact (le_upperMedian_iff (μ := μ.map φ) (φ m)).mpr hm_μ

/-- **Tomkins' Unconditional Median Inequality (`main.tex:72`)** for convex functions `φ` on a
convex support `J`. -/
theorem tomkins_inequality {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {J : Set ℝ} (hμJ : μ Jᶜ = 0)
    {φ : ℝ → ℝ} (hφμ : AEMeasurable φ μ) (hφ : ConvexOn ℝ J φ)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ∃ q ∈ Set.Icc (0 : ℝ) 1, φ (pMedian μ p) ≤ pMedian (μ.map φ) q :=
  tomkins_inequality_quasiconvex hφ.1 hμJ hφμ (convex_sublevel_lt_of_convexOn hφ) hp

end DirectTheorems

section CounterexampleAndWitness

/-- **Counterexample to the literal closed-support `q = p` clause (`main.tex:62`)**:
when `φ` is only assumed convex on the closed support `J = [-1, 0]` of `μ` and `ν` (so it may be
discontinuous at the boundary point `0`), `μ` and `ν` can share the unique median interval
`[0, 0]`, satisfy `(1a)` and `(1b)`, and have `φ` monotonic on `[0, 0]` with `p = 1 / 2 ≤ 1 / 2`,
yet `pMedian (μ.map φ) (1 / 2) = 1 / 2 < 1 = pMedian (ν.map φ) (1 / 2)`. -/
theorem counterexample_closed_support_p_eq_half :
    ∃ (μ ν : Measure ℝ) (_ : IsProbabilityMeasure μ) (_ : IsProbabilityMeasure ν)
      (a b : ℝ) (J : Set ℝ) (φ : ℝ → ℝ),
      (∀ M : ℝ, IsMedian μ M ↔ M ∈ Set.Icc a b) ∧
      (∀ M : ℝ, IsMedian ν M ↔ M ∈ Set.Icc a b) ∧
      (∀ t ≤ a, cdf ν t ≤ cdf μ t) ∧
      (∀ t ≥ b, cdf μ t ≤ cdf ν t) ∧
      μ Jᶜ = 0 ∧ ν Jᶜ = 0 ∧
      ConvexOn ℝ J φ ∧
      MonotoneOn φ (Set.Icc a b) ∧
      AEMeasurable φ μ ∧ AEMeasurable φ ν ∧
      pMedian (μ.map φ) (1 / 2) < pMedian (ν.map φ) (1 / 2) := by
  let μ : Measure ℝ :=
    ((1 / 2 : ℝ≥0∞)) • volume.restrict (Set.Ioo (-1 : ℝ) 0) +
      ((1 / 2 : ℝ≥0∞)) • Measure.dirac (0 : ℝ)
  let ν : Measure ℝ := Measure.dirac (0 : ℝ)
  let J : Set ℝ := Set.Icc (-1 : ℝ) 0
  let φ : ℝ → ℝ := fun x => if x < 0 then 0 else 1
  have h_prob_μ : IsProbabilityMeasure μ := by
    constructor
    simp only [μ, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one, Measure.restrict_apply_univ,
      Real.volume_Ioo]
    norm_num
    exact ENNReal.inv_two_add_inv_two
  have h_prob_ν : IsProbabilityMeasure ν := inferInstance
  have h_vol_Iic_zero : (volume.restrict (Set.Ioo (-1 : ℝ) 0)) (Set.Iic (0 : ℝ)) = 1 := by
    rw [Measure.restrict_apply measurableSet_Iic]
    have heq : Set.Iic (0 : ℝ) ∩ Set.Ioo (-1 : ℝ) 0 = Set.Ioo (-1 : ℝ) 0 := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioo, and_iff_right_iff_imp]
      exact fun h => h.2.le
    rw [heq, Real.volume_Ioo]
    norm_num
  have h_μ_Iic_zero : μ (Set.Iic (0 : ℝ)) = 1 := by
    have h2 : (Measure.dirac (0 : ℝ)) (Set.Iic (0 : ℝ)) = 1 :=
      Measure.dirac_apply_of_mem (Set.mem_Iic.mpr le_rfl)
    simp [μ, h_vol_Iic_zero, h2, ENNReal.inv_two_add_inv_two]
  refine ⟨μ, ν, h_prob_μ, h_prob_ν, 0, 0, J, φ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- median interval of μ is [0, 0]
    intro M
    simp only [isMedian_iff, Set.mem_Icc]
    constructor
    · rintro ⟨h1, h2⟩
      constructor
      · by_contra hlt
        have hlt' : M < 0 := not_le.mp hlt
        have h_Iic : μ.real (Set.Iic M) < (1 / 2 : ℝ) := by
          have h0_not : (0 : ℝ) ∉ Set.Iic M := not_le.mpr hlt'
          have hdir : (Measure.dirac (0 : ℝ)) (Set.Iic M) = 0 := by
            rw [Measure.dirac_apply' _ measurableSet_Iic]
            simp [h0_not]
          have hvol_lt : ((volume.restrict (Set.Ioo (-1 : ℝ) 0)) (Set.Iic M)).toReal < 1 := by
            rw [Measure.restrict_apply measurableSet_Iic]
            have hsub : Set.Iic M ∩ Set.Ioo (-1 : ℝ) 0 ⊆ Set.Ioc (-1 : ℝ) M := fun x hx =>
              ⟨hx.2.1, hx.1⟩
            have hle : volume (Set.Iic M ∩ Set.Ioo (-1 : ℝ) 0) ≤ ENNReal.ofReal (M - (-1)) :=
              (measure_mono hsub).trans_eq (Real.volume_Ioc)
            have hlt_enn : volume (Set.Iic M ∩ Set.Ioo (-1 : ℝ) 0) < 1 :=
              hle.trans_lt (by
                rw [← ENNReal.ofReal_one]
                exact (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr (by linarith))
            exact (ENNReal.toReal_lt_toReal (ne_top_of_lt hlt_enn) ENNReal.one_ne_top).mpr hlt_enn
          simp only [μ, measureReal_def, add_apply, smul_apply, smul_eq_mul,
            hdir, mul_zero, add_zero]
          rw [ENNReal.toReal_mul]
          have hhalf : ((1 / 2 : ℝ≥0∞)).toReal = (1 / 2 : ℝ) := by norm_num
          rw [hhalf]
          linarith
        linarith
      · by_contra hgt
        have hgt' : 0 < M := not_le.mp hgt
        have h_Ici : μ.real (Set.Ici M) = 0 := by
          have h1' : (volume.restrict (Set.Ioo (-1 : ℝ) 0)) (Set.Ici M) = 0 := by
            rw [Measure.restrict_apply measurableSet_Ici]
            have hemp : Set.Ici M ∩ Set.Ioo (-1 : ℝ) 0 = ∅ := by
              ext x
              simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ioo, Set.mem_empty_iff_false,
                iff_false, not_and, not_lt]
              intro hxm _
              linarith
            rw [hemp, measure_empty]
          have h2' : (Measure.dirac (0 : ℝ)) (Set.Ici M) = 0 := by
            rw [Measure.dirac_apply' _ measurableSet_Ici]
            simp [not_le.mpr hgt']
          simp [μ, measureReal_def, h1', h2']
        linarith
    · rintro ⟨h1, h2⟩
      have hM : M = 0 := le_antisymm h2 h1
      subst hM
      constructor
      · have h_dirac : (1 / 2 : ℝ≥0∞) ≤ μ (Set.Ici (0 : ℝ)) := by
          simp [μ, Measure.dirac_apply' _ measurableSet_Ici]
        rw [measureReal_def]
        have := ENNReal.toReal_mono (measure_ne_top μ _) h_dirac
        simpa using this
      · rw [measureReal_def, h_μ_Iic_zero]
        norm_num
  · -- median interval of ν is [0, 0]
    intro M
    simp only [ν, isMedian_iff, measureReal_def, Measure.dirac_apply' _ measurableSet_Ici,
      Measure.dirac_apply' _ measurableSet_Iic, Set.mem_Icc]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hM1 : (0 : ℝ) ∈ Set.Ici M
      · by_cases hM2 : (0 : ℝ) ∈ Set.Iic M
        · exact ⟨hM2, hM1⟩
        · simp [hM2] at h2; norm_num at h2
      · simp [hM1] at h1; norm_num at h1
    · rintro ⟨h1, h2⟩
      have hM : M = 0 := le_antisymm h2 h1
      subst hM
      norm_num
  · -- (1a)
    intro t ht
    rcases lt_or_eq_of_le ht with hlt | rfl
    · have h0 : cdf ν t = 0 := by
        rw [← measureReal_Iic_eq_cdf]
        simp [ν, measureReal_def, Measure.dirac_apply' _ measurableSet_Iic, not_le.mpr hlt]
      rw [h0]
      exact cdf_nonneg μ t
    · rw [← measureReal_Iic_eq_cdf, ← measureReal_Iic_eq_cdf, measureReal_def, measureReal_def,
        h_μ_Iic_zero]
      simp [ν, Measure.dirac_apply' _ measurableSet_Iic]
  · -- (1b)
    intro t ht
    have h1 : cdf ν t = 1 := by
      rw [← measureReal_Iic_eq_cdf]
      simp [ν, measureReal_def, Measure.dirac_apply' _ measurableSet_Iic, ht]
    rw [h1]
    exact cdf_le_one μ t
  · -- μ Jᶜ = 0
    have h1 : (volume.restrict (Set.Ioo (-1 : ℝ) 0)) Jᶜ = 0 := by
      rw [Measure.restrict_apply measurableSet_Icc.compl]
      have hemp : Jᶜ ∩ Set.Ioo (-1 : ℝ) 0 = ∅ := by
        ext x
        simp only [J, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_Icc, Set.mem_Ioo,
          Set.mem_empty_iff_false, iff_false]
        exact fun ⟨h1, h2, h3⟩ => h1 ⟨h2.le, h3.le⟩
      rw [hemp, measure_empty]
    have h2 : (Measure.dirac (0 : ℝ)) Jᶜ = 0 := by
      rw [Measure.dirac_apply' _ measurableSet_Icc.compl]
      simp
    simp [μ, h1, h2]
  · -- ν Jᶜ = 0
    rw [Measure.dirac_apply' _ measurableSet_Icc.compl]
    simp
  · -- ConvexOn ℝ J φ
    refine ⟨convex_Icc (-1) 0, fun x hx y hy a b ha hb hab => ?_⟩
    simp only [smul_eq_mul]
    by_cases hlt : a * x + b * y < 0
    · have hφ_nn : ∀ z, 0 ≤ φ z := fun z => by dsimp [φ]; split_ifs <;> norm_num
      have h0 : φ (a * x + b * y) = 0 := by dsimp [φ]; split_ifs; rfl
      rw [h0]
      exact add_nonneg (mul_nonneg ha (hφ_nn x)) (mul_nonneg hb (hφ_nn y))
    · have hge : 0 ≤ a * x + b * y := not_lt.mp hlt
      have hle : a * x + b * y ≤ 0 := by
        have hx0 : x ≤ 0 := hx.2
        have hy0 : y ≤ 0 := hy.2
        nlinarith
      have heq0 : a * x + b * y = 0 := le_antisymm hle hge
      have hax : a = 0 ∨ x = 0 := by
        by_contra hnot
        push Not at hnot
        have ha_pos : 0 < a := lt_of_le_of_ne ha hnot.1.symm
        have hx_neg : x < 0 := lt_of_le_of_ne hx.2 hnot.2
        nlinarith [hx.2, hy.2]
      have hby : b = 0 ∨ y = 0 := by
        by_contra hnot
        push Not at hnot
        have hb_pos : 0 < b := lt_of_le_of_ne hb hnot.1.symm
        have hy_neg : y < 0 := lt_of_le_of_ne hy.2 hnot.2
        nlinarith [hx.2, hy.2]
      have h1 : φ (a * x + b * y) = 1 := by dsimp [φ]; split_ifs; rfl
      rw [h1]
      dsimp [φ]
      rcases hax with rfl | rfl <;> rcases hby with rfl | rfl <;> split_ifs <;> linarith
  · -- MonotoneOn φ (Set.Icc 0 0)
    intro x hx y hy _
    have hx0 : x = 0 := le_antisymm hx.2 hx.1
    have hy0 : y = 0 := le_antisymm hy.2 hy.1
    subst hx0 hy0
    exact le_rfl
  · -- AEMeasurable φ μ
    exact (Measurable.ite measurableSet_Iio measurable_const measurable_const).aemeasurable
  · -- AEMeasurable φ ν
    exact (Measurable.ite measurableSet_Iio measurable_const measurable_const).aemeasurable
  · -- pMedian (μ.map φ) (1 / 2) < pMedian (ν.map φ) (1 / 2)
    have hφ_meas : Measurable φ :=
      Measurable.ite measurableSet_Iio measurable_const measurable_const
    have h_map_ν : ν.map φ = Measure.dirac (1 : ℝ) := by
      rw [Measure.map_dirac' hφ_meas]
      simp [φ]
    rw [h_map_ν, pMedian_dirac]
    have hmed_map : ∀ M : ℝ, IsMedian (μ.map φ) M ↔ M ∈ Set.Icc (0 : ℝ) 1 := by
      intro M
      simp only [isMedian_iff, measureReal_def, Measure.map_apply hφ_meas measurableSet_Ici,
        Measure.map_apply hφ_meas measurableSet_Iic, Set.mem_Icc]
      have h_Ici0 : μ (Set.Ici (0 : ℝ)) = 1 / 2 := by
        have h1 : (volume.restrict (Set.Ioo (-1 : ℝ) 0)) (Set.Ici (0 : ℝ)) = 0 := by
          rw [Measure.restrict_apply measurableSet_Ici]
          have hemp : Set.Ici (0 : ℝ) ∩ Set.Ioo (-1 : ℝ) 0 = ∅ := by
            ext x
            simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ioo, Set.mem_empty_iff_false,
              iff_false]
            rintro ⟨h1, _, h2⟩
            linarith
          rw [hemp, measure_empty]
        have h2 : (Measure.dirac (0 : ℝ)) (Set.Ici (0 : ℝ)) = 1 := by
          simp [Measure.dirac_apply' _ measurableSet_Ici]
        simp [μ, h1, h2]
      have h_Iio0 : μ (Set.Iio (0 : ℝ)) = 1 / 2 := by
        have h1 : (volume.restrict (Set.Ioo (-1 : ℝ) 0)) (Set.Iio (0 : ℝ)) = 1 := by
          rw [Measure.restrict_apply measurableSet_Iio]
          have heq : Set.Iio (0 : ℝ) ∩ Set.Ioo (-1 : ℝ) 0 = Set.Ioo (-1 : ℝ) 0 := by
            ext x; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioo, and_iff_right_iff_imp]
            exact fun h => h.2
          rw [heq, Real.volume_Ioo]
          norm_num
        have h2 : (Measure.dirac (0 : ℝ)) (Set.Iio (0 : ℝ)) = 0 := by
          simp [Measure.dirac_apply' _ measurableSet_Iio]
        simp [μ, h1, h2]
      constructor
      · rintro ⟨h1, h2⟩
        constructor
        · by_contra hlt
          have hlt' : M < 0 := not_le.mp hlt
          have hpre : φ ⁻¹' Set.Iic M = ∅ := by
            ext x
            simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le, φ]
            split_ifs <;> linarith
          rw [hpre, measure_empty] at h2
          norm_num at h2
        · by_contra hgt
          have hgt' : 1 < M := not_le.mp hgt
          have hpre : φ ⁻¹' Set.Ici M = ∅ := by
            ext x
            simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_empty_iff_false, iff_false, not_le, φ]
            split_ifs <;> linarith
          rw [hpre, measure_empty] at h1
          norm_num at h1
      · rintro ⟨hM0, hM1⟩
        constructor
        · have hsub : Set.Ici (0 : ℝ) ⊆ φ ⁻¹' Set.Ici M := by
            intro x hx
            simp only [Set.mem_preimage, Set.mem_Ici, φ]
            split_ifs with h
            · linarith [Set.mem_Ici.mp hx]
            · exact hM1
          have hle : (1 / 2 : ℝ≥0∞) ≤ μ (φ ⁻¹' Set.Ici M) := by
            rw [← h_Ici0]
            exact measure_mono hsub
          have := ENNReal.toReal_mono (measure_ne_top μ _) hle
          simpa using this
        · have hsub : Set.Iio (0 : ℝ) ⊆ φ ⁻¹' Set.Iic M := by
            intro x hx
            simp only [Set.mem_preimage, Set.mem_Iic, φ]
            split_ifs with h
            · exact hM0
            · exact absurd (Set.mem_Iio.mp hx) h
          have hle : (1 / 2 : ℝ≥0∞) ≤ μ (φ ⁻¹' Set.Iic M) := by
            rw [← h_Iio0]
            exact measure_mono hsub
          have := ENNReal.toReal_mono (measure_ne_top μ _) hle
          simpa using this
    rw [pMedian_eq, lowerMedian_eq_of_isMedian_iff hmed_map,
      upperMedian_eq_of_isMedian_iff hmed_map]
    norm_num

/-- **Unconditional Joint-Hypothesis Non-Vacuity Witness** for `direct_theorem` and
`direct_theorem_univ_convex`: exhibits distinct probability measures `μ ≠ ν` sharing the
non-singleton median interval `[0, 1]`, satisfying `(1a)` and `(1b)`, and a non-monotonic
convex function `φ x = x ^ 2 - x` with `p = 1 / 2`. -/
theorem nonvacuity_direct_theorem :
    ∃ (μ ν : Measure ℝ) (_ : IsProbabilityMeasure μ) (_ : IsProbabilityMeasure ν)
      (a b : ℝ) (φ : ℝ → ℝ) (p : ℝ),
      μ ≠ ν ∧ a < b ∧
      (∀ M : ℝ, IsMedian μ M ↔ M ∈ Set.Icc a b) ∧
      (∀ M : ℝ, IsMedian ν M ↔ M ∈ Set.Icc a b) ∧
      (∀ t ≤ a, cdf ν t ≤ cdf μ t) ∧
      (∀ t ≥ b, cdf μ t ≤ cdf ν t) ∧
      ConvexOn ℝ Set.univ φ ∧
      p ∈ Set.Icc (0 : ℝ) 1 ∧
      pMedian (ν.map φ) p ≤ pMedian (μ.map φ) p := by
  let μ : Measure ℝ :=
    (1 / 4 : ℝ≥0∞) • Measure.dirac (-1 : ℝ) + (1 / 4 : ℝ≥0∞) • Measure.dirac (0 : ℝ) +
      (1 / 4 : ℝ≥0∞) • Measure.dirac (1 : ℝ) + (1 / 4 : ℝ≥0∞) • Measure.dirac (2 : ℝ)
  let ν : Measure ℝ :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ)
  let φ : ℝ → ℝ := fun x => x ^ 2 - x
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
      measure_univ, mul_one, one_div]
    exact ENNReal.inv_two_add_inv_two
  have hmed_μ : ∀ M : ℝ, IsMedian μ M ↔ M ∈ Set.Icc (0 : ℝ) 1 := by
    intro M
    simp only [isMedian_iff, measureReal_def, Set.mem_Icc]
    constructor
    · rintro ⟨h1, h2⟩
      constructor
      · by_contra hlt
        have hlt' : M < 0 := not_le.mp hlt
        have h_le : μ (Set.Iic M) ≤ 1 / 4 := by
          simp only [μ, add_apply, smul_apply, smul_eq_mul,
            Measure.dirac_apply' _ measurableSet_Iic]
          have h0 : (0 : ℝ) ∉ Set.Iic M := not_le.mpr hlt'
          have h1' : (1 : ℝ) ∉ Set.Iic M := by rw [Set.mem_Iic]; linarith
          have h2' : (2 : ℝ) ∉ Set.Iic M := by rw [Set.mem_Iic]; linarith
          simp only [Set.indicator_of_notMem h0, Set.indicator_of_notMem h1',
            Set.indicator_of_notMem h2', mul_zero, add_zero]
          by_cases hm1 : (-1 : ℝ) ∈ Set.Iic M
          · simp [hm1]
          · simp [hm1]
        have h_real := ENNReal.toReal_mono (by norm_num) h_le
        norm_num at h_real
        linarith
      · by_contra hgt
        have hgt' : 1 < M := not_le.mp hgt
        have h_le : μ (Set.Ici M) ≤ 1 / 4 := by
          simp only [μ, add_apply, smul_apply, smul_eq_mul,
            Measure.dirac_apply' _ measurableSet_Ici]
          have hm1 : (-1 : ℝ) ∉ Set.Ici M := by rw [Set.mem_Ici]; linarith
          have h0 : (0 : ℝ) ∉ Set.Ici M := by rw [Set.mem_Ici]; linarith
          have h1' : (1 : ℝ) ∉ Set.Ici M := by rw [Set.mem_Ici]; linarith
          simp only [Set.indicator_of_notMem hm1, Set.indicator_of_notMem h0,
            Set.indicator_of_notMem h1', mul_zero, add_zero, zero_add]
          by_cases hm2 : (2 : ℝ) ∈ Set.Ici M
          · simp [hm2]
          · simp [hm2]
        have h_real := ENNReal.toReal_mono (by norm_num) h_le
        norm_num at h_real
        linarith
    · rintro ⟨hM0, hM1⟩
      constructor
      · have h_ge : (1 / 2 : ℝ≥0∞) ≤ μ (Set.Ici M) := by
          simp only [μ, add_apply, smul_apply, smul_eq_mul,
            Measure.dirac_apply' _ measurableSet_Ici]
          have h1' : (1 : ℝ) ∈ Set.Ici M := hM1
          have h2' : (2 : ℝ) ∈ Set.Ici M := by rw [Set.mem_Ici]; linarith
          simp only [Set.indicator_of_mem h1', Set.indicator_of_mem h2', Pi.one_apply, mul_one]
          have hsum : (1 / 2 : ℝ≥0∞) = (1 / 4 : ℝ≥0∞) + (1 / 4 : ℝ≥0∞) := by
            rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp)]
            simp [ENNReal.toReal_add]
            norm_num
          calc (1 / 2 : ℝ≥0∞)
              = 0 + (1 / 4 : ℝ≥0∞) + (1 / 4 : ℝ≥0∞) := by rw [zero_add, hsum]
            _ ≤ _ := by gcongr; exact bot_le
        have := ENNReal.toReal_mono (measure_ne_top μ _) h_ge
        simpa using this
      · have h_ge : (1 / 2 : ℝ≥0∞) ≤ μ (Set.Iic M) := by
          simp only [μ, add_apply, smul_apply, smul_eq_mul,
            Measure.dirac_apply' _ measurableSet_Iic]
          have hm1 : (-1 : ℝ) ∈ Set.Iic M := by rw [Set.mem_Iic]; linarith
          have h0 : (0 : ℝ) ∈ Set.Iic M := hM0
          simp only [Set.indicator_of_mem hm1, Set.indicator_of_mem h0, Pi.one_apply, mul_one]
          have hsum : (1 / 2 : ℝ≥0∞) = (1 / 4 : ℝ≥0∞) + (1 / 4 : ℝ≥0∞) := by
            rw [← ENNReal.toReal_eq_toReal_iff' (by simp) (by simp)]
            simp [ENNReal.toReal_add]
            norm_num
          calc (1 / 2 : ℝ≥0∞)
              = (1 / 4 : ℝ≥0∞) + (1 / 4 : ℝ≥0∞) + 0 + 0 := by rw [add_zero, add_zero, hsum]
            _ ≤ _ := by gcongr <;> exact bot_le
        have := ENNReal.toReal_mono (measure_ne_top μ _) h_ge
        simpa using this
  have hmed_ν : ∀ M : ℝ, IsMedian ν M ↔ M ∈ Set.Icc (0 : ℝ) 1 := by
    intro M
    simp only [isMedian_iff, measureReal_def, Set.mem_Icc]
    constructor
    · rintro ⟨h1, h2⟩
      constructor
      · by_contra hlt
        have hlt' : M < 0 := not_le.mp hlt
        have h_z : ν (Set.Iic M) = 0 := by
          simp [ν, Measure.dirac_apply' _ measurableSet_Iic, not_le.mpr hlt',
            show ¬ (1 : ℝ) ≤ M by linarith]
        rw [h_z] at h2
        norm_num at h2
      · by_contra hgt
        have hgt' : 1 < M := not_le.mp hgt
        have h_z : ν (Set.Ici M) = 0 := by
          simp [ν, Measure.dirac_apply' _ measurableSet_Ici, not_le.mpr hgt',
            show ¬ M ≤ (0 : ℝ) by linarith]
        rw [h_z] at h1
        norm_num at h1
    · rintro ⟨hM0, hM1⟩
      constructor
      · have h_ge : (1 / 2 : ℝ≥0∞) ≤ ν (Set.Ici M) := by
          simp only [ν, add_apply, smul_apply, smul_eq_mul,
            Measure.dirac_apply_of_mem (Set.mem_Ici.mpr hM1), mul_one]
          exact le_add_self
        have := ENNReal.toReal_mono (measure_ne_top ν _) h_ge
        simpa using this
      · have h_ge : (1 / 2 : ℝ≥0∞) ≤ ν (Set.Iic M) := by
          simp only [ν, add_apply, smul_apply, smul_eq_mul,
            Measure.dirac_apply_of_mem (Set.mem_Iic.mpr hM0), mul_one]
          exact le_self_add
        have := ENNReal.toReal_mono (measure_ne_top ν _) h_ge
        simpa using this
  have h1a : ∀ t ≤ (0 : ℝ), cdf ν t ≤ cdf μ t := by
    intro t ht
    rcases lt_or_eq_of_le ht with hlt | rfl
    · have h0 : cdf ν t = 0 := by
        rw [← measureReal_Iic_eq_cdf]
        simp [ν, measureReal_def, Measure.dirac_apply' _ measurableSet_Iic, not_le.mpr hlt,
          show ¬ (1 : ℝ) ≤ t by linarith]
      rw [h0]
      exact cdf_nonneg μ t
    · rw [← measureReal_Iic_eq_cdf, ← measureReal_Iic_eq_cdf]
      have h_eq1 : μ.real (Set.Iic (0 : ℝ)) = 1 / 2 := by
        simp only [μ, measureReal_def, add_apply, smul_apply, smul_eq_mul,
          Measure.dirac_apply' _ measurableSet_Iic, Set.indicator_apply, Set.mem_Iic]
        norm_num
        rw [ENNReal.toReal_add (by simp) (by simp)]
        norm_num
      have h_eq2 : ν.real (Set.Iic (0 : ℝ)) = 1 / 2 := by
        simp [ν, measureReal_def, Measure.dirac_apply' _ measurableSet_Iic]
      linarith
  have h1b : ∀ t ≥ (1 : ℝ), cdf μ t ≤ cdf ν t := by
    intro t ht
    have h1 : cdf ν t = 1 := by
      rw [← measureReal_Iic_eq_cdf]
      simp only [ν, measureReal_def, add_apply, smul_apply, smul_eq_mul,
        Measure.dirac_apply_of_mem (Set.mem_Iic.mpr (show (0 : ℝ) ≤ t by linarith)),
        Measure.dirac_apply_of_mem (Set.mem_Iic.mpr ht), mul_one]
      rw [ENNReal.toReal_add (by simp) (by simp)]
      norm_num
    rw [h1]
    exact cdf_le_one μ t
  have hφ_conv : ConvexOn ℝ Set.univ φ := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    simp only [φ, smul_eq_mul]
    obtain rfl : b = 1 - a := eq_sub_of_add_eq' hab
    have hdiff :
        a * (x ^ 2 - x) + (1 - a) * (y ^ 2 - y) -
            ((a * x + (1 - a) * y) ^ 2 - (a * x + (1 - a) * y)) =
          a * (1 - a) * (x - y) ^ 2 := by
      ring
    have hnn : 0 ≤ a * (1 - a) * (x - y) ^ 2 := by positivity
    linarith
  have h_ne : μ ≠ ν := by
    intro heq
    have h_pt : μ {(-1 : ℝ)} = ν {(-1 : ℝ)} := congrArg (fun m => m {(-1 : ℝ)}) heq
    simp only [μ, ν, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (measurableSet_singleton (-1 : ℝ)), Set.indicator_apply,
      Set.mem_singleton_iff, Pi.one_apply] at h_pt
    norm_num at h_pt
  refine ⟨μ, ν, h_prob_μ, h_prob_ν, 0, 1, φ, 1 / 2, h_ne, zero_lt_one, hmed_μ, hmed_ν, h1a, h1b,
    hφ_conv, ⟨by norm_num, by norm_num⟩,
    direct_theorem_univ_convex hmed_μ hmed_ν h1a h1b hφ_conv ⟨by norm_num, by norm_num⟩⟩

end CounterexampleAndWitness

end

end Papers.spiegelman_univariate_inequality_medians_1982

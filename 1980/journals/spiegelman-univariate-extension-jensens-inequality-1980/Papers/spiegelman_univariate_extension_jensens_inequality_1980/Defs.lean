module

public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.CDF

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Slope
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith

/-!
# Definitions and Supporting Lemmas for Spiegelman (1980)

Core definitions and foundational convex-analysis / measure-theoretic helpers for
Clifford H. Spiegelman's paper *"A Univariate Extension of Jensen's Inequality"*
(Journal of Research of the National Bureau of Standards, Vol. 85, No. 5, 1980, pp. 363–366).

## Main definitions

* `ConditionCFun`, `ConditionC`: Spiegelman's single-crossing dispersion condition `C`
  (`main.tex:38-39`), `F(X) ≥ G(X)` for `X ≤ μ` and `F(X) ≤ G(X)` for `X ≥ μ`.
* `ConditionCSharpFun`, `ConditionCSharp`: the sharp single-crossing condition with strict
  inequality `X < μ` on the left branch, avoiding the forced jump equality `F(μ) = G(μ)`
  needed for the Dirac-mass reduction to Jensen's inequality (`main.tex:47`).

## Main lemmas

* `concaveOn_comp_sub`, `concaveOn_comp_add`: translation invariance of concavity (`main.tex:47`).
* `exists_supergradient_of_concaveOn_interior`: supporting affine upper bound at an interior
  point of any convex set `I : Set ℝ` (including boundary/discontinuous endpoints of `I`).
* `aestronglyMeasurable_of_concaveOn`: any function concave on a convex set `I : Set ℝ`
  containing `ν` a.e. is `AEStronglyMeasurable` with respect to `ν`.
* `ae_eq_const_of_convex_notMem_interior`: if the mean of a probability measure supported a.e.
  in a convex set `I : Set ℝ` lies outside `interior I`, the measure is a point mass at the mean.
-/

public section

open MeasureTheory Set Filter Function
open scoped ENNReal Topology ProbabilityTheory

namespace Papers.spiegelman_univariate_extension_jensens_inequality_1980

/-! ### Single-crossing conditions `C` and `C'` -/

section ConditionC

/-- Spiegelman's condition `C` (`main.tex:38-39`) for raw distribution functions
`F, G : ℝ → ℝ` around a mean `μ : ℝ`: `F x ≥ G x` for `x ≤ μ` and `F x ≤ G x` for `x ≥ μ`. -/
@[expose]
def ConditionCFun (F G : ℝ → ℝ) (μ : ℝ) : Prop :=
  (∀ x ≤ μ, G x ≤ F x) ∧ (∀ x, μ ≤ x → F x ≤ G x)

/-- Sharp single-crossing condition `C'` for raw distribution functions `F, G : ℝ → ℝ` around
`μ : ℝ`: `F x ≥ G x` for `x < μ` and `F x ≤ G x` for `x ≥ μ`. This avoids forcing `F μ = G μ`
when `G` has a point mass at `μ` (`main.tex:47`). -/
@[expose]
def ConditionCSharpFun (F G : ℝ → ℝ) (μ : ℝ) : Prop :=
  (∀ x < μ, G x ≤ F x) ∧ (∀ x, μ ≤ x → F x ≤ G x)

/-- Spiegelman's condition `C` (`main.tex:38-39`) for Borel probability measures `μF, μG` on `ℝ`
around `μ : ℝ`, expressed via their cumulative distribution functions `ProbabilityTheory.cdf`. -/
@[expose]
def ConditionC (μF μG : Measure ℝ) (μ : ℝ) : Prop :=
  ConditionCFun (ProbabilityTheory.cdf μF) (ProbabilityTheory.cdf μG) μ

/-- Sharp single-crossing condition `C'` for Borel probability measures `μF, μG` on `ℝ` around
`μ : ℝ`. -/
@[expose]
def ConditionCSharp (μF μG : Measure ℝ) (μ : ℝ) : Prop :=
  ConditionCSharpFun (ProbabilityTheory.cdf μF) (ProbabilityTheory.cdf μG) μ

/-- Definitional unfolding of `ConditionCFun`. -/
lemma conditionCFun_iff (F G : ℝ → ℝ) (μ : ℝ) :
    ConditionCFun F G μ ↔ (∀ x ≤ μ, G x ≤ F x) ∧ (∀ x, μ ≤ x → F x ≤ G x) :=
  Iff.rfl

/-- Definitional unfolding of `ConditionCSharpFun`. -/
lemma conditionCSharpFun_iff (F G : ℝ → ℝ) (μ : ℝ) :
    ConditionCSharpFun F G μ ↔ (∀ x < μ, G x ≤ F x) ∧ (∀ x, μ ≤ x → F x ≤ G x) :=
  Iff.rfl

/-- Definitional unfolding of `ConditionC`. -/
lemma conditionC_iff (μF μG : Measure ℝ) (μ : ℝ) :
    ConditionC μF μG μ ↔
      (∀ x ≤ μ, ProbabilityTheory.cdf μG x ≤ ProbabilityTheory.cdf μF x) ∧
        (∀ x, μ ≤ x → ProbabilityTheory.cdf μF x ≤ ProbabilityTheory.cdf μG x) :=
  Iff.rfl

/-- Definitional unfolding of `ConditionCSharp`. -/
lemma conditionCSharp_iff (μF μG : Measure ℝ) (μ : ℝ) :
    ConditionCSharp μF μG μ ↔
      (∀ x < μ, ProbabilityTheory.cdf μG x ≤ ProbabilityTheory.cdf μF x) ∧
        (∀ x, μ ≤ x → ProbabilityTheory.cdf μF x ≤ ProbabilityTheory.cdf μG x) :=
  Iff.rfl

/-- `ConditionCFun` implies `ConditionCSharpFun`. -/
lemma ConditionCFun.to_sharp {F G : ℝ → ℝ} {μ : ℝ} (h : ConditionCFun F G μ) :
    ConditionCSharpFun F G μ :=
  ⟨fun x hx => h.1 x hx.le, h.2⟩

/-- `ConditionC` implies `ConditionCSharp`. -/
lemma ConditionC.to_sharp {μF μG : Measure ℝ} {μ : ℝ} (h : ConditionC μF μG μ) :
    ConditionCSharp μF μG μ :=
  ConditionCFun.to_sharp h

/-- Literal `ConditionCFun` forces `F μ = G μ` at the crossing point `μ`. -/
lemma ConditionCFun.eq_at {F G : ℝ → ℝ} {μ : ℝ} (h : ConditionCFun F G μ) :
    F μ = G μ :=
  le_antisymm (h.2 μ le_rfl) (h.1 μ le_rfl)

end ConditionC

/-! ### Concavity, translation, supergradients, and measurability -/

section ConcaveHelpers

/-- If `L` is concave on `I`, then `x ↦ L (x - μ)` is concave on `(· - μ) ⁻¹' I` (`main.tex:47`).
-/
lemma concaveOn_comp_sub {I : Set ℝ} {L : ℝ → ℝ} (hL : ConcaveOn ℝ I L) (μ : ℝ) :
    ConcaveOn ℝ ((fun x : ℝ => x - μ) ⁻¹' I) (fun x => L (x - μ)) := by
  refine ⟨?_, ?_⟩
  · intro x hx y hy a b ha hb hab
    change (a • x + b • y) - μ ∈ I
    have hpt : a • x + b • y - μ = a • (x - μ) + b • (y - μ) := by
      simp only [smul_eq_mul]
      calc a * x + b * y - μ = a * x + b * y - (a + b) * μ := by rw [hab, one_mul]
        _ = a * (x - μ) + b * (y - μ) := by ring
    rw [hpt]
    exact hL.1 hx hy ha hb hab
  · intro x hx y hy a b ha hb hab
    have hpt : a • x + b • y - μ = a • (x - μ) + b • (y - μ) := by
      simp only [smul_eq_mul]
      calc a * x + b * y - μ = a * x + b * y - (a + b) * μ := by rw [hab, one_mul]
        _ = a * (x - μ) + b * (y - μ) := by ring
    simp only [smul_eq_mul] at hpt ⊢
    rw [hpt]
    exact hL.2 hx hy ha hb hab

/-- If `L` is concave on `I`, then `x ↦ L (x + μ)` is concave on `(· + μ) ⁻¹' I`. -/
lemma concaveOn_comp_add {I : Set ℝ} {L : ℝ → ℝ} (hL : ConcaveOn ℝ I L) (μ : ℝ) :
    ConcaveOn ℝ ((fun x : ℝ => x + μ) ⁻¹' I) (fun x => L (x + μ)) := by
  simpa [sub_neg_eq_add] using concaveOn_comp_sub hL (-μ)

/-- Every concave function `L : ℝ → ℝ` on a convex set `I : Set ℝ` admits a global supporting
affine upper bound `L x ≤ L μ + c * (x - μ)` on all of `I` (including possibly discontinuous
boundary points) at every interior point `μ ∈ interior I`. -/
lemma exists_supergradient_of_concaveOn_interior {I : Set ℝ} {L : ℝ → ℝ}
    (hL : ConcaveOn ℝ I L) {μ : ℝ} (hμ : μ ∈ interior I) :
    ∃ c : ℝ, ∀ x ∈ I, L x ≤ L μ + c * (x - μ) := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hμ
  obtain ⟨r, hr, hball⟩ := hμ
  have ha_mem : μ - r / 2 ∈ I := hball (by
    rw [Metric.mem_ball, Real.dist_eq, show (μ - r / 2) - μ = -(r / 2) by ring,
      abs_neg, abs_of_pos (half_pos hr)]
    linarith)
  have hb_mem : μ + r / 2 ∈ I := hball (by
    rw [Metric.mem_ball, Real.dist_eq, show (μ + r / 2) - μ = r / 2 by ring,
      abs_of_pos (half_pos hr)]
    linarith)
  have hμ_mem : μ ∈ I := hball (Metric.mem_ball_self hr)
  let S : Set ℝ := {s : ℝ | ∃ y ∈ I, μ < y ∧ s = (L y - L μ) / (y - μ)}
  have hS_ne : S.Nonempty := ⟨(L (μ + r / 2) - L μ) / ((μ + r / 2) - μ), μ + r / 2, hb_mem,
    by linarith, rfl⟩
  have h_secant : ∀ x ∈ I, x < μ → ∀ y ∈ I, μ < y →
      (L y - L μ) / (y - μ) ≤ (L μ - L x) / (μ - x) :=
    fun x hx hxm y hy hmy => hL.slope_anti_adjacent hx hy hxm hmy
  have hS_bdd : BddAbove S := by
    refine ⟨(L μ - L (μ - r / 2)) / (μ - (μ - r / 2)), ?_⟩
    rintro s ⟨y, hy, hmy, rfl⟩
    exact h_secant (μ - r / 2) ha_mem (by linarith) y hy hmy
  refine ⟨sSup S, fun x hx => ?_⟩
  rcases lt_trichotomy x μ with hx_lt | rfl | hx_gt
  · have hle : sSup S ≤ (L μ - L x) / (μ - x) := by
      refine csSup_le hS_ne ?_
      rintro s ⟨y, hy, hmy, rfl⟩
      exact h_secant x hx hx_lt y hy hmy
    have hpos : 0 < μ - x := sub_pos.mpr hx_lt
    have hmul : sSup S * (μ - x) ≤ L μ - L x := (le_div_iff₀ hpos).mp hle
    linarith
  · simp
  · have hmem : (L x - L μ) / (x - μ) ∈ S := ⟨x, hx, hx_gt, rfl⟩
    have hle : (L x - L μ) / (x - μ) ≤ sSup S := le_csSup hS_bdd hmem
    have hpos : 0 < x - μ := sub_pos.mpr hx_gt
    have hmul : L x - L μ ≤ sSup S * (x - μ) := (div_le_iff₀ hpos).mp hle
    linarith

/-- For any convex set `I : Set ℝ`, `I \ interior I` has at most two elements (the infimum and
supremum endpoints, if present), hence is countable and measurable. -/
lemma convex_diff_interior_subsingleton_sides {I : Set ℝ} (hI : Convex ℝ I) :
    (I \ interior I) ⊆ {x ∈ I | ∀ y ∈ I, x ≤ y} ∪ {x ∈ I | ∀ y ∈ I, y ≤ x} := by
  intro x ⟨hxI, hx_not⟩
  by_contra hnot
  simp only [mem_union, mem_ofPred_eq, not_or, not_and, not_forall, not_le] at hnot
  obtain ⟨hleft, hright⟩ := hnot
  obtain ⟨y₁, hy₁, hy₁_lt⟩ := hleft hxI
  obtain ⟨y₂, hy₂, hx_lt_y₂⟩ := hright hxI
  have hsub : Ioo y₁ y₂ ⊆ I := by
    intro z hz
    have hcc : Icc y₁ y₂ ⊆ I := hI.ordConnected.out hy₁ hy₂
    exact hcc ⟨hz.1.le, hz.2.le⟩
  have hmem_int : x ∈ interior I :=
    interior_mono hsub (by rw [interior_Ioo]; exact ⟨hy₁_lt, hx_lt_y₂⟩)
  exact hx_not hmem_int

/-- For any convex set `I : Set ℝ`, `I \ interior I` is finite (cardinality at most 2). -/
lemma finite_convex_diff_interior {I : Set ℝ} (hI : Convex ℝ I) :
    (I \ interior I).Finite := by
  have hleft : {x ∈ I | ∀ y ∈ I, x ≤ y}.Subsingleton := by
    intro a ha b hb
    exact le_antisymm (ha.2 b hb.1) (hb.2 a ha.1)
  have hright : {x ∈ I | ∀ y ∈ I, y ≤ x}.Subsingleton := by
    intro a ha b hb
    exact le_antisymm (hb.2 a ha.1) (ha.2 b hb.1)
  exact (hleft.finite.union hright.finite).subset (convex_diff_interior_subsingleton_sides hI)

/-- Any function `L : ℝ → ℝ` that is concave on a convex set `I : Set ℝ` is `AEStronglyMeasurable`
with respect to any measure `ν` concentrated on `I` (`∀ᵐ x ∂ν, x ∈ I`). -/
lemma aestronglyMeasurable_of_concaveOn {I : Set ℝ} {L : ℝ → ℝ} {ν : Measure ℝ}
    (hL : ConcaveOn ℝ I L) (hν : ∀ᵐ x ∂ν, x ∈ I) :
    AEStronglyMeasurable L ν := by
  have hcont : ContinuousOn L (interior I) := hL.continuousOn_interior
  have hm_int : MeasurableSet (interior I) := isOpen_interior.measurableSet
  have hL_int : Measurable (fun x => (interior I).indicator L x) := by
    refine measurable_of_isOpen fun s hs => ?_
    by_cases h0 : (0 : ℝ) ∈ s
    · have hpre : (interior I).indicator L ⁻¹' s =
          (interior I ∩ L ⁻¹' s) ∪ (interior I)ᶜ := by
        ext x
        by_cases hx : x ∈ interior I
        · simp [hx]
        · simp [hx, h0]
      rw [hpre]
      exact (hcont.isOpen_inter_preimage isOpen_interior hs).measurableSet.union hm_int.compl
    · have hpre : (interior I).indicator L ⁻¹' s = interior I ∩ L ⁻¹' s := by
        ext x
        by_cases hx : x ∈ interior I
        · simp [hx]
        · simp [hx, h0]
      rw [hpre]
      exact (hcont.isOpen_inter_preimage isOpen_interior hs).measurableSet
  have hL_bnd : Measurable (fun x => (I \ interior I).indicator L x) := by
    have hfin : (I \ interior I).Finite := finite_convex_diff_interior hL.1
    classical
    have hsum : (fun x => (I \ interior I).indicator L x) =
        fun x => ∑ p ∈ hfin.toFinset, if x = p then L p else 0 := by
      ext x
      by_cases hx : x ∈ I \ interior I
      · have hxp : x ∈ hfin.toFinset := hfin.mem_toFinset.mpr hx
        rw [indicator_of_mem hx, Finset.sum_eq_single x]
        · simp
        · intro b _ hbx; simp [hbx.symm]
        · intro hx'; exact (hx' hxp).elim
      · rw [indicator_of_notMem hx]
        refine (Finset.sum_eq_zero fun b hb => ?_).symm
        have hbx : x ≠ b := fun h => hx (h ▸ hfin.mem_toFinset.mp hb)
        simp [hbx]
    rw [hsum]
    refine Finset.measurable_sum _ fun p _ => ?_
    exact Measurable.ite (measurableSet_eq : MeasurableSet {x : ℝ | x = p})
      measurable_const measurable_const
  have hae : L =ᵐ[ν] fun x => (interior I).indicator L x + (I \ interior I).indicator L x := by
    filter_upwards [hν] with x hx
    by_cases hxi : x ∈ interior I
    · simp [hxi]
    · simp [hxi, hx]
  exact (hL_int.add hL_bnd).aestronglyMeasurable.congr hae.symm

/-- If `I : Set ℝ` is convex, `ν` is a probability measure supported a.e. in `I`, `id` is
`ν`-integrable with mean `μ`, and `μ ∉ interior I`, then `id =ᵐ[ν] const ℝ μ`. -/
lemma ae_eq_const_of_convex_notMem_interior {I : Set ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hI : Convex ℝ I) (hν : ∀ᵐ x ∂ν, x ∈ I) (hid : Integrable id ν)
    (hnot : (∫ x, x ∂ν) ∉ interior I) :
    (fun x : ℝ => x) =ᵐ[ν] fun _ => ∫ x, x ∂ν := by
  set μ : ℝ := ∫ x, x ∂ν
  have hdich : (∀ t ∈ I, μ ≤ t) ∨ (∀ t ∈ I, t ≤ μ) := by
    by_contra h
    push Not at h
    obtain ⟨⟨a, ha, ha_lt⟩, ⟨b, hb, hb_gt⟩⟩ := h
    have hsub : Ioo a b ⊆ I := fun z hz => hI.ordConnected.out ha hb ⟨hz.1.le, hz.2.le⟩
    exact hnot (interior_mono hsub (by rw [interior_Ioo]; exact ⟨ha_lt, hb_gt⟩))
  rcases hdich with hge | hle
  · have h_nn : 0 ≤ᵐ[ν] fun x => x - μ := by
      filter_upwards [hν] with x hx
      exact sub_nonneg.mpr (hge x hx)
    have h_int : Integrable (fun x => x - μ) ν := hid.sub (integrable_const μ)
    have h_zero : ∫ x, (x - μ) ∂ν = 0 := by
      have hid' : Integrable (fun x : ℝ => x) ν := hid
      rw [integral_sub hid' (integrable_const μ)]
      simp [μ]
    have hae : (fun x => x - μ) =ᵐ[ν] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae h_nn h_int).mp h_zero
    filter_upwards [hae] with x hx
    exact sub_eq_zero.mp hx
  · have h_nn : 0 ≤ᵐ[ν] fun x => μ - x := by
      filter_upwards [hν] with x hx
      exact sub_nonneg.mpr (hle x hx)
    have h_int : Integrable (fun x => μ - x) ν := (integrable_const μ).sub hid
    have h_zero : ∫ x, (μ - x) ∂ν = 0 := by
      have hid' : Integrable (fun x : ℝ => x) ν := hid
      rw [integral_sub (integrable_const μ) hid']
      simp [μ]
    have hae : (fun x => μ - x) =ᵐ[ν] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae h_nn h_int).mp h_zero
    filter_upwards [hae] with x hx
    exact (sub_eq_zero.mp hx).symm

end ConcaveHelpers

end Papers.spiegelman_univariate_extension_jensens_inequality_1980

/-
Created in 2024 by Gaëtan Serré
-/

import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Order.CompletePartialOrder
import RankingEquivalence.Utils.RankingStructure

open MeasureTheory

variable {α β : Type} [MeasurableSpace α] (μ : Measure α) {f : α → β}

lemma open_image_interval {α : Type} [PseudoMetricSpace α]
    (x₁ x₂ : α) {f : α → ℝ} (hf : Continuous f) :
    IsOpen {y | f x₁ < f y ∧ f y < f x₂} := by
  set U := {y | f x₁ < f y ∧ f y < f x₂}
  rw [Metric.isOpen_iff]
  intro y hy
  let ε₁ := dist (f y) (f x₁)
  let ε₂ := dist (f y) (f x₂)
  let ε := min ε₁ ε₂
  have ε_pos : 0 < ε := by
    have ε₁_pos : 0 < ε₁ := by
      suffices dist (f y) (f x₁) ≠ 0 from dist_pos.mpr (ne_of_lt hy.1).symm
      exact dist_ne_zero.mpr (ne_of_lt hy.1).symm

    have ε₂_pos : 0 < ε₂ := by
      suffices dist (f x₂) (f y) ≠ 0 from dist_pos.mpr (ne_of_lt hy.2)
      exact dist_ne_zero.mpr (ne_of_lt hy.2).symm
    exact lt_min_iff.mpr ⟨ε₁_pos, ε₂_pos⟩

  obtain ⟨δ, hδ, h⟩ := (Metric.continuous_iff.mp hf) y (ε/2) <| half_pos ε_pos
  use δ
  refine ⟨hδ, ?_⟩
  intro x (hx : dist x y < δ)
  specialize h x hx
  constructor
  · by_cases h_ineq : f x < f y
    · have dist_ineq : dist (f x) (f y) < dist (f y) (f x₁) :=
        lt_of_le_of_lt' (min_le_left ε₁ ε₂) (gt_trans (div_two_lt_of_pos ε_pos) h)
      rw [show dist (f y) (f x₁) = |(f y) - (f x₁)| by rfl] at dist_ineq
      rw [show dist (f x) (f y) = |(f x) - (f y)| by rfl] at dist_ineq h
      rw [abs_of_nonneg (le_of_lt <| sub_pos.mpr hy.1)] at dist_ineq
      rw [abs_sub_comm (f x) (f y), abs_of_nonneg (le_of_lt <| sub_pos.mpr h_ineq)] at dist_ineq
      exact lt_of_tsub_lt_tsub_left dist_ineq
    push Not at h_ineq
    exact lt_of_le_of_lt' h_ineq hy.1

  by_cases h_ineq : f x < f y
  · exact gt_trans hy.2 h_ineq
  have dist_ineq : dist (f x) (f y) < dist (f y) (f x₂) :=
    lt_of_le_of_lt' (min_le_right ε₁ ε₂) (gt_trans (div_two_lt_of_pos ε_pos) h)

  push Not at h_ineq
  rw [show dist (f y) (f x₂) = |(f y) - (f x₂)| by rfl] at dist_ineq
  rw [show dist (f x) (f y) = |(f x) - (f y)| by rfl] at dist_ineq h
  rw [abs_sub_comm (f y) (f x₂), abs_of_nonneg (le_of_lt <| sub_pos.mpr hy.2)] at dist_ineq
  rw [abs_of_nonneg (sub_nonneg_of_le h_ineq)] at dist_ineq
  exact (add_lt_add_iff_right (-f y)).mp dist_ineq

lemma pos_measure_image_interval [PseudoMetricSpace α]
    [PreconnectedSpace α] [Measure.IsOpenPosMeasure μ]
    {x₁ x₂ : α} {f : α → ℝ} (hf : Continuous f) (f_ineq : f x₁ < f x₂) :
    0 < μ {y | f x₁ ≤ f y ∧ f y < f x₂} := by
  have ss : {y | f x₁ < f y ∧ f y < f x₂} ⊆ {y | f x₁ ≤ f y ∧ f y < f x₂} :=
    fun y hy ↦ ⟨le_of_lt hy.1, hy.2⟩

  /- TVI -/
  have h_ne : {y | f x₁ < f y ∧ f y < f x₂}.Nonempty := by
    obtain ⟨ε, hεpos, hε⟩ := exists_pos_add_of_lt' f_ineq
    have sup : f x₁ < f x₁ + ε/2 := lt_add_of_pos_right (f x₁) (half_pos hεpos)
    have inf : f x₁ + ε/2 < f x₂ := by
      rw [←hε]
      exact add_lt_add_right (div_two_lt_of_pos hεpos) _
    obtain ⟨y, hy⟩ := mem_range_of_exists_le_of_exists_ge hf ⟨x₁, le_of_lt sup⟩ ⟨x₂, le_of_lt inf⟩
    use y
    rw [←hy] at sup inf
    exact ⟨sup, inf⟩
  have pos_measure_ss := (open_image_interval x₁ x₂ hf).measure_pos μ h_ne
  exact measure_pos_of_superset ss (ne_of_lt pos_measure_ss).symm

lemma measurable_image_interval [PseudoMetricSpace α] [BorelSpace α]
    {x₁ x₂ : α} {f : α → ℝ} (f_ineq : f x₁ < f x₂) (hf : Continuous f)
    (h_m : MeasurableSet {y | f y = f x₁}) :
    MeasurableSet {y | f x₁ ≤ f y ∧ f y < f x₂} := by
  set U := {y | f x₁ ≤ f y ∧ f y < f x₂}
  have eq_union : U = {y | f y = f x₁} ∪ {y | f x₁ < f y ∧ f y < f x₂} := by
    ext y
    constructor
    · rintro ⟨hy1, hy2⟩
      by_cases hfy : f y = f x₁
      · exact Or.inl hfy
      push Not at hfy
      exact Or.inr ⟨lt_of_le_of_ne hy1 hfy.symm, hy2⟩
    intro hy
    cases hy with
    | inl hy =>
      rw [←hy] at f_ineq
      exact ⟨Eq.ge hy, f_ineq⟩
    | inr hy =>
      exact ⟨le_of_lt hy.1, hy.2⟩
  rw [eq_union]
  exact MeasurableSet.union h_m (IsOpen.measurableSet <| open_image_interval x₁ x₂ hf)

variable [CommRing β] [LinearOrder β] [IsStrictOrderedRing β]

lemma split_measure {x₁ x₂ : α} (f_ineq : f x₁ < f x₂)
    (measurable : MeasurableSet {y | f x₁ ≤ f y ∧ f y < f x₂}) :
    μ {y | f y < f x₂} = μ {y | f y < f x₁} + μ {y | f x₁ ≤ f y ∧ f y < f x₂} := by
  have union : {y | f y < f x₂} = {y | f y < f x₁} ∪ {y | f x₁ ≤ f y ∧ f y < f x₂} := by
    ext y
    constructor
    · intro hy
      by_cases hh : f y < f x₁
      · exact Or.inl hh
      have hyy := le_of_not_gt hh
      exact Or.inr ⟨hyy, hy⟩
    intro hy
    cases hy with
    | inl hy =>
      exact gt_trans f_ineq hy
    | inr hy =>
      exact hy.2
  have disjoint : Disjoint {y | f y < f x₁} {y | f x₁ ≤ f y ∧ f y < f x₂} := by
    apply Set.disjoint_iff_inter_eq_empty.mpr
    ext y
    constructor
    · intro h
      obtain ⟨(h1 : f y < f x₁), h2, _⟩ := h
      cases lt_or_eq_of_le h2 with
      | inl hl =>
        linarith only [h1, hl]
      | inr hr =>
        rw [hr] at h1
        exact (lt_self_iff_false (f y)).mp h1
    intro h
    contradiction
  rw [union]
  exact measure_union disjoint measurable

lemma measure_ineq [PseudoMetricSpace α] [BorelSpace α]
    [PreconnectedSpace α] [Measure.IsOpenPosMeasure μ] [MeasurableSingletonClass α]
    {x₁ x₂ : α} {f : α → ℝ} (f_ineq : f x₁ < f x₂) (hf : Continuous f)
    (finite_measure : μ Set.univ < ⊤) : μ {y | f y < f x₁} < μ {y | f y < f x₂} := by
  have h_measurable : MeasurableSet {y | f y = f x₁} :=
    hf.measurable (measurableSet_singleton (f x₁))
  rw [split_measure μ f_ineq (measurable_image_interval f_ineq hf h_measurable)]
  have h2 : μ {y | f y < f x₁} ≠ ⊤ := by
    suffices h : μ {y | f y < f x₁} < ⊤ from LT.lt.ne_top h
    exact lt_of_le_of_lt (μ.mono fun _ _ ↦ trivial) finite_measure
  exact ENNReal.lt_add_right h2 (ne_of_lt <| pos_measure_image_interval μ hf f_ineq).symm

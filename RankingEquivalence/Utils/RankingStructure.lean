/-
Created in 2024 by Gaëtan Serré
-/

module

public import Mathlib.Algebra.Order.Group.Unbundled.Basic
public import Mathlib.Topology.Defs.Basic

@[expose] public section

open Classical Function

noncomputable def sgn {α : Type*} [LT α] [Zero α] (x : α) :=
  if x < 0 then -1
  else if x = 0 then 0
  else 1

/--
 The ranking structure of a function.
-/
noncomputable def r {α β : Type*} [HSub β β β] [LT β] [Zero β] (f : α → β) (x y : α) :=
  sgn (f x - f y)

variable {α β : Type*} [LinearOrder β] [AddGroup β]

/--
  A function `f` share the same ranking structure with a continuous function `h`.
-/
def cont_shrd_rank [TopologicalSpace α] [TopologicalSpace β] (f : α → β) :=
     ∃ (h : α → β), Continuous h ∧ r f = r h

lemma r_eq {f : α → β} {x y : α} : f x = f y ↔ r f x y = 0 := by
  unfold r
  unfold sgn
  constructor
  · intro h
    have h := sub_eq_zero_of_eq h
    split
    · next h_if =>
        exfalso
        exact (ne_of_lt h_if) h
    trivial
  intro h
  split at h
  · contradiction
  split at h
  · next hf =>
      exact sub_eq_zero.mp hf
  contradiction

lemma r_neg {f : α → β} {x y : α} : r f x y < 0 ↔ r f x y = -1 := by
  unfold r
  unfold sgn
  constructor
  · intro h
    split
    · trivial
    split
    all_goals split at h <;> contradiction
  intro h
  split
  · split at h <;> trivial
  split
  all_goals split at h <;> contradiction

lemma r_pos {f : α → β} {x y : α} : 0 < r f x y ↔ r f x y = 1 := by
  unfold r
  unfold sgn
  constructor
  · intro h
    split
    · split at h <;> contradiction
    split at h
    · contradiction
    split
    · split at h <;> contradiction
    split at h <;> trivial
  intro h
  split
  · split at h <;> contradiction
  split
  · split at h <;> contradiction
  split at h <;> trivial

lemma r_eq_premiage {f h : α → β} (h_shrd : r f = r h) (x : α) : f ⁻¹' {f x} = h ⁻¹' {h x} := by
  simp [Set.preimage]
  ext y
  constructor
  · intro (hy : f y = f x)
    rw [r_eq, h_shrd] at hy
    change h y = h x
    rwa [r_eq]
  · intro (hy : h y = h x)
    rw [r_eq, ← h_shrd] at hy
    change f y = f x
    rwa [r_eq]

variable [CovariantClass β β (swap (· + ·)) (· < ·)]

lemma r_lt {f : α → β} {x y : α} : f x < f y ↔ r f x y = -1 := by
  unfold r
  unfold sgn
  constructor
  · intro h
    have := sub_neg.mpr h
    split <;> trivial
  intro h
  split at h
  · next h_ineq => exact sub_neg.mp h_ineq
  split at h
  · next h_eq =>
      have := Eq.not_lt (sub_eq_zero.mp h_eq)
      contradiction
  contradiction

lemma r_gt {f : α → β} {x y : α} : f y < f x ↔ r f x y = 1 := by
  unfold r
  unfold sgn
  constructor
  · intro h
    split
    · next h_if =>
        exfalso
        exact not_lt_of_gt h (sub_neg.mp h_if)
    split
    · next h_if =>
        exfalso
        exact (ne_of_lt h).symm (sub_eq_zero.mp h_if)
    trivial
  intro h
  split at h
  · contradiction
  split at h
  · contradiction
  next h_neq =>
    next h_not_ineq =>
      push Not at h_neq
      exact sub_pos.mp (lt_of_le_of_ne (le_of_not_gt h_not_ineq) h_neq.symm)

lemma r_ge {f : α → β} {x y : α} : f y ≤ f x ↔ r f x y = 0 ∨ r f x y = 1 := by
  constructor
  · intro h
    by_cases h_case : f x = f y
    · rw [r_eq] at h_case
      exact Or.inl h_case
    push Not at h_case
    have h : f y < f x := lt_of_le_of_ne h h_case.symm
    rw [r_gt] at h
    exact Or.inr h
  intro h
  cases h with
  | inl h =>
    rw [←r_eq] at h
    exact le_of_eq h.symm
  | inr h =>
    rw [←r_gt] at h
    exact le_of_lt h

lemma equiv_strc_ineq {f h : α → β} (h_shrd : r f = r h) : ∀ {x y}, f x < f y ↔ h x < h y := by
  intro x y
  repeat rw [r_gt]
  rw [h_shrd]

lemma equiv_ineq {f h : α → β} (h_shrd : r f = r h) : ∀ {x y}, f x ≤ f y ↔ h x ≤ h y := by
  intro x y
  constructor
  · intro hf
    rw [r_ge] at hf ⊢
    rwa [←h_shrd]
  intro hh
  rw [r_ge] at hh ⊢
  rwa [h_shrd]

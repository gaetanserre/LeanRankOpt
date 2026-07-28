/-
Created in 2024 by Gaëtan Serré
-/

module

public import Mathlib.Tactic.Linarith.Frontend
public import Mathlib.Data.Real.Basic
public import Mathlib.Order.Interval.Set.OrdConnectedComponent
public import Mathlib.Tactic.Linarith.Lemmas
public import Mathlib.Tactic.Ring.Basic
public import RankingEquivalence.Utils.RankingStructure

@[expose] public section

open Function Set Classical

/-
  For the sake of completeness, we advise you to consult the other Lean files
  in the `Utils` folder, as they contains utils lemmas and definitions that
  we use throughout the proof. Especially, we strongly advise you to explore
  `Utils/Measure.lean` that contains important lemmas on open sets, measurable
  sets, and sets of positive measures.
-/

/--
  Ranking rules equivalence class: given a continuous function `h` and a function `f`,
  they share the same ranking rule iff it exists `ψ`, a strictly increasing function
  on the image of `f`, such that `h = ψ ∘ f`.
-/
theorem ranking_rule_iff' {α : Type*} {h f : α → ℝ} :
    (∃ ψ, StrictMonoOn ψ (f '' univ) ∧ h = ψ ∘ f) ↔ r f = r h := by
  constructor
  -- The modus ponens `h = ψ ∘ f → r f = r h` is straightforward as `ψ` preserves the order.
  · rintro ⟨ψ, increasing, rfl⟩
    funext x y
    by_cases h_fxy : f x < f y
    · have h_xy : (ψ ∘ f) x < (ψ ∘ f) y :=
        increasing (mem_image_of_mem f trivial) (mem_image_of_mem f trivial) h_fxy
      rw [r_lt.mp h_fxy, r_lt.mp h_xy]
    by_cases h_fxy_eq : f x = f y
    · have h_xy_eq : (ψ ∘ f) x = (ψ ∘ f) y := by
        simp only [comp_apply, h_fxy_eq]
      rw [r_eq.mp h_fxy_eq, r_eq.mp h_xy_eq]
    push Not at h_fxy_eq
    have h_fxy := lt_of_le_of_ne (le_of_not_gt h_fxy) h_fxy_eq.symm
    have h_xy : (ψ ∘ f) y < (ψ ∘ f) x :=
      increasing (mem_image_of_mem f trivial) (mem_image_of_mem f trivial) h_fxy
    rw [r_gt.mp h_fxy, r_gt.mp h_xy]
  · intro h_shrd
    -- A shortcut to access the nonemptiness of the preimage of `f` at a point in its image.
    have nonempty {x : ℝ} (hx : x ∈ f '' univ) : (f ⁻¹' {x}).Nonempty := Nonempty.right hx
    /- Define the function `ψ` that maps each point in the image of `f` to its corresponding value
     in `h`. If the point is not in the image of `f`, we can map it to `0` (or any arbitrary
     value). -/
    let ψ := fun y ↦
      if hy : y ∈ f '' univ then h (nonempty hy).some
      else 0
    refine ⟨ψ, ?_, ?_⟩
    · intro x hx y hy hxy
      simp_all only [reduceDIte, ψ]
      rw [r_lt, ← h_shrd]
      unfold r sgn
      split_ifs with h₁ h₂
      · rfl
      · push Not at h₁
        have := (nonempty hx).some_mem
        have := (nonempty hy).some_mem
        simp_all
        linarith
      · push Not at h₁ h₂
        have := (nonempty hx).some_mem
        have := (nonempty hy).some_mem
        simp_all
        linarith
    · ext x
      simp only [image_univ, mem_range, comp_apply, exists_apply_eq_apply, ↓reduceDIte, ψ]
      /- The ranking hypothesis `r f = r h` ensures that the preimage of `f` at a point in its image is the same as the preimage of `h` at the corresponding point in its image. -/
      have := r_eq_premiage h_shrd x
      have := (nonempty (by simp : f x ∈ f '' univ)).some_mem
      simp_all

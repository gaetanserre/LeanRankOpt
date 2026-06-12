/-
Created in 2024 by Gaëtan Serré
-/

import RankingEquivalence.Utils.Function
import RankingEquivalence.Utils.Measure

open Function MeasureTheory ENNReal Set Classical

variable {α : Type} [MeasureSpace α]
  [PseudoMetricSpace α] [PreconnectedSpace α] [BorelSpace α] [MeasurableSingletonClass α]
  [Measure.IsOpenPosMeasure (volume : Measure α)]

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
theorem ranking_rule_iff {h f : α → ℝ} (finite_measure : volume (univ : Set α) < ⊤)
    (h_cont : Continuous h) : (∃ ψ, StrictMonoOn ψ (f '' univ) ∧ h = ψ ∘ f) ↔ r f = r h := by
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
        simp [h_fxy_eq]
      rw [r_eq.mp h_fxy_eq, r_eq.mp h_xy_eq]
    push Not at h_fxy_eq
    have h_fxy := lt_of_le_of_ne (le_of_not_gt h_fxy) h_fxy_eq.symm
    have h_xy : (ψ ∘ f) y < (ψ ∘ f) x :=
      increasing (mem_image_of_mem f trivial) (mem_image_of_mem f trivial) h_fxy
    rw [r_gt.mp h_fxy, r_gt.mp h_xy]

  · /-
      The reverse modus ponens `r f = r h → h = ψ ∘ f` is more involved.
      We start by defining `M`, the measure of points smaller than a specific level set.
    -/
    intro h_rank
    set μ := (volume : Measure α)
    let M := fun (f : α → ℝ) x ↦ μ {y | f y < f x}

    -- If `f` and `h` share the same ranking rule, `M f = M g`.
    have r_eq_imp_M_eq : ∀ {f g : α → ℝ}, r f = r g → M f = M g := by
      intro f g hfg
      unfold M
      simp_rw [r_gt, hfg]

    /-
      We now show that, for any function `f` that has the same ranking as a continuous function `h`,
      `∃ ψ`, a strictly increasing function, such that `f = ψ ∘ M f`. We apply this result to `f` and `h` latter in the proof.
    -/
    have exists_incr_fun :
        ∀ f, cont_shrd_rank f → ∃ ψ, StrictMonoOn ψ (M f '' univ) ∧ f = ψ ∘ M f := by
      rintro f ⟨h, h_cont, shrd_rank⟩

      /-
        As `f` shared the same ranking structure with a continuous function `h`, we replace `M f` by `M h`.
      -/
      rw [r_eq_imp_M_eq shrd_rank]

      -- We define some variables with lighter names for a more convenient usage.
      set M := M h
      set M_im := M '' univ

      /-
        For a specific value `y` of `M`, `f` is constant on `{x | M x = y}`
        This is quite intuitive, as `M x` represents the level-set `{y | h y < h x}`.
      -/
      have f_const_on_M : ∀ y ∈ M_im, const_on f {x | M x = y} := by
        intro y _
        by_cases h_ne : {x | M x = y}.Nonempty
        · have : Nonempty {x | M x = y} := Nonempty.to_subtype h_ne
          let x₁ := Classical.arbitrary {x | M x = y}
          use f x₁
          intro x₂ hx₂
          by_contra h_neq
          push Not at h_neq
          cases lt_or_gt_of_ne h_neq with
          | inl f_ineq =>
            have μ_ineq : M x₂ < M x₁ :=
              measure_ineq μ ((equiv_strc_ineq shrd_rank).mp f_ineq) h_cont finite_measure
            rw [x₁.2, hx₂] at μ_ineq
            exact (lt_self_iff_false y).mp μ_ineq
          | inr f_ineq =>
            have μ_ineq : M x₁ < M x₂ :=
              measure_ineq μ ((equiv_strc_ineq shrd_rank).mp f_ineq) h_cont finite_measure
            rw [x₁.2, hx₂] at μ_ineq
            exact (lt_self_iff_false y).mp μ_ineq
        have empty : {x | M x = y} = ∅ := not_nonempty_iff_eq_empty.mp h_ne
        use Classical.arbitrary ℝ
        intro _ hx
        rw [empty] at hx
        contradiction
      have const_ne : ∀ y ∈ M_im, {c | ∀ x ∈ {x | M x = y}, f x = c}.Nonempty :=
        fun y hy ↦ f_const_on_M y hy

      /-
        We define `ψ_im` as the function that, when applied to `y`,
        returns the unique value of `f` on `{x | M x = y}`.
      -/
      let ψ_im := fun (y : M_im) ↦ (const_ne y.1 y.2).some

      -- We show that `ψ_im` is strictly increasing.
      have ψ_im_strc_incr : StrictMono ψ_im := by

        /-
          We show a trivial result that allows us to arbitrary select elements
          in `{x | M x = y}` using Choice.
        -/
        have im_ne : ∀ {y}, y ∈ M_im → {x | M x = y}.Nonempty := by
          intro y hy
          obtain ⟨x, _, hx⟩ := hy
          exact nonempty_of_mem hx

        intro y₁ y₂ hy₁y₂

        /-
          We show this result by contradiction. Indeed, by selecting `x₁ ∈ {x | M x = y₁}` and
          `x₂ ∈ {x | M x = y₂}`, it allows us to show that `M x₁ < M x₂`. Moreover, the
          contradiction hypothesis allows us to show that `f x₂ ≤ f x₁ → M x₂ ≤ M x₁`,
          leading to a contradiction.
        -/
        by_contra h_contra
        push Not at h_contra
        let x₁ := (im_ne y₁.2).some
        let x₂ := (im_ne y₂.2).some
        have hx₁ := (im_ne y₁.2).some_mem
        have hx₂ := (im_ne y₂.2).some_mem
        have h_fx₁ : f x₁ = ψ_im y₁ := (const_ne y₁.1 y₁.2).some_mem x₁ hx₁
        have h_fx₂ : f x₂ = ψ_im y₂ := (const_ne y₂.1 y₂.2).some_mem x₂ hx₂
        rw [←h_fx₁, ←h_fx₂] at h_contra

        have netop : ∀ (A : Set α), μ A ≠ ⊤ := by
          intro A
          suffices h : μ A < ⊤ from LT.lt.ne_top h
          exact lt_of_le_of_lt (OuterMeasureClass.measure_mono μ fun ⦃a⦄ _ ↦ trivial) finite_measure
        have measure_hy₁y₂ : (M x₁).toReal < (M x₂).toReal := by
          suffices h : M x₁ < M x₂ from toReal_strict_mono (netop _) h
          rwa [hx₁, hx₂]
        have measure_hcontra : (M x₂).toReal ≤ (M x₁).toReal := by
          suffices h : M x₂ ≤ M x₁ from
            (toReal_le_toReal (netop _) (netop _)).mpr h
          exact OuterMeasureClass.measure_mono μ
              (fun y hy ↦ lt_of_le_of_lt' ((equiv_ineq shrd_rank).mp h_contra) hy)
        linarith

      /-
        We extend `ψ_im` to `ℝ≥0∞` by choosing an arbitrary real number if the argument does not
        lie in the image of `M`. This extension is just a matter of type checking and the chosen
        real number won't be used in practice.
      -/
      let ψ := fun y ↦ if h : y ∈ M_im then ψ_im ⟨y, h⟩ else Classical.arbitrary ℝ

      /-
        A trivial result stating that if `x` is in the image of `M`, the extension
        is equal to the original function.
      -/
      have ψ_eq_in_image : ∀ {x}, (hx : x ∈ M_im) → ψ x = ψ_im ⟨x, hx⟩ := by
        intro x hx
        unfold ψ
        split <;> trivial

      use ψ
      constructor
      · /-
          We show that `ψ` is strictly increasing on the image of M using `ψ_im_strc_incr`
          and `ψ_eq_in_image`.
        -/
        intro y₁ hy₁ y₂ hy₂ hy₁y₂
        rw [ψ_eq_in_image hy₁, ψ_eq_in_image hy₂]
        exact ψ_im_strc_incr hy₁y₂

      · -- For any `z`, `ψ (M z) = f z`. This allows us to prove that `f = ψ ∘ M`.
        have ψ_im_id : ∀ z, ψ_im ⟨M z, mem_image_of_mem M trivial⟩ = f z := by
          intro z
          have mem := (const_ne (M z) <| mem_image_of_mem M trivial).some_mem
          exact (mem z <| (fun x ↦ rfl) z).symm

        funext x
        have ψ_comp_M_eq_ψ_im : (ψ ∘ M) x = ψ_im ⟨M x, mem_image_of_mem M trivial⟩ := by
          rw [show (ψ ∘ M) x = ψ (M x) by rfl]
          exact ψ_eq_in_image <| mem_image_of_mem M trivial
        rw [ψ_comp_M_eq_ψ_im]
        exact (ψ_im_id x).symm

    /-
      We apply the previous result to `f` and `h` to get `ψ` such that `f = ψ ∘ M f`
      and `ψ'` such that `h = ψ' ∘ M h`.
    -/
    obtain ⟨ψ, hψ_incr, hψ_eq⟩ := exists_incr_fun f ⟨h, h_cont, h_rank⟩
    obtain ⟨ψ', hψ'_incr, hψ'_eq⟩ := exists_incr_fun h ⟨h, h_cont, rfl⟩

    /-
      As `ψ` is strictly increasing on the image of `M f`, it is injective on the same set.
      It allows to define the left inverse of `ψ`: `ψ_inv`.
    -/
    let ψ_inv := invFunOn ψ (M f '' univ)
    have left_inv : LeftInvOn ψ_inv ψ (M f '' univ) :=
      (strc_mono_on_imp_inj_on hψ_incr).leftInvOn_invFunOn
    use ψ' ∘ ψ_inv
    constructor
    · /-
        We show that `ψ' ∘ ψ_inv` is strictly increasing on the image of `f` by
        stating that, for any `x y ∈ f '' univ`, such that `x < y`, `∃ x' y'`
        such that `x = ψ (M f x')` and `y = ψ (M f y')`. Thus, showing that
        `ψ' ∘ ψ_inv x < ψ' ∘ ψ_inv y` is equivalent to show that `M f x' < M f y'`.
        As `ψ` is strictly increasing on the image of `M f` and as
        `x = ψ (M f x') < y = ψ (M f y')`, we deduce that `M f x' < M f y'`.
      -/
      intro x hx y hy hxy
      obtain ⟨x', hx'_M, hx'⟩ := hx
      obtain ⟨y', hy'_M, hy'⟩ := hy
      rw [hψ_eq] at hx' hy'
      rw [←hx', ←hy']
      rw [show (ψ' ∘ ψ_inv) ((ψ ∘ M f) x') = ψ' (ψ_inv (ψ (M f x'))) by rfl]
      rw [show (ψ' ∘ ψ_inv) ((ψ ∘ M f) y') = ψ' (ψ_inv (ψ (M f y'))) by rfl]
      rw [left_inv (by simp), left_inv (by simp)]
      rw [←r_eq_imp_M_eq h_rank] at hψ'_incr
      apply hψ'_incr (by simp) (by simp)
      rw [←hx', ←hy'] at hxy
      exact strc_mono_on_rev hψ_incr (by simp) (by simp) hxy

    · funext x
      rw [hψ_eq, show ((ψ' ∘ ψ_inv) ∘ ψ ∘ M f) x = ψ' (ψ_inv (ψ (M f x))) by rfl]
      rw [left_inv (mem_image_of_mem (M f) trivial), r_eq_imp_M_eq h_rank]
      exact congrFun hψ'_eq x

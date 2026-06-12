/-
Created in 2024 by Gaëtan Serré
-/

import Mathlib.Algebra.Lie.OfAssociative

open Function

variable {α β : Type*} [LinearOrder α][LinearOrder β]

lemma strc_mono_on_rev {f : α → β} {s : Set α} (h : StrictMonoOn f s) :
    ∀ {x y}, x ∈ s → y ∈ s → f x < f y → x < y := fun hx hy => (h.lt_iff_lt hx hy).mp

lemma strc_incr_imp_inj {f : α → β} (h : StrictMono f) : Injective f := h.injective

lemma strc_mono_on_imp_inj_on {f : α → β} {s : Set α} (h : StrictMonoOn f s) : Set.InjOn f s :=
  h.injOn

def const_on {α β : Type*} (f : α → β) (s : Set α) := ∃ c, ∀ x ∈ s, f x = c

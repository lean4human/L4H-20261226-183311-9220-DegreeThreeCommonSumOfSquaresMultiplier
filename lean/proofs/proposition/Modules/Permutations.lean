import Algebra

open Matrix
open scoped BigOperators

namespace Lavi

def six : Fin 6 → LaviPerm :=
  ![1, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2,
     Equiv.swap 0 1 * Equiv.swap 0 2, Equiv.swap 0 2 * Equiv.swap 0 1]

lemma six_inj : Function.Injective six := by decide

lemma six_covers (g : LaviPerm) :
    (g 3 = 3 ∧ g 4 = 4) ↔ ∃ i, six i = g := by
  constructor
  · rintro ⟨h₃,h₄⟩
    have hr (i : LaviIndex) (hi₃ : i ≠ 3) (hi₄ : i ≠ 4) :
        g i = 0 ∨ g i = 1 ∨ g i = 2 := by
      have h₃' : g i ≠ 3 := fun h => hi₃ (g.injective (h.trans h₃.symm))
      have h₄' : g i ≠ 4 := fun h => hi₄ (g.injective (h.trans h₄.symm))
      revert h₃' h₄'
      generalize g i = j
      fin_cases j <;> decide
    have h (a b c : LaviIndex)
        (ha : a = 0 ∨ a = 1 ∨ a = 2) (hb : b = 0 ∨ b = 1 ∨ b = 2)
        (hc : c = 0 ∨ c = 1 ∨ c = 2) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
        ∃ i : Fin 6, six i 0 = a ∧ six i 1 = b ∧ six i 2 = c := by
      revert ha hb hc hab hac hbc
      fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
    obtain ⟨i,hi⟩ := h (g 0) (g 1) (g 2)
      (hr 0 (by decide) (by decide)) (hr 1 (by decide) (by decide))
      (hr 2 (by decide) (by decide)) (g.injective.ne (by decide))
      (g.injective.ne (by decide)) (g.injective.ne (by decide))
    refine ⟨i, Equiv.ext fun j => ?_⟩
    have hf (i : Fin 6) : six i 3 = 3 ∧ six i 4 = 4 := by fin_cases i <;> decide
    fin_cases j
    · exact hi.1
    · exact hi.2.1
    · exact hi.2.2
    · exact (hf i).1.trans h₃.symm
    · exact (hf i).2.trans h₄.symm
  · rintro ⟨i,rfl⟩
    fin_cases i <;> decide

lemma six_sum {R : Type*} [AddCommMonoid R] (f : LaviPerm → R)
    (hz : ∀ g, ¬(g 3 = 3 ∧ g 4 = 4) → f g = 0) :
    ∑ g, f g = ∑ i : Fin 6, f (six i) := by
  classical
  rw [← Finset.sum_image (fun _ _ _ _ h => six_inj h)]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro g _ hg
  exact hz g (fun h => hg (by
    obtain ⟨i, hi⟩ := (six_covers g).mp h
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩))

end Lavi

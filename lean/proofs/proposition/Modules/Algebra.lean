import Target
import Mathlib.Algebra.MvPolynomial.Funext

open scoped BigOperators

namespace Lavi

lemma sos_map {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) {p : R} (hp : IsSumSq p) : IsSumSq (f p) := by
  induction hp with
  | zero => simp
  | sq_add a _ ih => simpa only [map_add, map_mul] using IsSumSq.sq_add (f a) ih

lemma sos_list {R : Type*} [Semiring R] {p : R} (hp : IsSumSq p) :
    ∃ l : List R, p = (l.map fun f => f * f).sum := by
  induction hp with
  | zero => exact ⟨[], rfl⟩
  | sq_add a _ ih =>
    obtain ⟨l, rfl⟩ := ih
    exact ⟨a :: l, rfl⟩

lemma sos_no_cancel {σ : Type*} {p q : MvPolynomial σ ℝ}
    (hp : IsSumSq p) (hq : IsSumSq q) (h : p + q = 0) : p = 0 := by
  apply MvPolynomial.funext
  intro x
  have h₁ := (sos_map (MvPolynomial.eval x) hp).nonneg
  have h₂ := (sos_map (MvPolynomial.eval x) hq).nonneg
  have he := congrArg (MvPolynomial.eval x) h
  simp only [map_add, map_zero] at he ⊢
  linarith

lemma sos_trailing {R : Type*} [CommRing R] [IsDomain R]
    (hcancel : ∀ {p q : R}, IsSumSq p → IsSumSq q → p+q=0 → p=0)
    {p : Polynomial R} (hp : IsSumSq p) : IsSumSq p.trailingCoeff := by
  induction hp with
  | zero => simp
  | @sq_add a s hs ih =>
    by_cases ha : a = 0
    · simpa [ha] using ih
    by_cases hsz : s = 0
    · rw [hsz, add_zero, Polynomial.trailingCoeff_mul]
      exact IsSumSq.mul_self _
    let f := a * a
    have hf : f ≠ 0 := mul_ne_zero ha ha
    have hfc : IsSumSq f.trailingCoeff := by
      rw [show f = a*a from rfl, Polynomial.trailingCoeff_mul]
      exact IsSumSq.mul_self _
    change IsSumSq ((f+s).trailingCoeff)
    let k := min f.natTrailingDegree s.natTrailingDegree
    have hzero (j : ℕ) (hj : j < k) : (f+s).coeff j = 0 := by
      rw [Polynomial.coeff_add,
        Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (hj.trans_le (min_le_left _ _)),
        Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (hj.trans_le (min_le_right _ _)), zero_add]
    have hc : IsSumSq ((f+s).coeff k) ∧ (f+s).coeff k ≠ 0 := by
      rw [Polynomial.coeff_add]
      rcases lt_trichotomy f.natTrailingDegree s.natTrailingDegree with h|h|h
      · dsimp [k]
        rw [min_eq_left h.le, Polynomial.coeff_eq_zero_of_lt_natTrailingDegree h, add_zero]
        exact ⟨hfc, Polynomial.coeff_natTrailingDegree_ne_zero.mpr hf⟩
      · dsimp [k]
        rw [min_eq_left h.le, h]
        refine ⟨((show IsSumSq (f.coeff s.natTrailingDegree) by rw [← h]; exact hfc).add ih), ?_⟩
        intro hz
        exact (Polynomial.coeff_natTrailingDegree_ne_zero.mpr hf)
          (hcancel hfc ih (by simpa only [Polynomial.trailingCoeff, h] using hz))
      · dsimp [k]
        rw [min_eq_right h.le, Polynomial.coeff_eq_zero_of_lt_natTrailingDegree h, zero_add]
        exact ⟨ih, Polynomial.coeff_natTrailingDegree_ne_zero.mpr hsz⟩
    have hk : (f+s).natTrailingDegree = k := by
      apply le_antisymm (Polynomial.natTrailingDegree_le_of_ne_zero hc.2)
      by_contra! he
      exact (Polynomial.coeff_natTrailingDegree_ne_zero.mpr (by
        intro h
        exact hc.2 (by simp [h]))) (hzero _ he)
    unfold Polynomial.trailingCoeff
    exact hk.symm ▸ hc.1

end Lavi

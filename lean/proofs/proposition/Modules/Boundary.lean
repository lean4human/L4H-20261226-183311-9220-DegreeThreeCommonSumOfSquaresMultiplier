import Scaling
import Diagonal

open Matrix MvPolynomial
open scoped BigOperators

namespace Lavi

noncomputable def anchorScale (S : Finset LaviIndex) (u : LaviIndex → ℝ) (i : LaviIndex) : ℝ :=
  if i ∈ S then Real.sqrt (u i) else 1

lemma anchorScale_pos (S : Finset LaviIndex) (u : LaviIndex → ℝ)
    (hu : ∀ i, 0 < u i) (i : LaviIndex) : 0 < anchorScale S u i := by
  unfold anchorScale
  split
  · exact Real.sqrt_pos.2 (hu i)
  · exact zero_lt_one

lemma constant_gram (i j : LaviIndex) :
    Polynomial.constantCoeff (gram i j) = if i = j ∧ i ∈ anchors then 1 else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [gram, Fin.sum_univ_five, frame, basis3, Xv, mon, anchors]

lemma constant_scaled_gram (S : Finset LaviIndex) (u : LaviIndex → ℝ)
    (hu : ∀ i, 0 < u i) (e : LaviPerm) (he : ∀ i, e i ∈ S ↔ i ∈ anchors)
    (i j : LaviIndex) :
    Polynomial.constantCoeff (scaleSubst e (anchorScale S u) (laviGram i j)) =
      MvPolynomial.C (diagonalOn S u i j) := by
  have hm (i : LaviIndex) : e.symm i ∈ anchors ↔ i ∈ S := by
    simpa using (he (e.symm i)).symm
  simp only [scale_gram, mon, map_mul, show ∀ r : P, Polynomial.constantCoeff (Polynomial.C r) = r from fun _ => Polynomial.coeff_C_zero, constant_gram,
    Equiv.apply_eq_iff_eq, hm]
  by_cases hij : i = j
  · subst j
    by_cases hi : i ∈ S
    · simp [hi, anchorScale, diagonalOn, ← sq, ← map_pow, Real.sq_sqrt (hu i).le]
    · simp [hi, diagonalOn]
  · simp [hij, diagonalOn]

lemma constant_multiplier (S : Finset LaviIndex) (u : LaviIndex → ℝ)
    (hu : ∀ i, 0 < u i) (e : LaviPerm) (he : ∀ i, e i ∈ S ↔ i ∈ anchors)
    (p : MvPolynomial LaviEntry ℝ) :
    Polynomial.constantCoeff (scaleSubst e (anchorScale S u)
      (MvPolynomial.aeval (fun j : LaviEntry => laviGram j.1 j.2) p)) =
      MvPolynomial.C (MvPolynomial.eval (fun j : LaviEntry => diagonalOn S u j.1 j.2) p) := by
  have h : Polynomial.constantCoeff.comp ((scaleSubst e (anchorScale S u)).toRingHom.comp
      (MvPolynomial.aeval (fun j : LaviEntry => laviGram j.1 j.2)).toRingHom) =
      MvPolynomial.C.comp (MvPolynomial.eval (fun j : LaviEntry => diagonalOn S u j.1 j.2)) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change Polynomial.constantCoeff (scaleSubst e (anchorScale S u)
        (MvPolynomial.aeval (fun j : LaviEntry => laviGram j.1 j.2) (MvPolynomial.C r))) =
        MvPolynomial.C (MvPolynomial.eval (fun j : LaviEntry => diagonalOn S u j.1 j.2) (MvPolynomial.C r))
      rw [aeval_C, AlgHom.commutes, eval_C, Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq]
      exact Polynomial.coeff_C_zero
    · intro j
      change Polynomial.constantCoeff (scaleSubst e (anchorScale S u)
        (MvPolynomial.aeval (fun k : LaviEntry => laviGram k.1 k.2) (MvPolynomial.X j))) =
        MvPolynomial.C (MvPolynomial.eval (fun k : LaviEntry => diagonalOn S u k.1 k.2) (MvPolynomial.X j))
      rw [aeval_X, eval_X]
      exact constant_scaled_gram S u hu e he j.1 j.2
  exact DFunLike.congr_fun h p

end Lavi

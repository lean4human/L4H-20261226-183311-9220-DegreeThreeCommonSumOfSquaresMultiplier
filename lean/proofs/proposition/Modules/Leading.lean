import Boundary

open MvPolynomial
open scoped BigOperators

namespace Lavi

lemma leading_obstruction (f : Q) (c k : ℝ) (hc : 0 < c) (hk : 0 < k)
    (hf : f.coeff 0 = MvPolynomial.C c)
    (h : IsSumSq (f * (Polynomial.C (MvPolynomial.C k) *
      (Polynomial.X^4 * Polynomial.C (MvPolynomial.C 2 * hardGap))))) : False := by
  have hfc : f.trailingCoeff = MvPolynomial.C c :=
    (Polynomial.trailingCoeff_eq_coeff_zero (by rw [hf]; exact MvPolynomial.C_ne_zero.mpr hc.ne')).trans hf
  have ht := Lavi.sos_trailing (fun ha hb hab => Lavi.sos_no_cancel ha hb hab) h
  rw [Polynomial.trailingCoeff_mul, hfc, Polynomial.trailingCoeff_mul,
    Polynomial.trailingCoeff_mul] at ht
  have htC (r : Lavi.P) : (Polynomial.C r).trailingCoeff = r := by
    by_cases hr : r = 0
    · simp [hr]
    · exact (Polynomial.trailingCoeff_eq_coeff_zero (by simpa using hr)).trans (by simp)
  have htX : ((Polynomial.X : Lavi.Q)^4).trailingCoeff = 1 := by
    simp [Polynomial.trailingCoeff, Polynomial.natTrailingDegree_X_pow]
  rw [htC, htC, htX, one_mul, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul] at ht
  let k₀ := c * k * 2
  have hk₀ : 0 < k₀ := mul_pos (mul_pos hc hk) (by norm_num)
  change IsSumSq (MvPolynomial.C k₀ * Lavi.hardGap) at ht
  let b : Lavi.P := MvPolynomial.C (Real.sqrt k₀⁻¹)
  have hb : b * b = MvPolynomial.C k₀⁻¹ := by
    rw [show b * b = b^2 from (pow_two b).symm]
    simp only [b, ← map_pow, Real.sq_sqrt (inv_nonneg.mpr hk₀.le)]
  have hf' := (IsSumSq.mul_self b).mul ht
  rw [hb, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hk₀.ne', map_one, one_mul] at hf'
  exact Lavi.hardGap_not_sos hf'

end Lavi

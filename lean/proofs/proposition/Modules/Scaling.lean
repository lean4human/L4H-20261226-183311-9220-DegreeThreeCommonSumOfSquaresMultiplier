import Specialization


open Matrix MvPolynomial
open scoped BigOperators

namespace Lavi

def anchors : Finset LaviIndex := {0,3,4}

lemma perm_anchors (S : Finset LaviIndex) (hS : S.card = 3) :
    ∃ e : LaviPerm, ∀ i, e i ∈ S ↔ i ∈ anchors := by
  obtain ⟨e,he⟩ := Equiv.Perm.exists_map_finset_eq anchors S ((by decide : anchors.card = 3).trans hS.symm)
  exact ⟨e, fun i => by rw [← he]; simp⟩

noncomputable def scaleSubst (e : LaviPerm) (s : LaviIndex → ℝ) : LaviPolynomial →ₐ[ℝ] Q :=
  MvPolynomial.aeval fun v => Sum.elim
    (fun j : LaviEntry => mon (MvPolynomial.C (s j.2)) * frame (e.symm j.1) (e.symm j.2))
    (fun g => z (e.symm.permCongr g)) v

lemma scale_gram (e : LaviPerm) (s : LaviIndex → ℝ) (i j : LaviIndex) :
    scaleSubst e s (laviGram i j) =
      mon (MvPolynomial.C (s i * s j)) * gram (e.symm i) (e.symm j) := by
  simp only [scaleSubst, laviGram, map_sum, map_mul, aeval_X, Sum.elim_inl, gram, mon,
    Finset.mul_sum]
  rw [← e.symm.sum_comp (fun r => (Polynomial.C (MvPolynomial.C (s i)) * Polynomial.C (MvPolynomial.C (s j))) *
    (frame r (e.symm i) * frame r (e.symm j)))]
  apply Finset.sum_congr rfl
  intro r _
  ring

lemma scale_Z (e : LaviPerm) (s : LaviIndex → ℝ) (g : LaviPerm) :
    scaleSubst e s (laviZ g) = z (e.symm.permCongr g) := by
  have hsum :
      ∑ h : LaviPerm, (if Equiv.Perm.sign h = 1 then z (e.symm.permCongr h)
        else -z (e.symm.permCongr h)) = 0 := by
    rw [← sign_cancels, ← e.symm.permCongr.sum_comp (fun h =>
      if Equiv.Perm.sign h = 1 then z h else -z h)]
    apply Finset.sum_congr rfl
    intro h _
    rw [Equiv.Perm.sign_permCongr]
  have hz (h : LaviPerm) : scaleSubst e s (laviX h) = z (e.symm.permCongr h) := by
    simp [scaleSubst, laviX]
  unfold laviZ
  rw [map_sub,hz]
  suffices h : scaleSubst e s
      (if g = 1 then ∑ h : LaviPerm, if Equiv.Perm.sign h = 1 then laviX h else -laviX h
        else 0) = 0 by rw [h,sub_zero]
  split
  · rw [map_sum, ← hsum]
    apply Finset.sum_congr rfl
    intro h _
    split <;> simp_all
  · exact map_zero _

noncomputable def scaleFactor (s : LaviIndex → ℝ) : ℝ := (∏ i, s i)^2

lemma scale_prod (e : LaviPerm) (s : LaviIndex → ℝ) (g h : LaviPerm) :
    (∏ i : LaviIndex, scaleSubst e s (laviGram (g i) (h i))) =
      mon (MvPolynomial.C (scaleFactor s)) *
        ∏ i : LaviIndex, gram (e.symm (g i)) (e.symm (h i)) := by
  simp_rw [scale_gram]
  rw [Finset.prod_mul_distrib]
  congr 1
  unfold mon scaleFactor
  rw [← map_prod, ← map_prod, Finset.prod_mul_distrib, Equiv.prod_comp g s, Equiv.prod_comp h s, pow_two]

end Lavi

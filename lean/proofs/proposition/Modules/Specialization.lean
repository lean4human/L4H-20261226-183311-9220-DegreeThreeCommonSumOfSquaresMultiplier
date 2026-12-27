import Permutations
import NoSOS

open Matrix MvPolynomial
open scoped BigOperators

namespace Lavi

abbrev Q := Polynomial P

noncomputable def mon (p : P) := Polynomial.C p

noncomputable def Xv (i j : Fin 2) : Q := mon (MvPolynomial.X (i.succ,j))

noncomputable def basis3 : Matrix (Fin 3) (Fin 3) Q :=
  !![1,0,0; Polynomial.X * Xv 0 0,Polynomial.X * Xv 0 1,0;
     Polynomial.X * Xv 1 0,Polynomial.X * Xv 1 1,0]

noncomputable def frame (i j : LaviIndex) : Q :=
  if hi : i.val < 3 then
    if hj : j.val < 3 then basis3 ⟨j.val,hj⟩ ⟨i.val,hi⟩ else 0
  else if i = j then 1 else 0

noncomputable def gram (i j : LaviIndex) : Q :=
  ∑ r : LaviIndex, frame r i * frame r j

noncomputable def x₃ : LaviIndex → Q :=
  ![0, mon (MvPolynomial.X (0,0)), mon (MvPolynomial.X (0,1)), 0, 0]

noncomputable def z (g : LaviPerm) : Q :=
  if g 3 = 3 ∧ g 4 = 4 then x₃ (g 0) else 0

noncomputable def subst : LaviPolynomial →ₐ[ℝ] Q :=
  MvPolynomial.aeval fun v => Sum.elim (fun e => frame e.1 e.2) z v

lemma frame_fixed_row (i j : LaviIndex) (hi : 3 ≤ i.val) :
    frame i j = if i = j then 1 else 0 := by simp [frame, Nat.not_lt.mpr hi]

lemma frame_fixed_col (i j : LaviIndex) (hj : 3 ≤ j.val) :
    frame i j = if i = j then 1 else 0 := by
  by_cases h : i.val < 3
  · simp [frame, h, Nat.not_lt.mpr hj, show i ≠ j from fun he => by subst j; omega]
  · simp [frame, h]

lemma gram_fixed_right (i j : LaviIndex) (hj : 3 ≤ j.val) :
    gram i j = if j = i then 1 else 0 := by
  classical
  simp only [gram, frame_fixed_col _ j hj, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, frame_fixed_row j i hj]

lemma gram_symm (i j : LaviIndex) : gram i j = gram j i := by
  simp only [gram, mul_comm]

lemma gram_fixed_left (i j : LaviIndex) (hi : 3 ≤ i.val) :
    gram i j = if i = j then 1 else 0 := by
  rw [gram_symm, gram_fixed_right _ _ hi]

lemma eval_gram (i j : LaviIndex) : subst (laviGram i j) = gram i j := by
  simp [subst,laviGram,gram]

lemma sign_cancels :
    ∑ h : LaviPerm, (if Equiv.Perm.sign h = 1 then z h else -z h) = 0 := by
  rw [six_sum _ (fun g hg => by simp [z,hg])]
  rw [Fin.sum_univ_six]
  have h (i : Fin 6) : z (six i) = ![0, mon (MvPolynomial.X (0,0)),
      mon (MvPolynomial.X (0,1)), 0, mon (MvPolynomial.X (0,1)),
      mon (MvPolynomial.X (0,0))] i := by fin_cases i <;> rfl
  have hs (i : Fin 6) : (Equiv.Perm.sign (six i) = 1) ↔ i = 0 ∨ i = 4 ∨ i = 5 := by
    fin_cases i <;> decide
  simp [h,hs]

lemma eval_Z (g : LaviPerm) : subst (laviZ g) = z g := by
  unfold laviZ laviX
  rw [map_sub]
  rw [show subst (MvPolynomial.X (Sum.inr g)) = z g by simp [subst]]
  by_cases hg : g = 1
  · simp only [hg, ite_true, map_sum]
    have e (h : LaviPerm) :
        subst (if Equiv.Perm.sign h = 1 then MvPolynomial.X (Sum.inr h)
          else -(MvPolynomial.X (Sum.inr h))) =
          if Equiv.Perm.sign h = 1 then z h else -z h := by
      split <;> simp [subst]
    simp only [e, sign_cancels, sub_zero]
  · simp [hg]

lemma permanent_restrict :
    subst (laviGram.permanent) = ∑ i : Fin 6, ∏ j : LaviIndex, gram (six i j) j := by
  simp only [Matrix.permanent, map_sum, map_prod, eval_gram]
  apply six_sum
  intro g hg
  by_cases h₃ : g 3 = 3
  · have h₄ : g 4 ≠ 4 := fun h => hg ⟨h₃,h⟩
    apply Finset.prod_eq_zero (Finset.mem_univ (4:LaviIndex))
    rw [gram_fixed_right _ _ (by decide), ite_eq_right (Ne.symm h₄)]
  · apply Finset.prod_eq_zero (Finset.mem_univ (3:LaviIndex))
    rw [gram_fixed_right _ _ (by decide), ite_eq_right (Ne.symm h₃)]

lemma gap_restrict :
    subst laviGap =
      (∑ i : Fin 6, ∏ j : LaviIndex, gram (six i j) j) *
        (∑ g : Fin 6, z (six g) ^ 2) -
      ∑ g : Fin 6, ∑ h : Fin 6,
        (∏ i : LaviIndex, gram (six g i) (six h i)) * z (six g) * z (six h) := by
  let W (g h : LaviPerm) : Q := (∏ i : LaviIndex, gram (g i) (h i)) * z g * z h
  have hW : (∑ g : LaviPerm, ∑ h : LaviPerm, W g h) =
      ∑ g : Fin 6, ∑ h : Fin 6, W (six g) (six h) := by
    rw [six_sum (fun g => ∑ h : LaviPerm, W g h) (fun g hg => by simp [W,z,hg])]
    apply Finset.sum_congr rfl
    intro g _
    exact six_sum _ (fun h hh => by simp [W,z,hh])
  have hn : (∑ g : LaviPerm, z g ^ 2) = ∑ g : Fin 6, z (six g) ^ 2 :=
    six_sum _ (fun g hg => by simp [z,hg])
  have hd : subst (∑ g : LaviPerm, ∑ h : LaviPerm,
      (∏ i : LaviIndex, laviGram (g i) (h i)) * laviZ g * laviZ h) =
      ∑ g : Fin 6, ∑ h : Fin 6, W (six g) (six h) := by
    simpa only [map_sum, map_mul, map_prod, eval_gram, eval_Z, W] using hW
  simp only [laviGap, map_sub, map_mul, permanent_restrict, hd]
  rw [show subst (∑ g : LaviPerm, laviZ g ^ 2) = ∑ g : Fin 6, z (six g) ^ 2 by
    simpa only [map_sum, map_pow, eval_Z] using hn]

lemma specialize_gap : subst laviGap = Polynomial.X^4 * Polynomial.C (MvPolynomial.C 2 * hardGap) := by
  rw [gap_restrict]
  simp [Fin.sum_univ_six, Fin.prod_univ_five, six, z, x₃, gram, Fin.sum_univ_five, frame,
    basis3, mon, Xv, hardGap, gapForm, map_ofNat, Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  ring

end Lavi

import Algebra

open MvPolynomial
open scoped BigOperators

namespace Lavi

abbrev V := Fin 3 × Fin 2
abbrev P := MvPolynomial V ℝ
abbrev Exp := V →₀ ℕ

noncomputable def wt (a : Exp) (i : Fin 3) : ℕ := a (i,0) + a (i,1)

noncomputable def eraseBlock (i : Fin 3) : P →ₐ[ℝ] P :=
  MvPolynomial.aeval fun v => if v.1 = i then 0 else X v

lemma eraseBlock_monomial (i : Fin 3) (a : Exp) (r : ℝ) :
    eraseBlock i (monomial a r) = if wt a i = 0 then monomial a r else 0 := by
  classical
  rw [eraseBlock, aeval_monomial]
  by_cases h : wt a i = 0
  · rw [ite_eq_left h, monomial_eq]
    congr 1
    apply Finset.prod_congr rfl
    intro v hv
    have hn : v.1 ≠ i := by
      intro he
      have hm := Finsupp.mem_support_iff.mp hv
      rcases v with ⟨u,w⟩
      change u = i at he
      subst u
      fin_cases w <;> simp_all [wt]
    simp only [ite_eq_right hn]
  · rw [ite_eq_right h]
    have ho : a (i,0) ≠ 0 ∨ a (i,1) ≠ 0 := by
      by_contra! hn
      exact h (by simp [wt, hn.1, hn.2])
    have hzero (j : Fin 2) (hj : a (i,j) ≠ 0) :
        (a.prod fun n k => (if n.1 = i then (0:P) else X n)^k) = 0 := by
      apply Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hj)
      simp [hj]
    rcases ho with h₀|h₁
    · rw [hzero 0 h₀, mul_zero]
    · rw [hzero 1 h₁, mul_zero]

lemma coeff_eraseBlock (i : Fin 3) (f : P) (a : Exp) (h : wt a i = 0) :
    (eraseBlock i f).coeff a = f.coeff a := by
  classical
  induction f using MvPolynomial.induction_on' with
  | monomial d r =>
    by_cases he : d = a
    · subst d
      rw [eraseBlock_monomial, ite_eq_left h]
    · by_cases hn : wt d i = 0
      · rw [eraseBlock_monomial, ite_eq_left hn]
      · simp [eraseBlock_monomial, hn, coeff_monomial, he]
  | add p q hp hq => simp [hp,hq]

lemma sos_erase_terms {q : P} {l : List P} (h : q = (l.map fun f => f*f).sum)
    {i : Fin 3} (hi : eraseBlock i q = 0) {f : P} (hf : f ∈ l) :
    eraseBlock i f = 0 := by
  rw [h] at hi
  apply MvPolynomial.funext
  intro y
  have hlist : (l.map fun g => (MvPolynomial.eval y (eraseBlock i g))^2).sum = 0 := by
    have he : (MvPolynomial.eval y (eraseBlock i ((l.map fun f => f*f).sum))) =
        (l.map fun g => (MvPolynomial.eval y (eraseBlock i g))^2).sum := by
      clear hi hf h
      induction l with
      | nil => simp
      | cons a l ih => simp [ih,pow_two]
    rw [← he, hi]
    simp
  have ht (l : List P) :
      (l.map fun g => (MvPolynomial.eval y (eraseBlock i g))^2).sum = 0 →
        ∀ f ∈ l, MvPolynomial.eval y (eraseBlock i f) = 0 := by
    induction l with
    | nil => simp
    | cons a l ih =>
      intro h₀ b hb
      have hnn : 0 ≤ (l.map fun g => (MvPolynomial.eval y (eraseBlock i g))^2).sum :=
        List.sum_nonneg (by
          intro c hc
          obtain ⟨_,_,rfl⟩ := List.mem_map.mp hc
          positivity)
      simp only [List.map_cons, List.sum_cons] at h₀
      rcases List.mem_cons.mp hb with rfl|hb
      · nlinarith
      · exact ih (by nlinarith [sq_nonneg (MvPolynomial.eval y (eraseBlock i a))]) b hb
  simpa using ht l hlist f hf

noncomputable def triExp (a b c : Fin 2) : Exp :=
  Finsupp.single (0,a) 1 + Finsupp.single (1,b) 1 + Finsupp.single (2,c) 1

lemma triExp_inj : Function.Injective (fun p : Fin 2 × Fin 2 × Fin 2 => triExp p.1 p.2.1 p.2.2) := by
  intro ⟨i,j,k⟩ ⟨a,b,c⟩ h
  have he (j : V) := DFunLike.congr_fun h j
  have h₁ : i = a := by
    by_contra hn
    have e := he (0,i)
    simp [triExp, Ne.symm hn] at e
  have h₂ : j = b := by
    by_contra hn
    have e := he (1,j)
    simp [triExp, Ne.symm hn] at e
  have h₃ : k = c := by
    by_contra hn
    have e := he (2,k)
    simp [triExp, Ne.symm hn] at e
  simp [h₁,h₂,h₃]

lemma wt_triExp (a b c : Fin 2) (i : Fin 3) : wt (triExp a b c) i = 1 := by
  fin_cases i <;> fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [wt,triExp]

lemma triExp_exists (d : Exp) (hd : ∀ i, wt d i = 1) :
    ∃ a b c, triExp a b c = d := by
  have h (i : Fin 3) : d (i,0) = 1 ∧ d (i,1) = 0 ∨ d (i,0) = 0 ∧ d (i,1) = 1 := by
    have h₀ := hd i
    dsimp [wt] at h₀
    omega
  choose a ha using fun i => show ∃ j : Fin 2, ∀ k : Fin 2, d (i,k) = if k = j then 1 else 0 from by
    rcases h i with h₀|h₁
    · exact ⟨0, by intro k; fin_cases k <;> simp [h₀.1, h₀.2]⟩
    · exact ⟨1, by intro k; fin_cases k <;> simp [h₁.1, h₁.2]⟩
  refine ⟨a 0, a 1, a 2, ?_⟩
  ext ⟨i,j⟩
  fin_cases i <;> simp [triExp, ha, Finsupp.single_apply, eq_comm]

noncomputable def triPart (f : P) : P :=
  ∑ t : Fin 2 × Fin 2 × Fin 2, monomial (triExp t.1 t.2.1 t.2.2) (f.coeff (triExp t.1 t.2.1 t.2.2))

lemma coeff_triPart_in (f : P) (d : Exp) (hd : ∀ i, wt d i = 1) :
    (triPart f).coeff d = f.coeff d := by
  classical
  obtain ⟨a,b,c,rfl⟩ := triExp_exists d hd
  simp only [triPart, MvPolynomial.coeff_sum, coeff_monomial]
  rw [Finset.sum_eq_single (a,b,c)]
  · simp
  · intro t _ ht
    rw [ite_eq_right (fun h => ht (triExp_inj h))]
  · simp

lemma coeff_triPart_out (f : P) (d : Exp) (hd : ¬ ∀ i, wt d i = 1) :
    (triPart f).coeff d = 0 := by
  classical
  simp only [triPart, MvPolynomial.coeff_sum, coeff_monomial]
  apply Finset.sum_eq_zero
  rintro ⟨a,b,c⟩ _
  rw [ite_eq_right (fun (h : triExp a b c = d) => hd (by rw [← h]; exact wt_triExp a b c))]

lemma coeff_sq_triPart (f : P) (d : Exp)
    (hf : ∀ i, eraseBlock i f = 0) :
    (triPart f * triPart f).coeff d =
      if ∀ i, wt d i = 2 then (f*f).coeff d else 0 := by
  classical
  rw [MvPolynomial.coeff_mul]
  by_cases hd : ∀ i, wt d i = 2
  · rw [ite_eq_left hd, MvPolynomial.coeff_mul]
    apply Finset.sum_congr rfl
    rintro ⟨a,b⟩ hab
    have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    have hw (i) : wt a i + wt b i = 2 := by
      have h := hd i
      rw [← he] at h
      simp only [wt, Finsupp.add_apply] at *
      omega
    by_cases h : ∀ i, wt a i = 1
    · have hb (i) : wt b i = 1 := by have := hw i; have := h i; omega
      rw [coeff_triPart_in f a h, coeff_triPart_in f b hb]
    · rw [coeff_triPart_out f a h, zero_mul]
      push Not at h
      obtain ⟨i,hi⟩ := h
      have h₂ := hw i
      have hzero : wt a i = 0 ∨ wt b i = 0 := by omega
      rcases hzero with hz|hz
      · have hz' := coeff_eraseBlock i f a hz
        simp only [hf i, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hz'
        rw [← hz',zero_mul]
      · have hz' := coeff_eraseBlock i f b hz
        simp only [hf i, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hz'
        rw [← hz',mul_zero]
  · rw [ite_eq_right hd]
    apply Finset.sum_eq_zero
    rintro ⟨a,b⟩ hab
    have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    by_cases h : ∀ i, wt a i = 1
    · have hb : ¬ ∀ i, wt b i = 1 := by
        intro hb
        apply hd
        intro i
        rw [← he]
        have h₀ := h i
        have h₁ := hb i
        simp only [wt, Finsupp.add_apply] at *
        omega
      rw [coeff_triPart_out f b hb, mul_zero]
    · rw [coeff_triPart_out f a h, zero_mul]

theorem trilinear_squares {q : P} (hq : IsSumSq q)
    (hdeg : ∀ d, q.coeff d ≠ 0 → ∀ i, wt d i = 2)
    (he : ∀ i, eraseBlock i q = 0) :
    ∃ l : List P, q = (l.map fun f => triPart f * triPart f).sum := by
  obtain ⟨l,hl⟩ := sos_list hq
  have hz (f : P) (hf : f ∈ l) (i : Fin 3) : eraseBlock i f = 0 :=
    sos_erase_terms hl (he i) hf
  refine ⟨l, ?_⟩
  ext d
  have hh : ((l.map fun f => triPart f * triPart f).sum).coeff d =
      if ∀ i, wt d i = 2 then ((l.map fun f => f*f).sum).coeff d else 0 := by
    clear hq hdeg he hl
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
      rw [coeff_sq_triPart a d (hz a (by simp))]
      rw [ih (fun f hf => hz f (by simp [hf]))]
      split <;> simp
  rw [hh, ← hl]
  split
  · rfl
  · by_contra h
    exact ‹¬ ∀ i, wt d i = 2› (hdeg d h)

end Lavi

import Permutations

open MvPolynomial Matrix
open scoped BigOperators

namespace Lavi

def diagonalOn (S : Finset LaviIndex) (u : LaviIndex → ℝ) : Matrix LaviIndex LaviIndex ℝ :=
  Matrix.diagonal fun i => if i ∈ S then u i else 0

lemma diagonal_eval_monomial (S : Finset LaviIndex) (u : LaviIndex → ℝ)
    (e : LaviEntry →₀ ℕ) (r : ℝ) :
    MvPolynomial.eval (fun j : LaviEntry => diagonalOn S u j.1 j.2) (monomial e r) =
      r * e.prod fun j n => (diagonalOn S u j.1 j.2)^n := by
  simp [MvPolynomial.eval_monomial]

theorem exists_positive_triple (p : MvPolynomial LaviEntry ℝ) (hd : p.totalDegree ≤ 3)
    (hp : ∀ A : Matrix LaviIndex LaviIndex ℝ, A.PosSemidef →
      (∀ i : LaviIndex, 0 < A i i) →
      0 < MvPolynomial.eval (fun e : LaviEntry => A e.1 e.2) p) :
    ∃ S : Finset LaviIndex, S.card = 3 ∧ ∃ u : LaviIndex → ℝ,
      (∀ i, 0 < u i) ∧
      0 < MvPolynomial.eval (fun e : LaviEntry => diagonalOn S u e.1 e.2) p := by
  classical
  let F (S : Finset LaviIndex) (u : LaviIndex → ℝ) :=
    MvPolynomial.eval (fun e : LaviEntry => diagonalOn S u e.1 e.2) p
  have Fnonneg (S : Finset LaviIndex) (u : LaviIndex → ℝ) (hu : ∀ i, 0 < u i) :
      0 ≤ F S u := by
    let g (t : ℝ) := MvPolynomial.eval (fun e : LaviEntry =>
      (Matrix.diagonal fun i => if i ∈ S then u i else t) e.1 e.2) p
    have he : g 0 = F S u := rfl
    have hc : Continuous g := by
      unfold g
      rw [p.as_sum]
      simp only [map_sum]
      apply continuous_finsetSum
      intro e _
      simp only [MvPolynomial.eval_monomial, Finsupp.prod]
      apply continuous_const.mul
      apply continuous_finsetProd
      rintro ⟨i,j⟩ _
      by_cases hij : i = j
      · subst j
        by_cases hi : i ∈ S
        · simp [hi]; fun_prop
        · simp [hi]; fun_prop
      · simp [hij]; fun_prop
    rw [← he]
    apply le_of_tendsto_of_tendsto (f := fun _ : ℝ => 0) (b := nhdsWithin 0 (Set.Ioi 0))
      tendsto_const_nhds (hc.continuousAt.mono_left nhdsWithin_le_nhds)
    filter_upwards [eventually_mem_nhdsWithin (s := Set.Ioi (0:ℝ))] with t ht
    have hpos (i : LaviIndex) : 0 < if i ∈ S then u i else t := by
      split
      · exact hu i
      · exact ht
    have hA : (Matrix.diagonal fun i => if i ∈ S then u i else t).PosSemidef :=
      Matrix.PosSemidef.diagonal fun i => (hpos i).le
    exact (hp _ hA (by simpa using hpos)).le
  by_contra! h
  have Hz (S : Finset LaviIndex) (hS : S.card = 3) :
      ∀ u : LaviIndex → ℝ, F S u = 0 := by
    let q : MvPolynomial LaviIndex ℝ :=
      MvPolynomial.aeval (fun j : LaviEntry => if j.1 = j.2 ∧ j.1 ∈ S then X j.1 else 0) p
    have he (u : LaviIndex → ℝ) : MvPolynomial.eval u q = F S u := by
      unfold q F
      have e : (MvPolynomial.eval u).comp (MvPolynomial.aeval (fun j : LaviEntry =>
          if j.1 = j.2 ∧ j.1 ∈ S then X j.1 else 0)).toRingHom =
          MvPolynomial.eval (fun e : LaviEntry => diagonalOn S u e.1 e.2) := by
        apply MvPolynomial.ringHom_ext
        · intro r
          simp
        · intro ⟨i,j⟩
          simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
            MvPolynomial.aeval_X, MvPolynomial.eval_X, diagonalOn, Matrix.diagonal_apply]
          by_cases h : i = j
          · subst j; simp; split <;> simp
          · simp [h]
      exact DFunLike.congr_fun e p
    have hq : q = 0 := by
      apply MvPolynomial.funext_set (s := fun _ : LaviIndex => Set.Ioi (0:ℝ))
        (fun _ => Set.Ioi_infinite _)
      intro u hu
      have hu' (i : LaviIndex) : 0 < u i := hu i (Set.mem_univ i)
      rw [he, map_zero]
      exact le_antisymm (h S hS u hu') (Fnonneg S u hu')
    intro u
    rw [← he, hq, map_zero]
  have Hzsmall (S : Finset LaviIndex) (hS : S.card ≤ 3) (u : LaviIndex → ℝ) :
      F S u = 0 := by
    obtain ⟨T,hST,hT⟩ := Finset.exists_subsuperset_card_eq
      (show S ⊆ Finset.univ from Finset.subset_univ S) hS (by decide : 3 ≤ Finset.univ.card)
    have he : diagonalOn S u = diagonalOn T (fun i => if i ∈ S then u i else 0) := by
      ext i j
      by_cases hij : i = j
      · subst j
        by_cases hi : i ∈ S
        · simp [diagonalOn, hi, hST hi]
        · simp [diagonalOn, hi]
      · simp [diagonalOn, Matrix.diagonal_apply_ne _ hij]
    unfold F
    rw [he]
    exact Hz T hT.2 _
  have hz : F Finset.univ (fun _ => 1) = 0 := by
    let w (S : Finset LaviIndex) : ℤ :=
      if S.card = 3 then 1 else if S.card = 2 then -2 else if S.card = 1 then 3 else -4
    let U := (Finset.univ : Finset LaviIndex)
    let family := U.powerset.filter (fun S => S.card ≤ 3)
    have hs : (∑ S ∈ family, (w S : ℝ) * F S (fun _ => 1)) =
        F Finset.univ (fun _ => 1) := by
      unfold F
      rw [p.as_sum]
      simp only [map_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro e he
      have hecard : e.support.card ≤ 3 := by
        calc
          e.support.card = ∑ _ ∈ e.support, (1:ℕ) := by simp
          _ ≤ ∑ j ∈ e.support, e j := Finset.sum_le_sum fun j hj => Nat.one_le_iff_ne_zero.mpr
            (Finsupp.mem_support_iff.mp hj)
          _ ≤ 3 := (MvPolynomial.le_totalDegree he).trans hd
      let D := e.support.image Prod.fst
      have hD : D.card ≤ 3 := (Finset.card_image_le).trans hecard
      have hval (S : Finset LaviIndex) :
          MvPolynomial.eval (fun e : LaviEntry => diagonalOn S (fun _ => 1) e.1 e.2)
              (monomial e (p.coeff e)) =
            if (∀ j ∈ e.support, j.1 = j.2) ∧ D ⊆ S then p.coeff e else 0 := by
        rw [diagonal_eval_monomial]
        by_cases hS : (∀ j ∈ e.support, j.1 = j.2) ∧ D ⊆ S
        · rw [ite_eq_left hS]
          have hprod : (e.prod fun j n => diagonalOn S (fun _ => 1) j.1 j.2 ^ n) = 1 := by
            apply Finset.prod_eq_one
            intro j hj
            have hjS : j.1 ∈ S := hS.2 (Finset.mem_image_of_mem _ hj)
            have hjd : j.1 = j.2 := hS.1 j hj
            simp [diagonalOn, ← hjd, hjS]
          rw [hprod, mul_one]
        · rw [ite_eq_right hS]
          have hz : ∃ j ∈ e.support, diagonalOn S (fun _ => 1) j.1 j.2 = 0 := by
            by_contra! hn
            apply hS
            constructor
            · intro j hj
              by_contra he
              exact hn j hj (by simp [diagonalOn, he])
            · intro i hi
              obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
              by_contra hc
              exact hn j hj (by simp [diagonalOn, Matrix.diagonal_apply, hc])
          obtain ⟨j,hj,hz⟩ := hz
          rw [Finsupp.prod, Finset.prod_eq_zero hj (by simp [hz, Finsupp.mem_support_iff.mp hj]), mul_zero]
      simp_rw [hval]
      by_cases hdg : ∀ j ∈ e.support, j.1 = j.2
      · have hc (S : Finset LaviIndex) :
            ((∀ j ∈ e.support, j.1 = j.2) ∧ D ⊆ S) = (D ⊆ S) :=
          propext (⟨And.right, fun h => ⟨hdg,h⟩⟩)
        simp only [hc, Finset.subset_univ]
        have hInt : ∀ D : Finset LaviIndex, D.card ≤ 3 →
            (∑ S ∈ family, w S * (if D ⊆ S then 1 else 0)) = 1 := by decide
        have hh := hInt D hD
        have hR : (∑ S ∈ family, (w S : ℝ) * (if D ⊆ S then (1:ℝ) else 0)) = 1 := by
          exact_mod_cast hh
        calc
          _ = (∑ S ∈ family, (w S : ℝ) * (if D ⊆ S then (1:ℝ) else 0)) * p.coeff e := by
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro S _
            by_cases hDS : D ⊆ S <;> simp only [hDS, ite_true, ite_false, mul_one, mul_zero, zero_mul]
          _ = _ := by rw [hR, one_mul, ite_eq_left ⟨hdg, trivial⟩]
      · simp only [hdg, false_and, ite_false, mul_zero, Finset.sum_const_zero]
    rw [← hs]
    apply Finset.sum_eq_zero
    intro S hS
    rw [Hzsmall S (Finset.mem_filter.mp hS).2, mul_zero]
  exact (ne_of_gt (hp (1 : Matrix LaviIndex LaviIndex ℝ) Matrix.PosSemidef.one (by simp)))
    (by simpa [F,diagonalOn] using hz)

end Lavi

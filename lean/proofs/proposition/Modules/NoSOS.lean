import Multilinear

open MvPolynomial
open scoped BigOperators

namespace Lavi

noncomputable def gapForm {R : Type*} [CommRing R] (p q a b c d : R) : R :=
  (a*c)^2 * (2*(p^2+q^2+(q-p)^2)) + (a*d)^2*p^2 + (b*c)^2*q^2 +
    (b*d)^2*(q-p)^2 + a*c*b*d*(p^2+q^2+3*(q-p)^2)

noncomputable def hardGap : P :=
  gapForm (X (0,0)) (X (0,1)) (X (1,0)) (X (1,1)) (X (2,0)) (X (2,1))

def point {R : Type*} (p q a b c d : R) : V → R :=
  fun i => (![![p,q],![a,b],![c,d]] : Fin 3 → Fin 2 → R) i.1 i.2

lemma hardGap_eval (p q a b c d : ℝ) :
    MvPolynomial.eval (point p q a b c d) hardGap = gapForm p q a b c d := by
  simp [hardGap,gapForm,point]

lemma hardGap_erase (i : Fin 3) : eraseBlock i hardGap = 0 := by
  fin_cases i <;> simp [hardGap,gapForm,eraseBlock]

noncomputable def blockWt (i : Fin 3) (v : V) : ℕ := if v.1 = i then 1 else 0

lemma blockWt_eq (i : Fin 3) (e : Exp) : Finsupp.weight (blockWt i) e = wt e i := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  fin_cases i <;> simp [blockWt, wt, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two]

lemma hardGap_degrees (e : Exp) (he : hardGap.coeff e ≠ 0) :
    ∀ i, wt e i = 2 := by
  intro i
  rw [← blockWt_eq]
  let w := blockWt i
  have hp (k : Fin 2) : ((X (0,k) : P)).IsWeightedHomogeneous w (w (0,k)) :=
    isWeightedHomogeneous_X ℝ w _
  have ha (k : Fin 2) : ((X (1,k) : P)).IsWeightedHomogeneous w (w (1,k)) :=
    isWeightedHomogeneous_X ℝ w _
  have hc (k : Fin 2) : ((X (2,k) : P)).IsWeightedHomogeneous w (w (2,k)) :=
    isWeightedHomogeneous_X ℝ w _
  have ep : w (0,0) = w (0,1) := rfl
  have ea : w (1,0) = w (1,1) := rfl
  have ec : w (2,0) = w (2,1) := rfl
  have hq := hp 1
  have hb := ha 1
  have hd := hc 1
  rw [← ep] at hq
  rw [← ea] at hb
  rw [← ec] at hd
  have hsub := hq.sub (hp 0)
  have hr := ((hp 0).pow 2).add ((hq.pow 2).add ((hsub.pow 2).C_mul 3))
  have hs := ((((hp 0).pow 2).add (hq.pow 2)).add (hsub.pow 2)).C_mul 2
  have h1 := (((ha 0).mul (hc 0)).pow 2).mul hs
  have h2 := (((ha 0).mul hd).pow 2).mul ((hp 0).pow 2)
  have h3 := ((hb.mul (hc 0)).pow 2).mul (hq.pow 2)
  have h4 := ((hb.mul hd).pow 2).mul (hsub.pow 2)
  have h5 := (((((ha 0).mul (hc 0)).mul hb).mul hd)).mul hr
  have en : 2 • (w (1,0)+w (2,0)) + 2 • w (0,0) = 2 := by
    fin_cases i <;> decide
  rw [en] at h1 h2 h3 h4
  have e5 : w (1,0)+w (2,0)+w (1,0)+w (2,0)+2 • w (0,0) = 2 := by
    fin_cases i <;> decide
  rw [e5] at h5
  have hh : hardGap.IsWeightedHomogeneous w 2 := by
    simpa only [hardGap, gapForm, map_ofNat, mul_assoc, add_assoc] using
      h1.add (h2.add (h3.add (h4.add h5)))
  exact hh he

noncomputable def bf (k : Fin 2 → Fin 2 → Fin 2 → ℝ) (p q a b c d : ℝ) : ℝ :=
  (k 0 0 0*p+k 1 0 0*q)*a*c + (k 0 0 1*p+k 1 0 1*q)*a*d +
    (k 0 1 0*p+k 1 1 0*q)*b*c + (k 0 1 1*p+k 1 1 1*q)*b*d

lemma eval_triPart (f : P) (p q a b c d : ℝ) :
    MvPolynomial.eval (point p q a b c d) (triPart f) =
      bf (fun i j k => f.coeff (triExp i j k)) p q a b c d := by
  have h (i j k : Fin 2) :
      (triExp i j k).prod (fun z n => point p q a b c d z ^ n) =
      point p q a b c d (0,i) * point p q a b c d (1,j) * point p q a b c d (2,k) := by
    unfold triExp
    rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add ..),
      Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add ..)]
    simp
  unfold triPart
  rw [map_sum]
  simp only [MvPolynomial.eval_monomial, Fintype.sum_prod_type, h]
  simp only [Fin.sum_univ_two]
  change _ = bf (fun i j k => f.coeff (triExp i j k)) p q a b c d
  unfold bf
  have h00 : point p q a b c d (0,0) = p := rfl
  have h01 : point p q a b c d (0,1) = q := rfl
  have h10 : point p q a b c d (1,0) = a := rfl
  have h11 : point p q a b c d (1,1) = b := rfl
  have h20 : point p q a b c d (2,0) = c := rfl
  have h21 : point p q a b c d (2,1) = d := rfl
  simp only [h00, h01, h10, h11, h20, h21]
  ring

lemma obstruction {ι : Type*} [Fintype ι]
    (k : ι → Fin 2 → Fin 2 → Fin 2 → ℝ)
    (h : ∀ p q a b c d : ℝ, ∑ i, bf (k i) p q a b c d ^ 2 = gapForm p q a b c d) : False := by
  classical
  let a₀ i := k i 0 0 0
  let a₁ i := k i 1 0 0
  let b₀ i := k i 0 0 1
  let b₁ i := k i 1 0 1
  let c₀ i := k i 0 1 0
  let c₁ i := k i 1 1 0
  let d₀ i := k i 0 1 1
  let d₁ i := k i 1 1 1
  have ha₀ : ∑ i, a₀ i ^ 2 = 4 := by
    have hh := h 1 0 1 0 1 0
    norm_num [bf,gapForm,a₀] at hh ⊢
    exact hh
  have ha₁ : ∑ i, a₁ i ^ 2 = 4 := by
    have hh := h 0 1 1 0 1 0
    norm_num [bf,gapForm,a₁] at hh ⊢
    exact hh
  have hb₀ : ∑ i, b₀ i ^ 2 = 1 := by simpa [bf,gapForm,b₀] using h 1 0 1 0 0 1
  have hc₁ : ∑ i, c₁ i ^ 2 = 1 := by simpa [bf,gapForm,c₁] using h 0 1 0 1 1 0
  have hd₀ : ∑ i, d₀ i ^ 2 = 1 := by simpa [bf,gapForm,d₀] using h 1 0 0 1 0 1
  have hd₁ : ∑ i, d₁ i ^ 2 = 1 := by simpa [bf,gapForm,d₁] using h 0 1 0 1 0 1
  have hc₀ : ∀ i, c₀ i = 0 := by
    have h₀ : ∑ i, c₀ i ^ 2 = 0 := by simpa [bf,gapForm,c₀] using h 1 0 0 1 1 0
    exact fun i => ((Finset.sum_sq_eq_zero_iff _ _).mp h₀) i (Finset.mem_univ _)
  have hb₁ : ∀ i, b₁ i = 0 := by
    have h₀ : ∑ i, b₁ i ^ 2 = 0 := by simpa [bf,gapForm,b₁] using h 0 1 1 0 0 1
    exact fun i => ((Finset.sum_sq_eq_zero_iff _ _).mp h₀) i (Finset.mem_univ _)
  have he₀ : ∑ i, (a₀ i+b₀ i+d₀ i)^2 = 10 := by
    have hh := h 1 0 1 1 1 1
    norm_num [bf,gapForm,show ∀ i, k i 0 1 0 = 0 from hc₀] at hh
    exact hh
  have he₀' : ∑ i, (a₀ i-b₀ i+d₀ i)^2 = 10 := by
    have hh := h 1 0 1 (-1) 1 (-1)
    norm_num [bf,gapForm,show ∀ i, k i 0 1 0 = 0 from hc₀] at hh
    simpa only [sub_eq_add_neg, a₀,b₀,d₀] using hh
  have he₁ : ∑ i, (a₁ i+c₁ i+d₁ i)^2 = 10 := by
    have hh := h 0 1 1 1 1 1
    norm_num [bf,gapForm,show ∀ i, k i 1 0 1 = 0 from hb₁] at hh
    exact hh
  have he₁' : ∑ i, (a₁ i-c₁ i+d₁ i)^2 = 10 := by
    have hh := h 0 1 1 (-1) 1 (-1)
    norm_num [bf,gapForm,show ∀ i, k i 1 0 1 = 0 from hb₁] at hh
    simpa only [sub_eq_add_neg,a₁,c₁,d₁] using hh
  have key (A B D : ι → ℝ)
      (hA : ∑ i, A i^2 = 4) (hB : ∑ i, B i^2 = 1) (hD : ∑ i, D i^2 = 1)
      (hp : ∑ i, (A i+B i+D i)^2 = 10) (hm : ∑ i, (A i-B i+D i)^2 = 10) :
      ∀ i, A i = 2*D i := by
    have he (i) : (A i-2*D i)^2 =
        3*A i^2+2*B i^2+6*D i^2-(A i+B i+D i)^2-(A i-B i+D i)^2 := by ring
    have hz : ∑ i, (A i-2*D i)^2 = 0 := by
      simp_rw [he]
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hA,hB,hD,hp,hm]
      norm_num
    exact fun i => sub_eq_zero.mp (((Finset.sum_sq_eq_zero_iff _ _).mp hz) i (Finset.mem_univ _))
  have h₀ := key a₀ b₀ d₀ ha₀ hb₀ hd₀ he₀ he₀'
  have h₁ := key a₁ c₁ d₁ ha₁ hc₁ hd₁ he₁ he₁'
  have hd : ∑ i, (d₀ i+d₁ i)^2 = 0 := by simpa [bf,gapForm,d₀,d₁] using h 1 1 0 1 0 1
  have hf : ∑ i, (a₀ i+a₁ i)^2 = 4 := by
    have hh := h 1 1 1 0 1 0
    norm_num [bf,gapForm] at hh
    exact hh
  have hzero (i) : a₀ i+a₁ i = 0 := by
    have := ((Finset.sum_sq_eq_zero_iff _ _).mp hd) i (Finset.mem_univ _)
    linarith [h₀ i, h₁ i]
  simp [hzero] at hf

theorem hardGap_not_sos : ¬ IsSumSq hardGap := by
  intro h
  obtain ⟨l,hl⟩ := trilinear_squares h hardGap_degrees hardGap_erase
  apply obstruction (fun (i : Fin l.length) j k m => (l.get i).coeff (triExp j k m))
  intro p q a b c d
  have hh := congrArg (MvPolynomial.eval (point p q a b c d)) hl
  rw [hardGap_eval] at hh
  rw [← List.ofFn_get (l := l), List.map_ofFn, map_list_sum, List.map_ofFn, List.sum_ofFn] at hh
  simpa only [Function.comp_apply, map_mul, eval_triPart, pow_two] using hh.symm

end Lavi

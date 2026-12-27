import Scaling

open Matrix MvPolynomial
open scoped BigOperators

namespace Lavi

private noncomputable def permWeight {ι R : Type*} [Fintype ι] [CommMonoid R]
    (A : Matrix ι ι R) (g h : Equiv.Perm ι) : R :=
  ∏ i, A (g i) (h i)

private noncomputable def permGap {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (A : Matrix ι ι R) (v : Equiv.Perm ι → R) : R :=
  A.permanent * (∑ g, v g ^ 2) -
    ∑ g, ∑ h, permWeight A g h * v g * v h

private theorem scaled_map_gap {ι R S : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [CommRing S]
    (f f₀ : R →+* S) (A : Matrix ι ι R) (v : Equiv.Perm ι → R)
    (E : Equiv.Perm (Equiv.Perm ι)) (k : S)
    (hp : f A.permanent = k * f₀ A.permanent)
    (hv : ∀ g, f (v g) = f₀ (v (E g)))
    (hw : ∀ g h, f (permWeight A g h) = k * f₀ (permWeight A (E g) (E h))) :
    f (permGap A v) = k * f₀ (permGap A v) := by
  let w g h := f₀ (permWeight A g h) * (f₀ (v g) * f₀ (v h))
  have hsum : (∑ g, ∑ h, w (E g) (E h)) = ∑ g, ∑ h, w g h := by
    simp_rw [Equiv.sum_comp E (w _)]
    exact Equiv.sum_comp E (fun g => ∑ h, w g h)
  have hn : (∑ g, f₀ (v (E g)) ^ 2) = ∑ g, f₀ (v g) ^ 2 :=
    Equiv.sum_comp E (fun g => f₀ (v g) ^ 2)
  simp only [permGap, map_sub, map_mul, map_sum, map_pow, hp, hv, hw, mul_assoc, ← Finset.mul_sum]
  rw [← hsum, ← hn, mul_sub]

private lemma reindex_weight {ι R : Type*} [Fintype ι] [CommMonoid R]
    (A : Matrix ι ι R) (e g h : Equiv.Perm ι) :
    (∏ i, A (e.symm (g i)) (e.symm (h i))) =
      permWeight A (e.symm.permCongr g) (e.symm.permCongr h) := by
  let f i := A ((e.symm.permCongr g) i) ((e.symm.permCongr h) i)
  calc
    _ = ∏ i, f (e.symm i) := by
      apply Finset.prod_congr rfl
      intro i _
      simp [f]
    _ = _ := e.symm.prod_comp f

private lemma weight_scale (e : LaviPerm) (s : LaviIndex → ℝ) (g h : LaviPerm) :
    (scaleSubst e s).toRingHom (permWeight laviGram g h) =
      mon (MvPolynomial.C (scaleFactor s)) * subst.toRingHom
        (permWeight laviGram (e.symm.permCongr g) (e.symm.permCongr h)) := by
  simp only [permWeight, map_prod, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, eval_gram]
  exact (scale_prod e s g h).trans
    (congrArg (mon (MvPolynomial.C (scaleFactor s)) * ·) (reindex_weight gram e g h))

private lemma permWeight_one {ι R : Type*} [Fintype ι] [CommMonoid R]
    (A : Matrix ι ι R) (g : Equiv.Perm ι) :
    permWeight A g 1 = ∏ i, A (g i) i := rfl

private lemma scale_permanent (e : LaviPerm) (s : LaviIndex → ℝ) :
    (scaleSubst e s).toRingHom laviGram.permanent =
      mon (MvPolynomial.C (scaleFactor s)) * subst.toRingHom laviGram.permanent := by
  have hw (g : LaviPerm) :
      (scaleSubst e s).toRingHom (permWeight laviGram g 1) =
        mon (MvPolynomial.C (scaleFactor s)) * subst.toRingHom
          (permWeight laviGram (e.symm.permCongr g) 1) := by
    simpa only [show e.symm.permCongr (1 : LaviPerm) = 1 from Equiv.permCongr_refl e.symm]
      using weight_scale e s g 1
  simp only [Matrix.permanent, ← permWeight_one, map_sum, hw, ← Finset.mul_sum]
  exact congrArg (mon (MvPolynomial.C (scaleFactor s)) * ·)
    (e.symm.permCongr.sum_comp (fun g => subst.toRingHom (permWeight laviGram g 1)))

private lemma frozen_gap_eq : laviGap = permGap laviGram laviZ := by
  unfold laviGap permGap permWeight
  rfl

lemma scale_gap (e : LaviPerm) (s : LaviIndex → ℝ) :
    scaleSubst e s laviGap = mon (MvPolynomial.C (scaleFactor s)) * subst laviGap := by
  have hz (g : LaviPerm) :
      (scaleSubst e s).toRingHom (laviZ g) = subst.toRingHom (laviZ (e.symm.permCongr g)) :=
    (scale_Z e s g).trans (eval_Z (e.symm.permCongr g)).symm
  rw [frozen_gap_eq]
  exact scaled_map_gap (scaleSubst e s).toRingHom subst.toRingHom laviGram laviZ
    e.symm.permCongr _ (scale_permanent e s) hz (weight_scale e s)

end Lavi

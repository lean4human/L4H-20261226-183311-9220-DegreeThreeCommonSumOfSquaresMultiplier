import Target
import Transport
import Leading

open MvPolynomial
open scoped BigOperators

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  rintro ⟨p,hd,hp,hsos⟩
  obtain ⟨S,hS,u,hu,hp₀⟩ := Lavi.exists_positive_triple p hd hp
  obtain ⟨e,he⟩ := Lavi.perm_anchors S hS
  let s := Lavi.anchorScale S u
  let c := MvPolynomial.eval (fun j : LaviEntry => Lavi.diagonalOn S u j.1 j.2) p
  let f := Lavi.scaleSubst e s (MvPolynomial.aeval (fun j : LaviEntry => laviGram j.1 j.2) p)
  have hc : 0 < c := hp₀
  have hf : f.coeff 0 = MvPolynomial.C c := Lavi.constant_multiplier S u hu e he p
  have hscale : 0 < Lavi.scaleFactor s :=
    pow_pos (Finset.prod_pos fun i _ => Lavi.anchorScale_pos S u hu i) _
  have h := Lavi.sos_map (Lavi.scaleSubst e s).toRingHom hsos
  change IsSumSq (Lavi.scaleSubst e s
    (MvPolynomial.aeval (fun j : LaviEntry => laviGram j.1 j.2) p * laviGap)) at h
  rw [map_mul, Lavi.scale_gap, Lavi.specialize_gap] at h
  change IsSumSq (f * (Polynomial.C (MvPolynomial.C (Lavi.scaleFactor s)) *
    (Polynomial.X^4 * Polynomial.C (MvPolynomial.C 2 * Lavi.hardGap)))) at h
  exact Lavi.leading_obstruction f c (Lavi.scaleFactor s) hc hscale hf h

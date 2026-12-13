module
public import FueterPolyaKO.Reductions
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Tactic.FinCases

/-! Polynomial sections and the obstruction to injectivity on the integer plane. -/

namespace FueterPolyaKO
open Polynomial

private lemma clear_line (f : BinaryPolynomial) (P Q : ℤ[X]) :
    ∃ d : ℤ, d ≠ 0 ∧ ∃ W : ℤ[X], ∀ t : ℤ,
      (d:ℚ)*integerEvaluation f (P.eval t,Q.eval t) = ((W.eval t : ℤ) : ℚ) := by
  unfold integerEvaluation evaluation
  induction f using MvPolynomial.induction_on with
  | C r =>
    refine ⟨r.den,by exact_mod_cast r.den_ne_zero,C r.num,fun t => ?_⟩
    rw [MvPolynomial.eval_C,eval_C,mul_comm,Int.cast_natCast]
    exact ((div_eq_iff (by exact_mod_cast r.den_ne_zero : (r.den:ℚ) ≠ 0)).mp
      (Rat.num_div_den r)).symm
  | add f g hf hg =>
    obtain ⟨d,hd,W,hW⟩ := hf
    obtain ⟨e,he,V,hV⟩ := hg
    refine ⟨d*e,mul_ne_zero hd he,C e*W + C d*V,fun t => ?_⟩
    rw [map_add,eval_add,eval_mul,eval_mul,eval_C,eval_C]
    push_cast
    rw [← hW,← hV]; ring
  | mul_X f i hf =>
    obtain ⟨d,hd,W,hW⟩ := hf
    fin_cases i
    · refine ⟨d,hd,W*P,fun t => ?_⟩
      rw [map_mul,MvPolynomial.eval_X,← mul_assoc,hW,eval_mul,Int.cast_mul]; rfl
    · refine ⟨d,hd,W*Q,fun t => ?_⟩
      rw [map_mul,MvPolynomial.eval_X,← mul_assoc,hW,eval_mul,Int.cast_mul]; rfl

private lemma even_poly (P : ℤ[X]) (h : ∀ t : ℤ, P.eval (-t) = P.eval t) :
    ∃ Q : ℤ[X], ∀ t : ℤ, P.eval t = Q.eval (t^2) := by
  have id : P.comp (C (-1)*X) = P := by
    apply eq_of_infinite_eval_eq
    simpa [eval_comp,h] using (Set.infinite_univ : Set.Infinite (Set.univ : Set ℤ))
  have ex : expand ℤ 2 (P.contract 2) = P := by
    ext n
    rw [coeff_expand (by decide : 0 < 2), coeff_contract (by decide : (2:ℕ) ≠ 0)]
    split
    · next hd => rw [Nat.div_mul_cancel hd]
    · next hd =>
        have odd : Odd n := Nat.not_even_iff_odd.mp (by rwa [even_iff_two_dvd])
        have e := congrArg (fun p : ℤ[X] => p.coeff n) id
        rw [comp_C_mul_X_coeff,odd.neg_one_pow] at e
        omega
  refine ⟨P.contract 2,fun t => ?_⟩
  rw [expand_eq_comp_X_pow] at ex
  exact (congrArg (eval t) ex.symm).trans (by simp [eval_comp])

/-- A polynomial parametrization after a dyadic base change.
The identity is required for all integral parameters, with a free scale b. -/
@[expose] public def DyadicSection (f : BinaryPolynomial) : Prop :=
  ∃ (a b : ℤ) (_ : b ≠ 0) (k : ℕ) (P Q : ℤ[X]), ∀ t : ℤ,
    integerEvaluation f (P.eval t,Q.eval t) = ((a + b*t^(2^k) : ℤ) : ℚ)

private lemma descend {f : BinaryPolynomial} (inj : Function.Injective (integerEvaluation f))
    {a b : ℤ} {k : ℕ} (P Q : ℤ[X])
    (h : ∀ t : ℤ, integerEvaluation f (P.eval t,Q.eval t) = ((a+b*t^(2^k) : ℤ) : ℚ)) :
    ∃ R S : ℤ[X], ∀ t : ℤ, integerEvaluation f (R.eval t,S.eval t) = ((a+b*t : ℤ) : ℚ) := by
  induction k generalizing P Q with
  | zero => exact ⟨P,Q,by simpa using h⟩
  | succ k ih =>
    have e (t : ℤ) : (P.eval (-t),Q.eval (-t)) = (P.eval t,Q.eval t) := by
      apply inj
      rw [h,h,pow_succ',pow_mul,pow_mul,neg_sq]
    obtain ⟨R,hR⟩ := even_poly P (fun t => (Prod.mk.inj (e t)).1)
    obtain ⟨S,hS⟩ := even_poly Q (fun t => (Prod.mk.inj (e t)).2)
    apply ih R S
    obtain ⟨d,hd,W,hW⟩ := clear_line f R S
    have eq : W = C d * (C a + C b * X^(2^k)) := by
      apply eq_of_infinite_eval_eq
      have ii : Function.Injective (fun n : ℕ => (n:ℤ)^2) := by
        intro i j he; dsimp at he
        exact_mod_cast (show (i:ℤ) = j by nlinarith)
      apply (Set.infinite_range_of_injective ii).mono
      rintro _ ⟨n,rfl⟩
      change W.eval ((n:ℤ)^2) = _
      apply Int.cast_injective (α := ℚ)
      rw [← hW,← hR,← hS,h,pow_succ',pow_mul]
      simp
    intro t
    apply mul_left_cancel₀ (show (d:ℚ) ≠ 0 by exact_mod_cast hd)
    rw [hW,eq]
    simp

private lemma parallel {f : BinaryPolynomial} (a b x y : ℤ) (hb : b ≠ 0)
    (base : integerEvaluation f (x,y) = a) :
    ∃ m : ℤ, m ≠ 0 ∧ ∀ t : ℤ, ∃ k : ℤ, integerEvaluation f (x,y+m*t) = ((a+b*k : ℤ) : ℚ) := by
  obtain ⟨d,hd,W,hW⟩ := clear_line f (C x) (C y + X)
  simp only [eval_add,eval_C,eval_X] at hW
  refine ⟨d*b,mul_ne_zero hd hb,fun t => ?_⟩
  have div : d*b ∣ W.eval (d*b*t) - W.eval 0 :=
    (show d*b ∣ d*b*t - 0 by simp).trans (sub_dvd_eval_sub _ _ W)
  obtain ⟨k,hk⟩ := div
  refine ⟨k,?_⟩
  have hz := hW 0
  rw [add_zero,base] at hz
  apply mul_left_cancel₀ (show (d:ℚ) ≠ 0 by exact_mod_cast hd)
  rw [hW,show W.eval (d*b*t) = d*b*k + W.eval 0 by omega]
  push_cast
  rw [← hz]
  ring

public theorem no_section_of_injective {f : BinaryPolynomial}
    (inj : Function.Injective (integerEvaluation f)) (sec : DyadicSection f) : False := by
  obtain ⟨a,b,hb,k,P,Q,h⟩ := sec
  obtain ⟨R,S,hR⟩ := descend inj P Q h
  let x := R.eval 0
  let y := S.eval 0
  have base : integerEvaluation f (x,y) = a := by simpa [x,y] using hR 0
  obtain ⟨m,hm,g⟩ := parallel a b x y hb base
  choose u hu using g
  have id (t) : (R.eval (u t),S.eval (u t)) = (x,y+m*t) := inj ((hR _).trans (hu t).symm)
  have iu : Function.Injective u := by
    intro i j he
    have eq := congrArg Prod.snd ((id i).symm.trans (by rw [he,id]))
    exact mul_left_cancel₀ hm (add_left_cancel eq)
  have const : R = C x := by
    apply eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective iu).mono
    rintro _ ⟨t,rfl⟩
    exact (Prod.mk.inj (id t)).1.trans eval_C.symm
  obtain ⟨d,hd,W,hW⟩ := clear_line f (C x + X) (C y)
  simp only [eval_add,eval_C,eval_X] at hW
  have div : d*b ∣ W.eval (d*b) - W.eval 0 := by simpa using sub_dvd_eval_sub (d*b) 0 W
  obtain ⟨i,hi⟩ := div
  have hz := hW 0
  rw [add_zero,base] at hz
  have bad : (x+d*b,y) = (R.eval i,S.eval i) := by
    apply inj
    apply mul_left_cancel₀ (show (d:ℚ) ≠ 0 by exact_mod_cast hd)
    rw [hW,hR,show W.eval (d*b) = d*b*i + W.eval 0 by omega]
    push_cast
    rw [← hz]
    ring
  rw [const,eval_C] at bad
  exact mul_ne_zero hd hb (by have := (Prod.mk.inj bad).1; omega)

/-- The geometric input only concerns covering all integers. -/
@[expose] public def SectionsForSurjections : Prop :=
  ∀ f : BinaryPolynomial, Set.SurjOn (integerEvaluation f) Set.univ
    (Set.range (Int.cast : ℤ → ℚ)) → DyadicSection f

public theorem no_int_pairing_of_sections (sections : SectionsForSurjections) : NoIntPairing :=
  fun f hf => no_section_of_injective (Set.injOn_univ.mp hf.2.1) (sections f hf.2.2)

public theorem exclusions_of_few_and_sections (few : FewIfBelow)
    (sections : SectionsForSurjections) : NotOntoNat ∧ NoIntPairing :=
  ⟨not_onto_nat_of_few_if_below few, no_int_pairing_of_sections sections⟩

end FueterPolyaKO

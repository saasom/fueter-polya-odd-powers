module
import Mathlib.Tactic.Tauto
public import FueterPolyaKO.Bounds

/-! Nondegenerate four-term relations eventually have equal absolute powers. -/

namespace FueterPolyaKO
open Finset Filter BrowkinBrzezinskiN4

private lemma proper (a : Fin 4 → ℤ) (ha : ∀ i, a i ≠ 0) (hz : ∑ i, a i = 0)
    (h₁ : a 0 + a 1 ≠ 0) (h₂ : a 0 + a 2 ≠ 0) (h₃ : a 0 + a 3 ≠ 0)
    (s : Finset (Fin 4)) (hs : s.Nonempty) (ht : s ⊂ univ) : ∑ i ∈ s, a i ≠ 0 := by
  have someIn : 0 ∈ s ∨ 1 ∈ s ∨ 2 ∈ s ∨ 3 ∈ s := by
    obtain ⟨i,hi⟩ := hs
    fin_cases i <;> simp_all
  have someOut : ¬ (0 ∈ s ∧ 1 ∈ s ∧ 2 ∈ s ∧ 3 ∈ s) := by
    rintro ⟨h0,h1,h2,h3⟩
    exact ht.2 (by intro i _; fin_cases i <;> assumption)
  have a0 := ha 0
  have a1 := ha 1
  have a2 := ha 2
  have a3 := ha 3
  rw [← univ_inter s, ← sum_ite_mem]
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero] at hz ⊢
  change a 0 + (a 1 + (a 2 + a 3)) = 0 at hz
  change (if 0 ∈ s then a 0 else 0) + ((if 1 ∈ s then a 1 else 0) +
    ((if 2 ∈ s then a 2 else 0) + (if 3 ∈ s then a 3 else 0))) ≠ 0
  split_ifs <;> first | omega | tauto

@[expose] public def Upper (C : ℝ) : Prop :=
  ∀ a, AdmissibleFourTuple a → tupleH a ≤ (3 + 1/4) * tupleP a + C

private lemma rigidAux {C : ℝ} (upper : Upper C) (c : Fin 4 → ℤ) (hc : ∀ i, c i ≠ 0) :
    ∀ᶠ n : ℕ in atTop, ∀ x : Fin 4 → ℤ, (∀ i, x i ≠ 0) →
      (∑ i, c i * x i ^ n) = 0 →
      (∀ s : Finset (Fin 4), s.Nonempty → s ⊂ univ → ∑ i ∈ s, c i * x i ^ n ≠ 0) →
      ∀ i j, |x i ^ n| = |x j ^ n| := by
  filter_upwards [threshold C c hc] with n small
  intro x hx hz hp
  obtain ⟨y,hy,prim⟩ := extract_gcd x univ_nonempty
  let g := univ.gcd x
  have eq (i) : x i = g * y i := hy i (mem_univ i)
  have ny (i) : y i ≠ 0 := right_ne_zero_of_mul ((eq i).symm ▸ hx i : g * y i ≠ 0)
  let t := fun i => c i * y i ^ n
  let d := univ.gcd t
  obtain ⟨w,h,hw⟩ := extract_gcd t univ_nonempty
  have he (i) : c i * y i ^ n = d * w i := h i (mem_univ i)
  have scale (i) : c i * x i ^ n = (g ^ n * d) * w i := by
    rw [eq,mul_pow, mul_left_comm,he,mul_assoc]
  have nz (i) : (g ^ n * d) * w i ≠ 0 := by
    rw [← scale]
    exact mul_ne_zero (hc i) (pow_ne_zero _ (hx i))
  have nw (i) := right_ne_zero_of_mul (nz i)
  have good : AdmissibleFourTuple w := by
    refine ⟨nw,hw,?_,?_⟩
    · apply (mul_eq_zero.mp (show g ^ n * d * ∑ i, w i = 0 by
        rw [mul_sum]; simp_rw [← scale]; exact hz)).resolve_left (left_ne_zero_of_mul (nz 0))
    · intro s hs ht h0
      apply hp s hs ht
      simp_rw [scale,← mul_sum,h0,mul_zero]
  have ones := small y w d ny prim he (content prim c n) nw (upper w good)
  have one (i) : |y i| = 1 := by simpa using congrArg Nat.cast (α := ℕ) (β := ℤ) (ones i)
  intro i j
  rw [abs_pow,abs_pow,eq,eq j,abs_mul,abs_mul,one,one]

public theorem rigid {C : ℝ} (upper : Upper C) {a b c d : ℤ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    ∀ᶠ n : ℕ in atTop, ∀ x y z t : ℤ, x ≠ 0 → y ≠ 0 → z ≠ 0 → t ≠ 0 →
      a*x^n + b*y^n + c*z^n + d*t^n = 0 →
      a*x^n + b*y^n ≠ 0 → a*x^n + c*z^n ≠ 0 → a*x^n + d*t^n ≠ 0 →
      |x^n| = |y^n| ∧ |x^n| = |z^n| ∧ |x^n| = |t^n| := by
  filter_upwards [rigidAux upper ![a,b,c,d] (by intro i; fin_cases i <;> assumption)] with n h
  intro x y z t hx hy hz ht sum e1 e2 e3
  let u := ![x,y,z,t]
  let k := ![a,b,c,d]
  have nu (i) : u i ≠ 0 := by fin_cases i <;> assumption
  have nk (i) : k i ≠ 0 := by fin_cases i <;> assumption
  have s : ∑ i, k i * u i ^ n = 0 := by simpa [k,u,Fin.sum_univ_succ,add_assoc] using sum
  have eq := h u nu s (proper _ (fun i => mul_ne_zero (nk i) (pow_ne_zero _ (nu i))) s e1 e2 e3)
  exact ⟨eq 0 1,eq 0 2,eq 0 3⟩

end FueterPolyaKO

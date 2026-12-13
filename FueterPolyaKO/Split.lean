module
public import FueterPolyaKO.Bounds
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.Tauto

/-! The alternative 3 = 2 + 1 split works at every exponent above one,
independently of the asymptotic equal-split argument in Collision. -/
namespace FueterPolyaKO
open Finset BrowkinBrzezinskiN4

private theorem no_double {n : ℕ} (hn : 2 ≤ n) {v : ℤ} (hv : v ≠ 0) (u : ℤ) :
    (u ^ n).natAbs ≠ (2*v^n).natAbs := by
  intro eq
  rw [Int.natAbs_pow,Int.natAbs_mul,Int.natAbs_pow] at eq
  change u.natAbs ^ n = 2 * v.natAbs ^ n at eq
  have e := congrArg (padicValNat 2) eq
  rw [padicValNat.pow,padicValNat.mul (by decide) (pow_ne_zero _ (Int.natAbs_ne_zero.mpr hv)),
    padicValNat.self (by decide),padicValNat.pow] at e
  have h : n ∣ 1 := by
    rw [show 1 = n * padicValNat 2 u.natAbs - n * padicValNat 2 v.natAbs by omega]
    exact Nat.dvd_sub (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _)
  exact (by omega : n ≠ 1) (Nat.eq_one_of_dvd_one h)

public theorem split_three_admissible (x u v : ℤ) (n : ℕ) (hn : 2 ≤ n)
    (hx : x ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) (prim : univ.gcd ![x,u,v] = 1)
    (eq : x^n = u^n + 3*v^n) :
    AdmissibleFourTuple ![x^n,-(u^n),-(2*v^n),-(v^n)] := by
  let a := ![x^n,-(u^n),-(2*v^n),-(v^n)]
  have vv := pow_ne_zero n hv
  have nz (i) : a i ≠ 0 := by
    fin_cases i <;> simp [a,hx,hu,hv]
  have g : univ.gcd ![x,u,v,v] = 1 := by
    rw [← Finset.normalize_gcd, normalize_eq_one, isUnit_iff_dvd_one, ← prim]
    apply Finset.dvd_gcd
    intro j _
    fin_cases j
    · exact Finset.gcd_dvd (mem_univ 0)
    · exact Finset.gcd_dvd (mem_univ 1)
    · exact Finset.gcd_dvd (mem_univ 2)
  have gp := content g (fun _ => 1) n
  simp only [one_mul,prod_const_one] at gp
  have ga : univ.gcd a = 1 := by
    rw [← Finset.normalize_gcd,normalize_eq_one,isUnit_iff_dvd_one]
    apply Dvd.dvd.trans _ gp
    apply Finset.dvd_gcd
    intro i _
    have h1 : univ.gcd a ∣ -(u^n) := Finset.gcd_dvd (mem_univ 1)
    have h3 : univ.gcd a ∣ -(v^n) := Finset.gcd_dvd (mem_univ 3)
    fin_cases i
    · exact Finset.gcd_dvd (mem_univ 0)
    · exact dvd_neg.mp h1
    · exact dvd_neg.mp h3
    · exact dvd_neg.mp h3
  have sum : ∑ i, a i = 0 := by simp [Fin.sum_univ_succ,a]; omega
  have d1 : x^n ≠ 2*v^n := fun h => no_double hn hv x (congrArg Int.natAbs h)
  have d2 : u^n ≠ -(2*v^n) := fun h => no_double hn hv u (by rw [h,Int.natAbs_neg])
  refine ⟨nz,ga,sum,?_⟩
  intro s hs ht
  have someIn : 0 ∈ s ∨ 1 ∈ s ∨ 2 ∈ s ∨ 3 ∈ s := by
    obtain ⟨i,hi⟩ := hs
    fin_cases i <;> first | exact .inl hi | exact .inr (.inl hi) |
      exact .inr (.inr (.inl hi)) | exact .inr (.inr (.inr hi))
  have someOut : ¬ (0 ∈ s ∧ 1 ∈ s ∧ 2 ∈ s ∧ 3 ∈ s) := by
    rintro ⟨h0,h1,h2,h3⟩
    exact ht.2 (by intro i _; fin_cases i <;> assumption)
  have xx := pow_ne_zero n hx
  have uu := pow_ne_zero n hu
  rw [← univ_inter s, ← sum_ite_mem]
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  change (if 0 ∈ s then x^n else 0) + ((if 1 ∈ s then -(u^n) else 0) +
    ((if 2 ∈ s then -(2*v^n) else 0) + (if 3 ∈ s then -(v^n) else 0))) ≠ 0
  split_ifs <;> first | omega | tauto

end FueterPolyaKO

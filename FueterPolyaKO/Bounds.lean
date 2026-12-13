module
public import BrowkinN4.Statement
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FinCases
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Order.Filter.AtTopBot.Archimedean

/-! Content, prime support and a uniform height bound for weighted powers. -/

namespace FueterPolyaKO
open Finset Real Filter BrowkinBrzezinskiN4

private lemma primitive_pow {x : Fin 4 → ℤ} (hx : univ.gcd x = 1) (n : ℕ) :
    univ.gcd (fun i => x i ^ n) = 1 := by
  let d := univ.gcd (fun i => x i ^ n)
  have h : d.natAbs = 1 := by
    by_contra h
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd h
    have div : (p : ℤ) ∣ univ.gcd x := by
      apply Finset.dvd_gcd
      intro i hi
      rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
      apply hp.dvd_of_dvd_pow (n := n)
      rw [← Int.natAbs_pow]
      exact hd.trans (Int.natAbs_dvd_natAbs.mpr (Finset.gcd_dvd hi))
    rw [hx, ← Int.natAbs_dvd_natAbs, Int.natAbs_natCast, Int.natAbs_one] at div
    exact hp.ne_one (Nat.eq_one_of_dvd_one div)
  have : 0 ≤ d := Int.finsetGcd_nonneg
  change d = 1
  omega

public lemma content {x : Fin 4 → ℤ} (hx : univ.gcd x = 1) (c : Fin 4 → ℤ) (n : ℕ) :
    univ.gcd (fun i => c i * x i ^ n) ∣ ∏ i, c i := by
  let K := ∏ i, c i
  have d : univ.gcd (fun i => c i * x i ^ n) ∣ univ.gcd (fun i => K * x i ^ n) := by
    apply gcd_mono_fun
    intro i hi
    exact mul_dvd_mul_right (dvd_prod_of_mem c hi) _
  rw [Finset.gcd_mul_left, primitive_pow hx, mul_one] at d
  exact d.trans (normalize_associated K).dvd

private lemma support {c x w : Fin 4 → ℤ} {n : ℕ} (hc : ∀ i, c i ≠ 0)
    (hx : ∀ i, x i ≠ 0) (hw : ∀ i, w i ∣ c i * x i ^ n) :
    rad (∏ i, (w i).natAbs) ∣ (∏ i, (c i).natAbs) * ∏ i, (x i).natAbs := by
  have ne : (∏ i, (c i).natAbs) * ∏ i, (x i).natAbs ≠ 0 :=
    mul_ne_zero (prod_ne_zero_iff.mpr fun i _ => Int.natAbs_ne_zero.mpr (hc i))
      (prod_ne_zero_iff.mpr fun i _ => Int.natAbs_ne_zero.mpr (hx i))
  rw [rad, Nat.prod_primeFactors_dvd_iff ne]
  intro p hp
  obtain ⟨pr,hp,-⟩ := Nat.mem_primeFactors.mp hp
  obtain ⟨i,hi,h⟩ := (pr.prime.dvd_finsetProd_iff _).mp hp
  have d := h.trans (Int.natAbs_dvd_natAbs.mpr (hw i))
  rw [Int.natAbs_mul,Int.natAbs_pow] at d
  refine Nat.mem_primeFactors.mpr ⟨pr,?_,ne⟩
  exact (pr.dvd_mul.mp d).elim
    (fun e => dvd_mul_of_dvd_left (e.trans (dvd_prod_of_mem (fun j => (c j).natAbs) hi)) _)
    (fun e => dvd_mul_of_dvd_right ((pr.dvd_of_dvd_pow e).trans (dvd_prod_of_mem (fun j => (x j).natAbs) hi)) _)

private lemma max_bound {x c w : Fin 4 → ℤ} {d : ℤ} {n : ℕ} (hc : ∀ i, c i ≠ 0)
    (hd : d ∣ ∏ i, c i)
    (hw : ∀ i, c i * x i ^ n = d * w i) (i : Fin 4) :
    ((x i).natAbs : ℝ) ^ n ≤ ((∏ j, (c j).natAbs : ℕ) : ℝ) * ((⨆ j, |w j| : ℤ) : ℝ) := by
  have dk : d.natAbs ≤ ∏ j, (c j).natAbs := by
    have e := Nat.le_of_dvd (Int.natAbs_pos.mpr (prod_ne_zero_iff.mpr (fun j _ => hc j)))
      (Int.natAbs_dvd_natAbs.mpr hd)
    simpa [Fin.prod_univ_succ,Int.natAbs_mul] using e
  have h : (x i).natAbs ^ n ≤ (∏ j, (c j).natAbs) * (w i).natAbs := by
    calc
      _ ≤ (c i * x i ^ n).natAbs := by
        rw [Int.natAbs_mul,Int.natAbs_pow]
        exact Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr (hc i))
      _ ≤ _ := by rw [hw,Int.natAbs_mul]; exact Nat.mul_le_mul_right _ dk
  have le : |w i| ≤ ⨆ j, |w j| := le_ciSup (Set.finite_range (fun j => |w j|)).bddAbove i
  have aux : ((w i).natAbs : ℝ) ≤ ((⨆ j, |w j| : ℤ) : ℝ) := by
    rw [← Int.cast_natCast, Int.natCast_natAbs]
    exact_mod_cast le
  exact le_trans (by exact_mod_cast h) (mul_le_mul_of_nonneg_left aux (by positivity))

public theorem threshold (C : ℝ) (c : Fin 4 → ℤ) (hc : ∀ i, c i ≠ 0) :
    ∀ᶠ n : ℕ in atTop, ∀ x w : Fin 4 → ℤ, ∀ d : ℤ,
      (∀ i, x i ≠ 0) → univ.gcd x = 1 → (∀ i, c i * x i ^ n = d * w i) →
      d ∣ ∏ i, c i → (∀ i, w i ≠ 0) → tupleH w ≤ (3 + 1/4) * tupleP w + C →
      ∀ i, (x i).natAbs = 1 := by
  let K : ℕ := ∏ j, (c j).natAbs
  have k : 0 < K := prod_pos fun i _ => Int.natAbs_pos.mpr (hc i)
  have l : 0 < log 2 := log_pos (by norm_num)
  obtain ⟨N,hN⟩ := exists_nat_gt (13 + (17/4 * log K + C) / log 2)
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 13] with n hn hn'
  intro x w d hx _ he hd hw bound i
  obtain ⟨m,_,hm⟩ := exists_max_image univ (fun j => (x j).natAbs) univ_nonempty
  let M := (x m).natAbs
  by_contra hi
  have hM : 2 ≤ M := by
    have := hm i (mem_univ i)
    have := Int.natAbs_pos.mpr (hx i)
    unfold M
    omega
  have ml : log 2 ≤ log M := log_le_log (by norm_num) (by exact_mod_cast hM)
  have upper : tupleP w ≤ log K + 4 * log M := by
    have div := support hc hx (n := n) (w := w) (fun j => ⟨d, by rw [he,mul_comm]⟩)
    have le : ∏ j, (x j).natAbs ≤ M ^ 4 := by
      simpa using (prod_le_prod hm : ∏ j, (x j).natAbs ≤ ∏ _j : Fin 4, M)
    have rd : rad (∏ j, (w j).natAbs) ≤ K * M ^ 4 :=
      (Nat.le_of_dvd (Nat.mul_pos k (prod_pos fun j _ => Int.natAbs_pos.mpr (hx j))) div).trans (Nat.mul_le_mul_left K le)
    have rp : 0 < rad (∏ j, (w j).natAbs) := prod_pos fun _ h => (Nat.mem_primeFactors.mp h).1.pos
    have mp : 0 < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    rw [← show ((4 : ℕ) : ℝ) = 4 by norm_num, ← log_pow, ← log_mul (by positivity) (by positivity)]
    exact log_le_log (by exact_mod_cast rp) (by exact_mod_cast rd)
  have lower : n * log M ≤ log K + tupleH w := by
    have mx := max_bound hc hd he m
    have mp : 0 < (M : ℝ) ^ n := by
      have : 0 < M := by omega
      positivity
    have b := log_le_log mp mx
    have pos : 0 < (K : ℝ) * ((⨆ j, |w j| : ℤ) : ℝ) := mp.trans_le mx
    rw [log_pow, log_mul (by positivity) (right_ne_zero_of_mul pos.ne')] at b
    exact b
  have lt : 17/4 * log K + C < (n - 13 : ℝ) * log 2 :=
    (div_lt_iff₀ l).mp (by linarith [show (N : ℝ) ≤ n by exact_mod_cast hn])
  have le := mul_le_mul_of_nonneg_left ml (show (0 : ℝ) ≤ n - 13 by
    have : (13:ℝ) ≤ n := by exact_mod_cast hn'
    linarith)
  linarith

end FueterPolyaKO

module

public import FueterPolyaKO.Quadratic
public import FueterPolyaKO.Split
import BrowkinN4Solution
import FueterPolyaKO.Collision
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Algebra.Ring.Parity

/-! Clear denominators to prove eventual injectivity on the rational plane.
This module also exports the independent quadratic classification and splitting lemma. -/

namespace FueterPolyaKO
open Finset Filter BrowkinBrzezinskiN4

private lemma clear4 (f : Fin 4 → ℚ) :
    ∃ D : ℚ, D ≠ 0 ∧ ∀ i, ∃ z : ℤ, (z : ℚ) = D * f i := by
  let k : ℕ := ∏ i, (f i).den
  have hk : k ≠ 0 := prod_ne_zero_iff.mpr fun i _ => (f i).den_ne_zero
  refine ⟨k,by exact_mod_cast hk,fun i => ?_⟩
  obtain ⟨t,ht⟩ := (show (f i).den ∣ k from dvd_prod_of_mem (fun j => (f j).den) (mem_univ i))
  refine ⟨t * (f i).num,?_⟩
  have e := (div_eq_iff (by exact_mod_cast (f i).den_ne_zero : ((f i).den : ℚ) ≠ 0)).mp
    (Rat.num_div_den (f i))
  rw [ht,Int.cast_mul,Int.cast_natCast,Nat.cast_mul,e]
  ring

public theorem odd_power_weighted_eventually_injective (a b : ℤ) (ha : 0 < a) (hb : 0 < b)
    (hab : a ≠ b) (h2 : 2*a ≠ b) (h3 : 2*b ≠ a) :
    ∃ N₀ : ℕ, ∀ n : ℕ, Odd n → N₀ ≤ n →
      Function.Injective fun p : ℚ × ℚ => a * p.1 ^ n + b * p.2 ^ n := by
  obtain ⟨C,h⟩ := browkin_brzezinski_four_upper (1/4) (by norm_num)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (integer_collision (C := C) h ha hb hab h2 h3)
  refine ⟨N,?_⟩
  rintro n odd hn ⟨x,y⟩ ⟨u,v⟩ e
  change (a : ℚ) * x^n + b*y^n = a*u^n + b*v^n at e
  obtain ⟨D,hD,hf⟩ := clear4 ![x,u,v,y]
  obtain ⟨X,hx⟩ : ∃ X : ℤ, (X : ℚ) = D*x := hf 0
  obtain ⟨U,hu⟩ : ∃ U : ℤ, (U : ℚ) = D*u := hf 1
  obtain ⟨V,hv⟩ : ∃ V : ℤ, (V : ℚ) = D*v := hf 2
  obtain ⟨Y,hy⟩ : ∃ Y : ℤ, (Y : ℚ) = D*y := hf 3
  have eq : a*(X^n-U^n) = b*(V^n-Y^n) := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    rw [hx,hu,hv,hy,mul_pow,mul_pow,mul_pow,mul_pow]
    linear_combination D^n * e
  obtain ⟨xu,vy⟩ := hN n hn X U V Y eq
  have i : Function.Injective (fun z : ℤ => z ^ n) := odd.strictMono_pow.injective
  exact Prod.ext (mul_left_cancel₀ hD (hx.symm.trans (by rw [i xu,hu])))
    (mul_left_cancel₀ hD (hy.symm.trans (by rw [← i vy,hv])))

public theorem odd_power_eventually_injective :
    ∃ N₀ : ℕ, ∀ n : ℕ, Odd n → N₀ ≤ n →
      Function.Injective fun p : ℚ × ℚ => p.1 ^ n + 3 * p.2 ^ n := by
  simpa using odd_power_weighted_eventually_injective 1 3 (by decide) (by decide)
    (by decide) (by decide) (by decide)

end FueterPolyaKO

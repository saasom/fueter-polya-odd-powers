module

public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Odd powers over the rationals and quadratic pairings of the natural quadrant

The two problems use different domains. Injectivity on the rational plane
includes the axes and makes no assertion of surjectivity. On the natural
quadrant, including zero, a pairing is a bijection onto the naturals.

These are isolated comparison statements. Each private specification stands
in for a proof here only. The solution imports none of them. We spell out
the four-term condition so that only Mathlib is needed to read the statements.
-/

namespace BrowkinBrzezinskiN4

/-- A primitive zero sum of four nonzero integers. The normalized gcd is one,
and every nonempty proper subset of positions has nonzero sum. -/
@[expose] public def AdmissibleFourTuple (a : Fin 4 → ℤ) : Prop :=
  (∀ i, a i ≠ 0) ∧ Finset.univ.gcd a = 1 ∧ ∑ i, a i = 0 ∧
  ∀ s : Finset (Fin 4), s.Nonempty → s ⊂ Finset.univ → ∑ i ∈ s, a i ≠ 0

end BrowkinBrzezinskiN4

namespace FueterPolyaKO
open MvPolynomial Finset BrowkinBrzezinskiN4

private axiom spec_odd_power_weighted_eventually_injective (a b : ℤ) (ha : 0 < a) (hb : 0 < b)
    (hab : a ≠ b) (h2 : 2*a ≠ b) (h3 : 2*b ≠ a) :
    ∃ N₀ : ℕ, ∀ n : ℕ, Odd n → N₀ ≤ n →
      Function.Injective fun p : ℚ × ℚ => a * p.1 ^ n + b * p.2 ^ n

/-- For fixed positive integer weights with ratio outside {1/2, 1, 2},
there is a threshold depending on the weights that works for every odd
exponent at or above it and all pairs of rational inputs. -/
public theorem odd_power_weighted_eventually_injective (a b : ℤ) (ha : 0 < a) (hb : 0 < b)
    (hab : a ≠ b) (h2 : 2*a ≠ b) (h3 : 2*b ≠ a) :
    ∃ N₀ : ℕ, ∀ n : ℕ, Odd n → N₀ ≤ n →
      Function.Injective fun p : ℚ × ℚ => a * p.1 ^ n + b * p.2 ^ n :=
  spec_odd_power_weighted_eventually_injective a b ha hb hab h2 h3

private axiom spec_odd_power_eventually_injective :
    ∃ N₀ : ℕ, ∀ n : ℕ, Odd n → N₀ ≤ n →
      Function.Injective fun p : ℚ × ℚ => p.1 ^ n + 3 * p.2 ^ n

/-- The weights 1 and 3 give eventual injectivity on the full rational plane.
The threshold is existential. No explicit numerical cutoff is asserted. -/
public theorem odd_power_eventually_injective :
    ∃ N₀ : ℕ, ∀ n : ℕ, Odd n → N₀ ≤ n →
      Function.Injective fun p : ℚ × ℚ => p.1 ^ n + 3 * p.2 ^ n :=
  spec_odd_power_eventually_injective

private axiom spec_quadratic_pairing_unique (p : MvPolynomial (Fin 2) ℝ) (E : ℕ × ℕ ≃ ℕ)
    (hp : p.totalDegree ≤ 2)
    (he : ∀ x y : ℕ, eval ![(x : ℝ), (y : ℝ)] p = (E (x,y) : ℝ)) :
    2*p = (X 0 + X 1)^2 + 3*X 0 + X 1 ∨ 2*p = (X 0 + X 1)^2 + X 0 + 3*X 1

/-- If a real polynomial of total degree at most two agrees on ℕ² with a
bijection onto ℕ, it is one of the two Cantor polynomials. The conclusion
is a polynomial identity after doubling, up to exchanging the variables. -/
public theorem quadratic_pairing_unique (p : MvPolynomial (Fin 2) ℝ) (E : ℕ × ℕ ≃ ℕ)
    (hp : p.totalDegree ≤ 2)
    (he : ∀ x y : ℕ, eval ![(x : ℝ), (y : ℝ)] p = (E (x,y) : ℝ)) :
    2*p = (X 0 + X 1)^2 + 3*X 0 + X 1 ∨ 2*p = (X 0 + X 1)^2 + X 0 + 3*X 1 :=
  spec_quadratic_pairing_unique p E hp he

private axiom spec_split_three_admissible (x u v : ℤ) (n : ℕ) (hn : 2 ≤ n)
    (hx : x ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) (prim : univ.gcd ![x,u,v] = 1)
    (eq : x^n = u^n + 3*v^n) :
    AdmissibleFourTuple ![x^n,-(u^n),-(2*v^n),-(v^n)]

/-- For primitive nonzero integer bases satisfying xⁿ = uⁿ + 3vⁿ, splitting
3 as 2 + 1 gives an admissible tuple for every n ≥ 2, even or odd. -/
public theorem split_three_admissible (x u v : ℤ) (n : ℕ) (hn : 2 ≤ n)
    (hx : x ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) (prim : univ.gcd ![x,u,v] = 1)
    (eq : x^n = u^n + 3*v^n) :
    AdmissibleFourTuple ![x^n,-(u^n),-(2*v^n),-(v^n)] :=
  spec_split_three_admissible x u v n hn hx hu hv prim eq

end FueterPolyaKO

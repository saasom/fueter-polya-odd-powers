module
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Logic.Equiv.Basic

/-! Equal values along integral tangents constrain the quadratic part of a pairing. -/

namespace FueterPolyaKO
namespace Quadratic
local macro "box_omega" : tactic => `(tactic| (try simp only [abs_eq_max_neg] at *) <;> omega)

@[expose] public def Q (a b c d e f x y : ℤ) : ℤ :=
  a*x^2 + 2*b*x*y + c*y^2 + d*x + e*y + f

@[expose] public def Inj (a b c d e f : ℤ) : Prop :=
  ∀ x y z w : ℤ, 0 ≤ x → 0 ≤ y → 0 ≤ z → 0 ≤ w →
    Q a b c d e f x y = Q a b c d e f z w → x = z ∧ y = w

variable {a b c d e f : ℤ}

/-- A nonzero integral tangent lying in the symmetric box at its midpoint
would give two distinct lattice points on the same level set. -/
private lemma tangent (h : Inj a b c d e f) {x y u v : ℤ}
    (hu : |u| ≤ x) (hv : |v| ≤ y)
    (eq : (2*a*x + 2*b*y + d)*u + (2*b*x + 2*c*y + e)*v = 0) :
    u = 0 ∧ v = 0 := by
  have hh := h (x+u) (y+v) (x-u) (y-v) (by box_omega) (by box_omega) (by box_omega) (by box_omega)
    (by unfold Q; linear_combination 2*eq)
  box_omega

private lemma grow {s t : ℤ} (hs : 0 < s) (ht : 0 ≤ t) : t ≤ s*t := by
  nlinarith [show 1 ≤ s by box_omega]

private lemma ray (h : Inj a b c d e f) {X Y r s p q k : ℤ}
    (hx : 0 < X) (hy : 0 ≤ Y)
    (hr : 0 < r ∨ |q| ≤ X ∧ r = 0) (hs : 0 < s ∨ |p| ≤ Y ∧ s = 0)
    (hp : p = 2*a*X + 2*b*Y + d) (hq : q = 2*b*X + 2*c*Y + e)
    (hu : a*r + b*s = k*p) (hv : b*r + c*s = k*q) : False := by
  let t := |p| + |q| + 1
  have ht : 0 ≤ t := by unfold t; box_omega
  have x : |q| ≤ X + r*t := by
    rcases hr with hr | ⟨h1,h2⟩
    · have := grow hr ht
      unfold t at *
      box_omega
    · rwa [h2,zero_mul,add_zero]
  have y : |p| ≤ Y + s*t := by
    rcases hs with hs | ⟨h1,h2⟩
    · have := grow hs ht
      unfold t at *
      box_omega
    · rwa [h2,zero_mul,add_zero]
  have h1 : 2*a*(X+r*t) + 2*b*(Y+s*t) + d = p + 2*k*p*t := by
    linear_combination -hp + 2*t*hu
  have h2 : 2*b*(X+r*t) + 2*c*(Y+s*t) + e = q + 2*k*q*t := by
    linear_combination -hq + 2*t*hv
  have z := tangent h x (show |-p| ≤ Y+s*t by rwa [abs_neg]) (by rw [h1,h2]; ring)
  have z' := tangent h (show |(1:ℤ)| ≤ X+r*t by
    rcases hr with hr | ⟨h3,h4⟩
    · have := grow hr ht
      unfold t at *
      box_omega
    · rw [h4,zero_mul,add_zero]
      -- A stationary point needs room in at least one coordinate.
      box_omega) (show |(0:ℤ)| ≤ Y+s*t by box_omega) (by rw [h1,show p = 0 by omega]; ring)
  box_omega

public lemma singular (h : Inj a b c d e f) : a*c = b^2 := by
  by_contra ne
  let D := a*c-b^2
  have nz : D ≠ 0 := sub_ne_zero.mpr ne
  let A := D*(c*d-b*e)
  let B := D*(a*e-b*d)
  let X := |A|+|B|+1
  have hx : 0 < X := by unfold X; box_omega
  have lt := grow (show 0 < 2*D^2 by positivity) hx.le
  let p := 2*a*X+2*b*X+d
  let q := 2*b*X+2*c*X+e
  apply ray (k := D^2) (p := p) (q := q) (r := 2*D^2*X+A) (s := 2*D^2*X+B)
    h hx hx.le (.inl (by unfold X at *; box_omega)) (.inl (by unfold X at *; box_omega)) rfl rfl
  · unfold p A B D; ring
  · unfold q A B D; ring

public lemma positive (h : Inj a b c d e f)
    (nn : ∀ x y, 0 ≤ x → 0 ≤ y → 0 ≤ Q a b c d e f x y) :
    0 < a ∧ 0 < b ∧ 0 < c := by
  have det := singular h
  have ha : 0 ≤ a := by
    by_contra! ha
    let t := |d|+|f|+2
    have ht : 0 < t := by unfold t; box_omega
    have m := nn t 0 ht.le le_rfl
    simp [Q] at m
    nlinarith [mul_nonneg (show 0 ≤ -a-1 by box_omega) (sq_nonneg t),
      mul_nonneg (show 0 ≤ t-d-1 by unfold t; box_omega) ht.le,show f < t by unfold t; box_omega]
  have hc : 0 ≤ c := by
    by_contra! hc
    let t := |e|+|f|+2
    have ht : 0 < t := by unfold t; box_omega
    have m := nn 0 t le_rfl ht.le
    simp [Q] at m
    nlinarith [mul_nonneg (show 0 ≤ -c-1 by box_omega) (sq_nonneg t),
      mul_nonneg (show 0 ≤ t-e-1 by unfold t; box_omega) ht.le,show f < t by unfold t; box_omega]
  have pa : 0 < a := by
    by_contra! na
    have za : a = 0 := by box_omega
    have zb : b = 0 := by nlinarith
    subst a b
    exact ray (X := 1) (Y := |d|) (r := 1) (s := 0) (k := 0)
      h (by decide) (abs_nonneg _) (.inl (by decide)) (.inr ⟨by simp,rfl⟩)
      rfl rfl (by ring) (by ring)
  have pc : 0 < c := by
    by_contra! nc
    have zc : c = 0 := by box_omega
    have zb : b = 0 := by nlinarith
    subst c b
    exact ray (X := |e|+1) (Y := 0) (r := 0) (s := 1) (k := 0)
      h (by positivity) (by decide) (.inr ⟨by simp,rfl⟩) (.inl (by decide))
      rfl rfl (by ring) (by ring)
  refine ⟨pa,?_,pc⟩
  by_contra! nb
  have neg : b < 0 := by nlinarith [mul_pos pa pc]
  exact ray (X := 1) (Y := 1) (r := -b) (s := a) (k := 0)
    h (by decide) (by decide) (.inl (by box_omega)) (.inl pa) rfl rfl (by ring) (by nlinarith)

end Quadratic
end FueterPolyaKO

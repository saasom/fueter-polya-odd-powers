module
public import FueterPolyaKO.Rigidity

/-! Reduce two-, three- and four-term collisions to the same rigidity estimate. -/

namespace FueterPolyaKO
open Filter

variable {C : ℝ} {a b : ℤ}

/-- Three identical copies of one side also handle a two-term relation. -/
private theorem pair (h : Upper C) (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    ∀ᶠ n : ℕ in atTop, ∀ x y : ℤ, x ≠ 0 → |a*x^n| ≠ |b*y^n| := by
  filter_upwards [rigid h ha.ne' ha.ne' ha.ne' (show -(3*b) ≠ 0 by omega)] with n H
  intro x y hx eq
  rw [abs_mul,abs_mul,abs_of_pos ha,abs_of_pos hb,abs_pow,abs_pow] at eq
  have p := pow_pos (abs_pos.mpr hx) n
  have pa := mul_pos ha p
  have hy : |y| ≠ 0 := by
    intro e
    rw [e] at eq
    by_cases hn : n = 0
    · simp [hn] at eq; contradiction
    rw [zero_pow hn,mul_zero] at eq
    exact pa.ne' eq
  have e := H |x| |x| |x| |y| (abs_ne_zero.mpr hx) (abs_ne_zero.mpr hx)
    (abs_ne_zero.mpr hx) hy (by linarith) (by linarith) (by linarith) (by linarith)
  have same := e.2.2
  simp only [abs_pow,abs_abs] at same
  rw [← same] at eq
  exact hab (mul_right_cancel₀ p.ne' eq)

/-- Double the triple, then split its singleton side equally. -/
private theorem triple (h : Upper C) (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (h2 : 2*a ≠ b) :
    ∀ᶠ n : ℕ in atTop, ∀ x u y : ℤ, y ≠ 0 → a*(x^n-u^n) ≠ b*y^n := by
  filter_upwards [pair h ha hb hab, pair h (show 0 < 2*a by omega) hb h2,
    rigid h (show 2*a ≠ 0 by omega) (show -(2*a) ≠ 0 by omega) (neg_ne_zero.mpr hb.ne')
      (neg_ne_zero.mpr hb.ne'), eventually_gt_atTop 0] with n P Q H hn
  intro x u y hy eq
  have nz := mul_ne_zero hb.ne' (pow_ne_zero n hy)
  have hu : u ≠ 0 := by
    rintro rfl
    rw [zero_pow hn.ne',sub_zero] at eq
    exact P x y (fun e => by rw [e,zero_pow hn.ne',mul_zero] at eq; exact nz eq.symm)
      (congrArg abs eq)
  have hx : x ≠ 0 := by
    rintro rfl
    rw [zero_pow hn.ne',zero_sub,mul_neg] at eq
    exact P u y hu (by rw [← eq,abs_neg])
  have test : 2*a*x^n + -(b)*y^n ≠ 0 := fun e => Q x y hx
    (congrArg abs (by linarith : 2*a*x^n = b*y^n))
  have e := H x u y y hx hu hy hy (by linarith) (by intro he; apply nz; linarith) test test
  rcases abs_eq_abs.mp e.1 with hu' | hu'
  · apply nz; rw [hu'] at eq; linarith
  · apply test; rw [hu'] at eq ⊢; linarith

public theorem integer_collision (h : Upper C) (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (h2 : 2*a ≠ b) (h3 : 2*b ≠ a) :
    ∀ᶠ n : ℕ in atTop, ∀ x u v y : ℤ, a*(x^n-u^n) = b*(v^n-y^n) →
      x^n = u^n ∧ v^n = y^n := by
  filter_upwards [pair h ha hb hab, triple h ha hb hab h2, triple h hb ha hab.symm h3,
    rigid h ha.ne' (neg_ne_zero.mpr ha.ne') (neg_ne_zero.mpr hb.ne') hb.ne',
    eventually_gt_atTop 0] with n P T U H hn
  intro x u v y eq
  by_cases same : x^n = u^n
  · refine ⟨same,sub_eq_zero.mp ((mul_eq_zero.mp ?_).resolve_left hb.ne')⟩
    rw [← eq,same,sub_self,mul_zero]
  have other : v^n ≠ y^n := by
    intro e
    rw [e,sub_self,mul_zero] at eq
    exact same (sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left ha.ne'))
  exfalso
  have hx : x ≠ 0 := by
    rintro rfl
    rw [zero_pow hn.ne'] at eq same
    exact U y v u (fun e => by rw [e,zero_pow hn.ne'] at same; contradiction) (by linarith)
  have hu : u ≠ 0 := by
    rintro rfl
    rw [zero_pow hn.ne',sub_zero] at eq
    exact U v y x hx eq.symm
  have hv : v ≠ 0 := by
    rintro rfl
    rw [zero_pow hn.ne'] at eq other
    exact T u x y (fun e => by rw [e,zero_pow hn.ne'] at other; contradiction) (by linarith)
  have hy : y ≠ 0 := by
    rintro rfl
    rw [zero_pow hn.ne',sub_zero] at eq
    exact T x u v hv eq
  have e := H x u v y hx hu hv hy (by linarith)
    (by intro e; exact same (mul_left_cancel₀ ha.ne' (by linarith : a*x^n = a*u^n)))
    (by intro e; exact P x v hx (congrArg abs (by linarith : a*x^n = b*v^n)))
    (by intro e; exact P x y hx (by rw [show a*x^n = -(b*y^n) by linarith,abs_neg]))
  have xu := (abs_eq_abs.mp e.1).resolve_left same
  have vy := (abs_eq_abs.mp (e.2.1.symm.trans e.2.2)).resolve_left other
  rw [xu,vy] at eq
  exact P u y hu (congrArg abs (by linarith : a*u^n = b*y^n))

end FueterPolyaKO

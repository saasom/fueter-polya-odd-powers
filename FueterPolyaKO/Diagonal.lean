module
public import FueterPolyaKO.Counting

/-! Recover the linear and constant terms from consecutive diagonals of the quadrant. -/

namespace FueterPolyaKO.Quadratic

variable {d e f : ℤ}

private lemma ordered (h : Inj 1 1 1 d e f) (hd : e < d) (hf : 0 ≤ f)
    (par : ∃ k m : ℤ, d-e = 2*k ∧ 1+e = 2*m)
    (hit : ∀ n : ℕ, ∃ x y : ℤ, 0 ≤ x ∧ 0 ≤ y ∧ Q 1 1 1 d e f x y = 2*n) :
    d = 3 ∧ e = 1 ∧ f = 0 := by
  obtain ⟨k,m,dk,em⟩ := par
  have gap (t : ℤ) (ht : 0 ≤ t) : k*t-m < t := by
    by_contra! he
    let s := k*t-m
    have st : t ≤ s := he
    obtain ⟨_,bad⟩ := h t (s-t) 0 (s+1) ht (by omega) le_rfl (by omega) (by
      unfold Q s
      linear_combination t*dk - em)
    omega
  have pos := gap 0 le_rfl
  rw [mul_zero] at pos
  have one : k = 1 := by
    have := gap m (by omega)
    by_contra ne
    nlinarith [mul_nonneg (show 0 ≤ k-2 by omega) (show 0 ≤ m by omega)]
  have lower (x y : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
      f + e*(x+y) ≤ Q 1 1 1 d e f x y := by
    unfold Q
    nlinarith [sq_nonneg (x+y),mul_nonneg (sub_nonneg.mpr hd.le) hx]
  obtain ⟨x,y,hx,hy,h0⟩ := hit 0
  obtain ⟨z,w,hz,hw,h1⟩ := hit 1
  norm_num at h0 h1
  have f0 : f = 0 := by
    nlinarith [lower x y hx hy, mul_nonneg (show 0 ≤ e by omega) (add_nonneg hx hy)]
  have nz : 1 ≤ z+w := by
    by_contra! h'
    have zz : z = 0 := by omega
    have ww : w = 0 := by omega
    simp [Q,zz,ww,f0] at h1
  have : e ≤ 2 := by nlinarith [lower z w hz hw]
  omega

public theorem classify (a b c d e f : ℤ) (E : ℕ × ℕ ≃ ℕ)
    (rep : ∀ x y : ℕ, Q a b c d e f x y = 2*E (x,y)) :
    a = 1 ∧ b = 1 ∧ c = 1 ∧ f = 0 ∧ (d = 3 ∧ e = 1 ∨ d = 1 ∧ e = 3) := by
  have eq (x y : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
      Q a b c d e f x y = 2*E (x.toNat,y.toNat) := by
    simpa [Int.toNat_of_nonneg hx,Int.toNat_of_nonneg hy] using rep x.toNat y.toNat
  have h : Inj a b c d e f := by
    intro x y z w hx hy hz hw he
    rw [eq x y hx hy,eq z w hz hw] at he
    have u := E.injective (show E (x.toNat,y.toNat) = E (z.toNat,w.toNat) by omega)
    simp only [Prod.mk.injEq] at u
    omega
  have nn (x y : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ Q a b c d e f x y := by
    rw [eq x y hx hy]; omega
  have hf : 0 ≤ f := by simpa [Q] using nn 0 0 le_rfl le_rfl
  obtain ⟨ha,hb,hc⟩ := positive h nn
  have det := singular h
  have inv (i : ℕ) : Q a b c d e f (E.symm i).1 (E.symm i).2 = 2*i := by
    rw [rep,Prod.mk.eta,E.apply_symm_apply]
  have aa := leading ha hb hc hf E.symm E.symm.injective inv
  have cc := leading (d := e) (e := d) hc hb ha hf (fun i => (E.symm i).swap)
    (Prod.swap_injective.comp E.symm.injective) (by
      intro i
      rw [← inv i]
      simp only [Q,Prod.fst_swap,Prod.snd_swap]
      ring)
  subst a c
  have bb : b = 1 := by nlinarith
  subst b
  refine ⟨rfl,rfl,rfl,?_⟩
  have hit (i : ℕ) : ∃ x y : ℤ, 0 ≤ x ∧ 0 ≤ y ∧ Q 1 1 1 d e f x y = 2*i :=
    ⟨_,_,Int.natCast_nonneg _,Int.natCast_nonneg _,inv i⟩
  have xx := rep 1 0
  have yy := rep 0 1
  have oo := rep 0 0
  simp [Q] at xx yy oo
  rcases lt_trichotomy e d with lt | eq' | gt
  · obtain ⟨_,_,_⟩ := ordered h lt hf ⟨(E (1,0):ℤ)-E (0,1),(E (0,1):ℤ)-E (0,0),
      by omega,by omega⟩ hit
    omega
  · have := (h 0 1 1 0 le_rfl (by decide) (by decide) le_rfl (by simp [Q,eq'])).1
    omega
  · have swap (x y : ℤ) : Q 1 1 1 e d f x y = Q 1 1 1 d e f y x := by unfold Q; ring
    have hs : Inj 1 1 1 e d f := by
      intro x y z w hx hy hz hw he
      rw [swap,swap z] at he
      exact (h y x w z hy hx hw hz he).symm
    obtain ⟨_,_,_⟩ := ordered hs gt hf ⟨(E (0,1):ℤ)-E (1,0),(E (1,0):ℤ)-E (0,0),
      by omega,by omega⟩ (by
        intro i
        obtain ⟨x,y,hx,hy,hxy⟩ := hit i
        exact ⟨y,x,hy,hx,(swap y x).trans hxy⟩)
    omega

end FueterPolyaKO.Quadratic

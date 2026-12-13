module
public import FueterPolyaKO.Gradient
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.NormNum

/-! A finite lattice count forces both pure quadratic coefficients of twice a pairing to be one. -/

namespace FueterPolyaKO.Quadratic

/-- Pack two reflected copies of the occupied triangle and a vacant corner
into the same square. Their combined cardinality exceeds its capacity. -/
private lemma room (K : ℕ) (hk : 10 ≤ K) (p : ℕ → ℕ × ℕ) (hp : Function.Injective p)
    (small : ∀ i < 4950*K^2, (p i).1 + (p i).2 < 100*K ∧ (p i).1 < 75*K) : False := by
  let N := 4950*K^2
  let L := 100*K
  let S := Fin N ⊕ Fin N ⊕ (Fin (12*K) × Fin (12*K))
  let g : S → ℕ × ℕ := Sum.elim (fun i => p i)
    (Sum.elim (fun i => (L-(p i).1,L-(p i).2)) (fun z => (75*K+z.1.val,z.2.val)))
  have sm (i : Fin N) := small i i.isLt
  have bd (s : S) : (g s).1 < L+1 ∧ (g s).2 < L+1 := by
    rcases s with i | i | z
    · have := sm i
      simp only [g,Sum.elim_inl,L]; omega
    · simp only [g,Sum.elim_inr,Sum.elim_inl]; omega
    · simp only [g,Sum.elim_inr,L]; omega
  let F : S → Fin (L+1) × Fin (L+1) := fun s => (⟨_,(bd s).1⟩,⟨_,(bd s).2⟩)
  have ij : Function.Injective F := by
    intro s t he
    have e : g s = g t := congrArg (fun z => (z.1.val,z.2.val)) he
    rcases s with i | i | z <;> rcases t with j | j | w <;>
      simp only [g, Sum.elim_inl,Sum.elim_inr,L,Prod.mk.injEq] at e
    · exact congrArg Sum.inl (Fin.ext (hp e))
    · have := sm i; have := sm j
      have := congrArg Prod.fst e; have := congrArg Prod.snd e; dsimp at *; omega
    · have := sm i; have := congrArg Prod.fst e; dsimp at *; omega
    · have := sm i; have := sm j
      have := congrArg Prod.fst e; have := congrArg Prod.snd e; dsimp at *; omega
    · have := sm i; have := sm j
      apply congrArg Sum.inr; apply congrArg Sum.inl; apply Fin.ext; apply hp; apply Prod.ext <;> omega
    · have := sm i; omega
    · have := sm j; have := congrArg Prod.fst e; dsimp at *; omega
    · have := sm j; omega
    · apply congrArg Sum.inr; apply congrArg Sum.inr; apply Prod.ext <;> apply Fin.ext <;> omega
  have card := Fintype.card_le_of_injective F ij
  simp [S,N,L] at card
  nlinarith

variable {a b c d e f : ℤ}

private lemma small (K x y : ℤ) (hk : 10 ≤ K) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : (x+y)^2 + x^2 - K*(x+y) < 9900*K^2) : x+y < 100*K ∧ x < 75*K := by
  have lt : x+y < 100*K := by
    by_contra! he
    nlinarith [mul_nonneg (sub_nonneg.mpr he) (show 0 ≤ x+y+99*K by omega)]
  refine ⟨lt,?_⟩
  by_contra! he
  nlinarith [mul_nonneg (show 0 ≤ K by omega) (sub_nonneg.mpr lt.le)]

public theorem leading (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hf : 0 ≤ f)
    (p : ℕ → ℕ × ℕ) (hp : Function.Injective p)
    (he : ∀ i, Q a b c d e f (p i).1 (p i).2 = 2*i) : a = 1 := by
  by_contra hn
  let K := d.natAbs + e.natAbs + 10
  have hk : 10 ≤ K := by unfold K; omega
  apply room K hk p hp
  intro i hi
  let x : ℤ := (p i).1
  let y : ℤ := (p i).2
  have hx : 0 ≤ x := by unfold x; omega
  have hy : 0 ≤ y := by unfold y; omega
  have eq : Q a b c d e f x y = 2*i := he i
  have h : (x+y)^2 + x^2 - K*(x+y) < 9900*(K:ℤ)^2 := by
    unfold Q at eq
    have ii : (i:ℤ) < 4950*(K:ℤ)^2 := by exact_mod_cast hi
    have aa := mul_nonneg (show 0 ≤ a-2 by omega) (sq_nonneg x)
    have bb := mul_nonneg (show 0 ≤ b-1 by omega) (mul_nonneg hx hy)
    have cc := mul_nonneg (show 0 ≤ c-1 by omega) (sq_nonneg y)
    have dd := mul_nonneg (show 0 ≤ d+(K:ℤ) by unfold K; omega) hx
    have ee := mul_nonneg (show 0 ≤ e+(K:ℤ) by unfold K; omega) hy
    linarith
  obtain ⟨h1,h2⟩ := small K x y (by omega) hx hy h
  unfold x y at h1
  unfold x at h2
  omega

end FueterPolyaKO.Quadratic

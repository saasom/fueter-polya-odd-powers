module

public import FueterPolyaKO.Quadratic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Set.Function
import Mathlib.Tactic.Positivity

/-! Degree and value-counting hypotheses for polynomial pairing problems. -/

@[expose] public section
noncomputable section
namespace FueterPolyaKO
open MvPolynomial

abbrev BinaryPolynomial := MvPolynomial (Fin 2) ℚ
def evaluation (f : BinaryPolynomial) (z : ℚ × ℚ) : ℚ := eval ![z.1, z.2] f
def integerEvaluation (f : BinaryPolynomial) (z : ℤ × ℤ) : ℚ := evaluation f ((z.1 : ℚ), (z.2 : ℚ))

def LandauFew (f : BinaryPolynomial) : Prop := ∃ C : ℝ, ∀ N : ℝ, 2 ≤ N → ∀ T : Finset ℚ,
  (∀ r ∈ T, r ∈ Set.range (integerEvaluation f) ∧ |(r : ℝ)| ≤ N) → (T.card : ℝ) ≤ C * N / Real.sqrt (Real.log N)
def FewIfBelow : Prop := ∀ f : BinaryPolynomial, BddBelow (Set.range (integerEvaluation f)) → LandauFew f

def NotOntoNat : Prop := ∀ f : BinaryPolynomial, Set.range (integerEvaluation f) ≠ Set.range (Nat.cast : ℕ → ℚ)
def NoIntPairing : Prop := ∀ f : BinaryPolynomial, ¬ Set.BijOn (integerEvaluation f) Set.univ (Set.range (Int.cast : ℤ → ℚ))
def NoRatPairing : Prop := ∀ f : MvPolynomial (Fin 2) ℚ, ¬ Function.Bijective (evaluation f)
def PairingUnique : Prop := ∀ (f : MvPolynomial (Fin 2) ℝ) (e : ℕ × ℕ ≃ ℕ),
  (∀ x y : ℕ, eval ![(x : ℝ), (y : ℝ)] f = (e (x, y) : ℝ)) →
    2 * f = (X 0 + X 1) ^ 2 + 3 * X 0 + X 1 ∨ 2 * f = (X 0 + X 1) ^ 2 + X 0 + 3 * X 1

theorem misses_naturals {f : BinaryPolynomial} (few : LandauFew f) :
    ¬ Set.range (Nat.cast : ℕ → ℚ) ⊆ Set.range (integerEvaluation f) := by
  intro cover
  obtain ⟨C,hC⟩ := few
  obtain ⟨m,hm⟩ := exists_nat_gt (max 2 (Real.exp (C^2)))
  have hm2 := (le_max_left _ _).trans_lt hm
  have log := Real.lt_log_iff_exp_lt (by linarith : 0 < (m:ℝ)) |>.mpr
    ((le_max_right _ _).trans_lt hm)
  have sq : C < Real.sqrt (Real.log m) := by
    nlinarith [Real.sq_sqrt (show 0 ≤ Real.log m by nlinarith),Real.sqrt_nonneg (Real.log m)]
  let T := (Finset.range m).image (Nat.cast : ℕ → ℚ)
  have card : T.card = m := by rw [Finset.card_image_of_injective _ Nat.cast_injective,Finset.card_range]
  have h := hC m hm2.le T (by
    intro r hr
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hr
    refine ⟨cover ⟨k,rfl⟩,?_⟩
    rw [Rat.cast_natCast,abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast (Finset.mem_range.mp hk).le)
  rw [card] at h
  have sp := Real.sqrt_pos.2 (show 0 < Real.log m by nlinarith)
  nlinarith [(le_div_iff₀ sp).mp h]

theorem not_onto_nat_of_few_if_below (h : FewIfBelow) : NotOntoNat := by
  intro f hf
  apply misses_naturals (h f ?_) hf.ge
  rw [hf]
  exact ⟨0,by rintro _ ⟨n,rfl⟩; exact Nat.cast_nonneg n⟩

/-- Degree control alone is enough. In particular this uses only the
first quadrant case of the sector assertion. -/
theorem pairing_unique_of_degree
    (hd : ∀ f : MvPolynomial (Fin 2) ℝ,
      Set.BijOn (fun z : ℕ × ℕ => eval ![(z.1 : ℝ),(z.2 : ℝ)] f)
        Set.univ (Set.range (Nat.cast : ℕ → ℝ)) → f.totalDegree ≤ 2) : PairingUnique := by
  intro f E h
  apply quadratic_pairing_unique f E (hd f ?_) h
  refine ⟨fun z _ => ⟨E z,(h z.1 z.2).symm⟩,?_,?_⟩
  · intro x _ y _ eq
    dsimp only at eq
    rw [h,h] at eq
    exact E.injective (Nat.cast_injective eq)
  · rintro _ ⟨n,rfl⟩
    exact ⟨E.symm n,Set.mem_univ _,by dsimp only; rw [h,Prod.mk.eta,E.apply_symm_apply]⟩

end FueterPolyaKO

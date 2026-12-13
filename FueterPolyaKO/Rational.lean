module

public import FueterPolyaKO.Reductions
public import Mathlib.Algebra.Polynomial.Roots

/-! A rational formula for one inverse coordinate obstructs polynomial injectivity. -/

namespace FueterPolyaKO
open Polynomial Filter

/-- It suffices to parametrize the first coordinate alone, away from finitely
many target values. The second coordinate need not be a rational function. -/
@[expose] public def PartialSection (f : BinaryPolynomial) : Prop :=
  ∃ U V : ℚ[X], U ≠ 0 ∧ ∀ᶠ t : ℚ in cofinite,
    ∃ z : ℚ × ℚ, evaluation f z = t ∧ U.eval t * z.1 = V.eval t

public theorem no_partial_section {f : BinaryPolynomial} (hi : Function.Injective (evaluation f))
    (hs : PartialSection f) : False := by
  obtain ⟨U,V,hu,h⟩ := hs
  have line (x : ℚ) : Function.Injective (fun y : ℚ => evaluation f (x,y)) :=
    fun _ _ e => (Prod.mk.inj (hi e)).2
  have fixed (x : ℚ) : ∀ᶠ t : ℚ in cofinite, ∀ y : ℚ,
      evaluation f (x,y) = t → U.eval t * x = V.eval t := by
    filter_upwards [h] with t ht
    obtain ⟨z,hz,he⟩ := ht
    intro y hy
    rwa [hi (hz.trans hy.symm)] at he
  have vz : V = 0 := by
    by_contra ne
    obtain ⟨y,hy,hv⟩ := ((line 0).tendsto_cofinite.eventually
      ((fixed 0).and (eventually_eval_ne_zero_cofinite ne))).exists
    exact hv (by simpa using (hy y rfl).symm)
  obtain ⟨y,hy,hn⟩ := ((line 1).tendsto_cofinite.eventually
    ((fixed 1).and (eventually_eval_ne_zero_cofinite hu))).exists
  exact hn (by simpa [vz] using hy y rfl)

public theorem no_rat_pairing_of_sections
    (h : ∀ f : BinaryPolynomial, Function.Bijective (evaluation f) → PartialSection f) :
    NoRatPairing :=
  fun f hf => no_partial_section hf.1 (h f hf)

end FueterPolyaKO

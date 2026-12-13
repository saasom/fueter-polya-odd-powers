module
public import FueterPolyaKO.Reductions
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.FieldSimp

/-! Apply a sector degree hypothesis on the closed first quadrant. -/

@[expose] public section
noncomputable section
namespace FueterPolyaKO
open Real MvPolynomial

def sector (s t : ℝ) : Set (ℝ × ℝ) :=
  {z | ∃ r θ : ℝ, 0 ≤ r ∧ s ≤ θ ∧ θ ≤ t ∧ z = (r * Real.cos θ, r * Real.sin θ)}

def DegreeTwo : Prop := ∀ (s t : ℝ) (f : MvPolynomial (Fin 2) ℝ), s < t →
  Set.BijOn (fun z : ℤ × ℤ => eval ![(z.1 : ℝ), (z.2 : ℝ)] f)
    {z | ((z.1 : ℝ), (z.2 : ℝ)) ∈ sector s t} (Set.range (Nat.cast : ℕ → ℝ)) →
      f.totalDegree = 2

private lemma quadrant (x y : ℝ) : (x,y) ∈ sector 0 (π/2) ↔ 0 ≤ x ∧ 0 ≤ y := by
  constructor
  · rintro ⟨r,t,hr,ht,ht',eq⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact ⟨mul_nonneg hr (cos_nonneg_of_mem_Icc ⟨by linarith,ht'⟩),
      mul_nonneg hr (sin_nonneg_of_nonneg_of_le_pi ht (by linarith))⟩
  rintro ⟨hx,hy⟩
  rcases hx.eq_or_lt with h | h
  · exact ⟨y,π/2,hy,pi_div_two_pos.le,le_rfl,by simp [← h]⟩
  let θ := arctan (y/x)
  have hc : 0 < cos θ := cos_arctan_pos _
  refine ⟨x / cos θ,θ,div_nonneg hx hc.le,arctan_nonneg.mpr (div_nonneg hy hx),
    (arctan_lt_pi_div_two _).le,Prod.ext (div_mul_cancel₀ _ hc.ne').symm ?_⟩
  change y = x / cos θ * sin θ
  calc
    y = x * tan θ := by rw [show tan θ = y/x from tan_arctan _, mul_div_cancel₀ _ h.ne']
    _ = _ := by rw [tan_eq_sin_div_cos]; ring

theorem pairing_unique_of_sector (hd : DegreeTwo) : PairingUnique := by
  apply pairing_unique_of_degree
  intro f h
  apply le_of_eq
  apply hd 0 (π/2) f pi_div_two_pos
  have mem (x y : ℤ) : ((x:ℝ),(y:ℝ)) ∈ sector 0 (π/2) ↔ 0 ≤ x ∧ 0 ≤ y := by
    rw [quadrant]
    norm_cast
  simp only [mem]
  have nat (x : ℤ) (hx : 0 ≤ x) : ∃ n : ℕ, x = n := ⟨x.toNat, by omega⟩
  have lift (x y : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
      eval ![(x:ℝ),(y:ℝ)] f = eval ![(x.toNat:ℝ),(y.toNat:ℝ)] f := by
    rw [← Int.cast_natCast x.toNat,← Int.cast_natCast y.toNat,Int.toNat_of_nonneg hx,Int.toNat_of_nonneg hy]
  refine ⟨?_,?_,?_⟩
  · rintro ⟨x,y⟩ ⟨hx,hy⟩
    obtain ⟨i,rfl⟩ := nat x hx
    obtain ⟨j,rfl⟩ := nat y hy
    simpa using h.1 (Set.mem_univ (i,j))
  · rintro ⟨x,y⟩ ⟨hx,hy⟩ ⟨u,v⟩ ⟨hu,hv⟩ eq
    have ne := h.2.1 (Set.mem_univ (x.toNat,y.toNat)) (Set.mem_univ (u.toNat,v.toNat))
      ((lift x y hx hy).symm.trans (eq.trans (lift u v hu hv)))
    simp only [Prod.mk.injEq] at ne ⊢
    omega
  · intro r hr
    obtain ⟨⟨x,y⟩,_,he⟩ := h.2.2 hr
    exact ⟨(x,y),⟨Int.natCast_nonneg _,Int.natCast_nonneg _⟩,by simpa using he⟩

end FueterPolyaKO

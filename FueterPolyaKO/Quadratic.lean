module
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import FueterPolyaKO.Diagonal
import Mathlib.Tactic.NormNum

/-! The Fueter–Pólya classification for real polynomials of total degree at most two. -/

namespace FueterPolyaKO
open MvPolynomial Quadratic
noncomputable section

private abbrev Poly := MvPolynomial (Fin 2) ℝ

private def shape (a b c d e f : ℝ) : Poly :=
  C a * X 0 ^ 2 + C b * X 0 * X 1 + C c * X 1 ^ 2 + C d * X 0 + C e * X 1 + C f

private lemma expand (p : Poly) (hp : p.totalDegree ≤ 2) :
    ∃ a b c d e f, p = shape a b c d e f := by
  suffices ∀ s : Finset (Fin 2 →₀ ℕ), s ⊆ p.support →
      ∃ a b c d e f, ∑ i ∈ s, monomial i (p.coeff i) = shape a b c d e f by
    obtain ⟨a,b,c,d,e,f,h⟩ := this p.support (by rfl)
    exact ⟨a,b,c,d,e,f,p.as_sum.trans h⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun _ => ⟨0,0,0,0,0,0,by simp [shape]⟩
  | @insert i s hi ih =>
    intro sub
    obtain ⟨a,b,c,d,e,f,h⟩ := ih ((Finset.subset_insert _ _).trans sub)
    have le := (le_totalDegree (sub (Finset.mem_insert_self i s))).trans hp
    rw [Finsupp.sum_fintype _ _ (by simp),Fin.sum_univ_two] at le
    rw [Finset.sum_insert hi,h,monomial_eq,Finsupp.prod_fintype _ _ (by simp),Fin.prod_univ_two]
    let t := p.coeff i
    have cases : (i 0 = 0 ∧ i 1 = 0) ∨ (i 0 = 0 ∧ i 1 = 1) ∨ (i 0 = 0 ∧ i 1 = 2) ∨
        (i 0 = 1 ∧ i 1 = 0) ∨ (i 0 = 1 ∧ i 1 = 1) ∨ (i 0 = 2 ∧ i 1 = 0) := by omega
    rcases cases with ⟨u,v⟩|⟨u,v⟩|⟨u,v⟩|⟨u,v⟩|⟨u,v⟩|⟨u,v⟩
    · exact ⟨a,b,c,d,e,f+t,by rw [u,v]; simp [shape,t]; ring⟩
    · exact ⟨a,b,c,d,e+t,f,by rw [u,v]; simp [shape,t]; ring⟩
    · exact ⟨a,b,c+t,d,e,f,by rw [u,v]; simp [shape,t]; ring⟩
    · exact ⟨a,b,c,d+t,e,f,by rw [u,v]; simp [shape,t]; ring⟩
    · exact ⟨a,b+t,c,d,e,f,by rw [u,v]; simp [shape,t]; ring⟩
    · exact ⟨a+t,b,c,d,e,f,by rw [u,v]; simp [shape,t]; ring⟩

public theorem quadratic_pairing_unique (p : MvPolynomial (Fin 2) ℝ) (E : ℕ × ℕ ≃ ℕ)
    (hp : p.totalDegree ≤ 2)
    (he : ∀ x y : ℕ, eval ![(x : ℝ), (y : ℝ)] p = (E (x,y) : ℝ)) :
    2*p = (X 0 + X 1)^2 + 3*X 0 + X 1 ∨ 2*p = (X 0 + X 1)^2 + X 0 + 3*X 1 := by
  obtain ⟨A,B,C',D,G,F,rfl⟩ := expand p hp
  let z (x y : ℕ) : ℤ := E (x,y)
  let a := z 2 0 - 2*z 1 0 + z 0 0
  let b := z 1 1 - z 1 0 - z 0 1 + z 0 0
  let c := z 0 2 - 2*z 0 1 + z 0 0
  let d := 2*z 1 0 - 2*z 0 0 - a
  let e := 2*z 0 1 - 2*z 0 0 - c
  let f := 2*z 0 0
  simp [shape] at he
  have oo := he 0 0
  have ox := he 1 0
  have oy := he 0 1
  have xx := he 2 0
  have yy := he 0 2
  have xy := he 1 1
  norm_num at oo ox oy xx yy xy
  have ha : (a:ℝ) = 2*A := by unfold a z; push_cast; linarith
  have hb : (b:ℝ) = B := by unfold b z; push_cast; linarith
  have hc : (c:ℝ) = 2*C' := by unfold c z; push_cast; linarith
  have hd : (d:ℝ) = 2*D := by unfold d z; push_cast; linarith
  have hg : (e:ℝ) = 2*G := by unfold e z; push_cast; linarith
  have hf : (f:ℝ) = 2*F := by unfold f z; push_cast; linarith
  have rep (x y : ℕ) : Q a b c d e f x y = 2*E (x,y) := by
    apply Int.cast_injective (α := ℝ)
    unfold Q
    push_cast
    rw [ha,hb,hc,hd,hg,hf,← he]
    ring
  obtain ⟨aa,bb,cc,ff,alt⟩ := classify a b c d e f E rep
  have doubled : 2 * shape A B C' D G F =
      shape a (2*(b:ℝ)) c d e f := by
    rw [ha,hb,hc,hd,hg,hf]
    simp [shape,map_ofNat]
    ring
  rw [doubled,aa,bb,cc,ff]
  rcases alt with ⟨u,v⟩ | ⟨u,v⟩
  · left; rw [u,v]; norm_num [shape,map_ofNat]; ring
  · right; rw [u,v]; norm_num [shape,map_ofNat]; ring

end
end FueterPolyaKO

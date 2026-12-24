import SectionConjecture.LogBound.PathLifts.Lift
import SectionConjecture.LogBound.PathLifts.Odd

/-!
# Nominating a lift above exactly the marked division

Sections 12 and 20. Use the specified torsion basis on
the abelian variety and the odd-order splitting of the translate.
-/

namespace SectionConjecture.LogBound.PathLifts

noncomputable section

open SAV AV Vertical Marking PathCoordinates
variable {k : Type} [Field k] {L : Type} [Field L] [Algebra k L]
  {G : AbVar k} {r h n : ℕ} (V : Family G r)

open AlgebraicGeometry
open scoped ENat
variable {a j m M : ℕ}

/-- A long marking above the selected short data. The base
point and basis on the abelian variety are prescribed. -/
structure Above (B : Marking.Basis h (2 ^ m) (G.Point L))
    (P : G.Point L) {Y : V.B L} (a : Mark h (2 ^ (j + m)) Y) : Prop where
  root : (2 ^ j : ℕ) • V.π L a.root = P
  cycles : ∀ v : Fin h → ℤ,
    (2 ^ j : ℕ) • V.π L (a.basis.map (reduce (2 ^ (j + m)) v)) =
      B.map (reduce (2 ^ m) v)

variable [CharZero k] [CharZero L] [IsAlgClosed L] [Algebra.IsAlgebraic ℚ k]
  (hd : topologicalKrullDim G.sch.left = (a : WithBot ℕ∞))

include hd in
/-- Extend exactly the selected coordinates and point through
the projection and then through any further dyadic level. -/
theorem nominate (j : ℕ) (Y : V.B L) (P : G.Point L)
    (hp : (2 ^ m : ℕ) • P = V.π L Y)
    (B : Marking.Basis (2 * a) (2 ^ m) (G.Point L)) :
    ∃ a : Mark (2 * a) (2 ^ (j + m)) Y, Above V B P a := by
  obtain ⟨X, ⟨hx, hx'⟩, _⟩ := lift V (by positivity) Y P hp
  obtain ⟨C, hc⟩ := lift_basis V (by positivity) B
  let a₀ : Mark (2 * a) (2 ^ m) Y := ⟨X, hx', C⟩
  have hs : Function.Surjective fun x : V.B L => (2 ^ j : ℕ) • x := surj V (by positivity)
  have h₀ : m = 0 → Nonempty (Marking.Basis (2 * a) (2 ^ (j + m)) (V.B L)) := by
    intro _
    obtain ⟨B'⟩ := Marking.Basis.exists_for G L hd (show 0 < 2 ^ (j + m) by positivity)
    obtain ⟨C', _⟩ := lift_basis V (by positivity) B'
    exact ⟨C'⟩
  obtain ⟨b, hr, hb⟩ := longer a₀ hs h₀
  refine ⟨b, ⟨?_, fun v => ?_⟩⟩
  · rw [← map_nsmul, hr]
    exact hx
  · rw [← map_nsmul, hb]
    exact hc _

include hd in
/-- The common root above a translate by T includes the unique
division in its odd torsion group. All lifts through the vector
kernel and the longer marking are taken before the receiver. -/
theorem translated (j : ℕ) (T Y : V.B L) (hm : Odd M) (ht : M • T = 0)
    (P : G.Point L) (hp : (2 ^ m : ℕ) • P = V.π L Y)
    (B : Marking.Basis (2 * a) (2 ^ m) (G.Point L)) :
    ∃ a : Mark (2 * a) (2 ^ (j + m)) (T + Y),
      Above V B (P + V.π L (split M (2 ^ m) T)) a := by
  apply nominate V hd
  rw [smul_add, hp, ← map_nsmul, (split_spec ((Nat.coprime_two_left.mpr hm).pow_left m) ht).1,
    map_add, add_comm]

end
end SectionConjecture.LogBound.PathLifts

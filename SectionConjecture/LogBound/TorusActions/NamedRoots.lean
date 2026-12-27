import SectionConjecture.LogBound.TorusCharts.LevelMarkings
import SectionConjecture.LogBound.TorusActions.Copies

/-!
# The roots of the shared torus entries on a full frame

Trmark 386–404. Take the generator and each power root from a named
section of the tuple. The two readings of the duplicated inputs use
the same projected root, including when several indices name one cover.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TorusActions

open OAI.NumberTheory.Transcendence
open PadicSchanuel.Polylogarithm TorusCharts.LevelMarkings

variable {R J : Type} [CommRing R] {A : J → Type} [∀ j, CommRing (A j)]
    [∀ j, Algebra R (A j)] {x : R →+* ℂ}
    {N : Type} {b l : ℕ} {y : N → ℂˣ}

/-- Root coordinates in the frame algebras, with the same generator
for every entry. -/
structure RootNames (A : J → Type) [∀ j, CommRing (A j)] [∀ j, Algebra R (A j)]
    (x : R →+* ℂ) (y : N → ℂˣ) (b : ℕ) where
  gen : J
  ζ : (A gen)ˣ
  primitive : ∀ s : Sol x (A gen),
    IsPrimitiveRoot (Units.map s.toRingHom.toMonoidHom ζ) (2 ^ b)
  name : N → J
  unit : ∀ i, (A (name i))ˣ
  power : ∀ i (s : Sol x (A (name i))),
    Units.map s.toRingHom.toMonoidHom (unit i) ^ (2 ^ b : ℕ) = y i

namespace RootNames

variable (a : RootNames A x y b) (hl : l ≤ b) (f : Frames A x)

/-- A single long marking before reduction to the chosen band. -/
def long : Endpoint (2 ^ b) y where
  ζ := Units.map (f a.gen).toRingHom.toMonoidHom a.ζ
  primitive := a.primitive _
  r i := Units.map (f (a.name i)).toRingHom.toMonoidHom (a.unit i)
  power i := a.power i _

/-- Reduce both the generator and every named root by the same power. -/
def atLevel : Endpoint (2 ^ l) y where
  ζ := (a.long f).ζ ^ (2 ^ (b - l) : ℕ)
  primitive := by
    have h : (2 : ℕ) ^ b = 2 ^ (b - l) * 2 ^ l := by rw [← pow_add, Nat.sub_add_cancel hl]
    have t := (a.long f).primitive.pow_of_dvd (by positivity : (2 : ℕ) ^ (b - l) ≠ 0)
      (dvd_of_mul_right_eq _ h.symm)
    have hd : (2 : ℕ) ^ b / 2 ^ (b - l) = 2 ^ l := by
      rw [h, Nat.mul_div_cancel_left _ (by positivity)]
    rwa [hd] at t
  r i := (a.long f).r i ^ (2 ^ (b - l) : ℕ)
  power i := by rw [← pow_mul, ← pow_add, Nat.sub_add_cancel hl, (a.long f).power]

variable (S : Shape) {y₀ : S.Q → ℂˣ} {h : ℕ} (e : S.Y ≃ Fin h)
    (q : RootNames A x y₀ b)

/-- The root of the path used for every copy is the power of the
actual entry of the named section. -/
theorem onPath_root (j : Fin h) :
    (Endpoint.onPath S e (q.atLevel hl f)).root j =
      Additive.ofMul (Units.map (f (q.name (S.sel (e.symm j)))).toRingHom.toMonoidHom
        (q.unit (S.sel (e.symm j))) ^ (2 ^ (b - l) : ℕ)) := rfl

/-- The path and duplicate transitions both use the projected
endpoint of the same tuple, so this intermediate choice cancels. -/
theorem through {I D : Type} (E : D ≃ I × S.Pin)
    (u v : Endpoint (2 ^ l) y₀) (z : D → ZMod (2 ^ l)) :
    copies S E (q.atLevel hl f) v (copies S E u (q.atLevel hl f) z) =
      copies S E u v z :=
  factor S E u (q.atLevel hl f) v z

end RootNames
end SectionConjecture.LogBound.TorusActions

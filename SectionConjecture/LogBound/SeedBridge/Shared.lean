import SectionConjecture.LogBound.SeedCategory.NativeSpan
import SectionConjecture.Ported.OAI.SharedWrap

/-!
# Two native systems on the same marked cover

The given realization of the full quotient determines the coordinates
and local lifts of the new system. Its weight and Hodge grades come from
the target, and its realization comes from the three actual maps.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedBridge

open OAI.AlgebraicGeometry.ZilberPink FlagGeneration FlagRealization
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Groups FlagInterpolation
open Period PlaneAnchor Jacobi.PeriodGeneration SeedCategory

variable [Tangent.Current] {S : Hall} {j n : FI}

/-- A good box with realization in the original comparison frame. -/
def NativePanel (V : Panel 2 S n) : Prop :=
  ∃ i, ∃ b : Box (n := n) i V, b.X.Good ∧ DegreeEstimates.Native RealizableData b.X

/-- Two native boxes with precisely the same coordinates, patches and lifts. -/
def NativePair (Y : Panel 2 S j) (A : Panel 2 S n) (w d : n → ℤ) : Prop :=
  ∃ i, ∃ b : Box (n := j) i Y, b.X.Good ∧ DegreeEstimates.Native RealizableData b.X ∧
    ∃ (ω : Form i n) (k : ℕ),
      let z := Box.mk (V := A) (n := n) b.coord w d ω b.c k
      z.X.Good ∧ DegreeEstimates.Native RealizableData z.X

lemma NativePair.left {Y : Panel 2 S j} {A : Panel 2 S n} {w d : n → ℤ}
    (p : NativePair (j := j) (n := n) Y A w d) : NativePanel (n := j) Y := by
  obtain ⟨i, b, hb, pb, _⟩ := p
  exact ⟨i, b, hb, pb⟩

lemma NativePair.right {Y : Panel 2 S j} {A : Panel 2 S n} {w d : n → ℤ}
    (p : NativePair (j := j) (n := n) Y A w d) : NativePanel (n := n) A := by
  obtain ⟨i, b, _, _, ω, k, h⟩ := p
  exact ⟨i, ⟨b.coord, w, d, ω, b.c, k⟩, h⟩

theorem native_pair {i k : FI} {C₀ : Panel 2 S i} {Y : Panel 2 S j}
    {R : Panel 2 S k} {A : Panel 2 S n}
    (m : SpanMaps C₀ Y R A) (hc : Shaped C₀) (hr : Shaped R)
    (h : NativePanel (n := j) Y)
    (ha : A.Sound) (hp : Coefficients.Moderate A.P)
    (four : LevelFour A.toArithmeticSystem) (w d : n → ℤ)
    (W : ∀ s p, (A.fiber s).W p = std (-w) (-p))
    (F : ∀ s, (A.fiber s).F = push (A.P s).val (std d)) :
    NativePair (j := j) (n := n) Y A w d := by
  obtain ⟨a, b, hb, pb⟩ := h
  obtain ⟨ω, l, hg⟩ := Ported.OAI.wrap_shared (m := j) (n := n) b hb A ha hp four w d W F
  let z : Box (n := n) a A := ⟨b.coord, w, d, ω, b.c, l⟩
  exact ⟨a, b, hb, pb, ω, l, hg, native_span (i := i) (j := j) (k := k)
    ⟨a, z.X⟩ hg m hc hr b.weight b.grade b.ω b.bud hb pb⟩

end SectionConjecture.LogBound.SeedBridge

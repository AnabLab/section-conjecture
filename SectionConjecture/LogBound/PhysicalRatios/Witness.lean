import SectionConjecture.LogBound.Coding.ArcTransmission

/-!
# One physical tape with both exact corrections

Pocode 85–193. Retain the polynomials on the ground field, their
quotient series and the three transmission identities when using
the size bounds. The same table will be used at both places.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.Coding.SmallColumns

noncomputable section

open Filter Real Scales PriceBounds JointPlan.Centres FactorialColumns
open OAI.NumberTheory.Transcendence Groups PadicSchanuel Encoding EncodingParameters
open OutputJets Components Polynomials Brackets MovingGates.Radial Arith PeriodBounds
open RegisterMatch MarkedWindows MvPolynomial
open scoped Classical

variable {K F : Type} [Field K] [Field F] [NumberField F] {V : FI}
  {θ : F} {p : Nat.Primes} {R h : ℕ} {ι : F →+* K} {q : Pair V p θ R}
  {b : Polynomials V q.β R} {T W : FI} {d : ℕ} {hR : 1 < R}
  {sel v : Fin h → V.α} {anchor : Fin h} {a : ℕ} {B : Band} {m : ℕ} {c k : ℝ}
  {E : (FixedColumns.equations V T R).α → MvPolynomial V.α K}
  {x : V.α → PowerSeries F}

/-- Explicit witnesses in the scalar arc transmission. -/
structure Table (ι : F →+* K) (q : Pair V p θ R) (b : Polynomials V q.β R)
    (T W : FI) (d : ℕ) (hR : 1 < R) (sel v : Fin h → V.α) (anchor : Fin h)
    (a : ℕ) (B : Band) (m : ℕ) (c k : ℝ)
    (E : (FixedColumns.equations V T R).α → MvPolynomial V.α K)
    (x : V.α → PowerSeries F) where
  tape : PhysicalTape V (parameters V T W hR sel anchor) (Request h d)
  coord : tape.coord = Equiv.refl (output V)
  positive : 0 < multiplier p ⌊ramp B k⌋₊ ^ m
  coprime : p.val.Coprime (multiplier p ⌊ramp B k⌋₊ ^ m)
  price : log (multiplier p ⌊ramp B k⌋₊ ^ m : ℕ) ≤ c * ramp B k
  equation : (FixedColumns.equations V T R).α → MvPolynomial V.α F
  quotient : (FixedColumns.equations V T R).α → PowerSeries F
  descends : ∀ j, map ι (equation j) = E j
  divides : ∀ j, eval₂ PowerSeries.C x (equation j) =
    (PowerSeries.X - PowerSeries.C θ) ^ (2 * R - 1) * quotient j
  shared : ∀ j, Shared ι q b B k R (payload T W d hR sel v anchor (scale a) E j) (tape.shared j)
  first : ∀ j, Transmits B k c (multiplier p ⌊ramp B k⌋₊ ^ m) q.a R R (-1)
    (b.expand (bracket V.α (arc a x j) ⌊ramp B k⌋₊)) (tape.first j)
  second : ∀ j, Transmits B k c (multiplier p ⌊ramp B k⌋₊ ^ m) q.a R R (difference q.fixed)
    (b.expand (bracket V.α (quotient j) ⌊ramp B k⌋₊)) (tape.second j)

theorem Realized.table (H : Realized ι q b T W d hR sel v anchor a B m c k E x) :
    Nonempty (Table ι q b T W d hR sel v anchor a B m c k E x) := by
  obtain ⟨hp, hD, hcost, t, ht, hs, h₁, h₂⟩ := H
  choose g f hg hf h using h₂
  exact ⟨t, ht, hp, hD, hcost, g, f, hg, hf, hs, h₁, h⟩

end
end SectionConjecture.LogBound.Coding.SmallColumns

import SectionConjecture.LogBound.NominatedFrames.View

/-!
# Polynomial readings characterize a nominated presentation

Lemmas 14.1 and 20.2. Use formal polynomials, including on
short rings where a polynomial function can lose coefficients.
-/

namespace SectionConjecture.LogBound.NominatedFrames

noncomputable section
open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds
open Nonstandard Grid ValuedLattice DigitWindows Groups
open scoped Alphabet
open Filter Topology
open Flags DigitBlocks ScalarCopy Ranks Realization

variable {h d : ℕ}

open MarkedWires ShortTranslations
open FlagChanges
open OAI.NumberTheory.Transcendence.PadicSchanuel
variable {K : Region} {Z : Systems} {S : Polylogarithm.Shape} {A L : Type} [AddCommGroup A] [Field L]
    {Y : A} {y : S.Q → Lˣ}

variable {I : Type} (E : Z.duplicate.α ≃ I × S.Pin) (R : Ingress Z K h d)
  (r a b : Chart Z K h S Y y)

open TorusActions MvPolynomial
variable {g : ℕ} (e : S.Y ≃ Fin g)

/-- The unreduced change of frame and the two path formulas.
The torus condition is one equality per polynomial. -/
structure Reads (V : Ingress Z K h d) : Prop where
  raw : Carries (a.raw r) V.allowed R.allowed
  path : ∀ x, write (ZMod (2 ^ K.len)) h d (V.poly x) =
    (r.torus.ratio a.torus).val ^ S.D •
      aeval (r.path.coords a.path)
        (write (ZMod (2 ^ K.len)) h d (R.poly (raw.restrict x)))
  torus : ∀ x i, read S e (part S E (V.coeff x) i) =
    (r.torus.ratio a.torus).val ^ S.D •
      aeval ((Endpoint.onPath S e r.torus).coords (Endpoint.onPath S e a.torus))
        (read S e (part S E (R.coeff (raw.restrict x)) i))

/-- The two polynomial formulas in the chosen frames. -/
theorem readings : Reads E R r a e (view E R r a) where
  raw _ := Iff.rfl
  path x := r.path.polynomial a.path (r.torus.ratio a.torus) S.D (R.poly (pull R r a x))
  torus x i := by
    change read S e (part S E (copies S E r.torus a.torus (R.coeff (pull R r a x))) i) = _
    rw [copies, onParts_apply]
    exact Endpoint.same S e r.torus a.torus _

/-- The two path formulas uniquely determine the entire presentation,
including its domain. -/
theorem determined (V : Ingress Z K h d) (hV : Reads E R r a e V) :
    V = view E R r a := by
  rcases V with ⟨U, P, D, hp⟩
  have hU : U = allowed R r a := AddSubgroup.ext fun x => (hV.raw x).symm
  subst U
  have hP : P = (view E R r a).poly := by
    ext x : 1
    apply PathCoordinates.write_injective
    exact (hV.path x).trans ((readings E R r a e).path x).symm
  have hD : D = (view E R r a).coeff := by
    ext x : 1
    apply parts S E
    intro i
    apply read_injective S e
    exact (hV.torus x i).trans ((readings E R r a e).torus x i).symm
  subst P D
  rfl

end
end SectionConjecture.LogBound.NominatedFrames

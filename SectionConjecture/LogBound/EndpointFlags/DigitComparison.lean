import SectionConjecture.LogBound.EndpointFlags.DigitModes

/-!
# Shared comparison with the measured digit action

Section 21, Lemma 21.5 and the scalar junction in the appendix. The
ordered calculation can start on the digit alphabet with passive moving
labels. The same splitting gives both the matrix identity upstairs and
the endpoint change after restriction to the original register.
-/

set_option autoImplicit false
namespace SectionConjecture.LogBound.EndpointFlags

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
variable {K : Region} {Z : Systems} {S : Polylogarithm.Shape} {A : Type} [AddCommGroup A]
    {Y : A} {y : S.Q → ℂˣ}

open PolyAction PolynomialFrames
variable {I : Type} [Fintype I] [DecidableEq I] {d₀ : ℕ}

open Matrix RegisterMatch JointFlags NominatedFrames TorusCovariance
open scoped Classical
attribute [local instance] TorusCovariance.Run.fin TorusCovariance.Run.dec

open Schanuel

open OAI.Analysis.Fourier

variable {b : RegisterMatch.Layout Z S I d₀} {X : Type} [Fintype X] [DecidableEq X] {D : Type}
    {v : AbsoluteValue ℂ ℝ} {o z : Vertex b.shape (2 ^ K.len)}
    (p : GL b.shape.Wire (Word K) →* Equiv.Perm X)
    (e : X ≃ D × ComplexDigits K.len Z.moving.α × ComplexDigits K.len b.shape.Wire)
    (he : ∀ g x, e (p g x) = ((e x).1, (e x).2.1, ComplexDigits.dual g (e x).2.2))

/-- The measured alphabet with passive coordinates and moving digits
gives the joint-label reading on every ordered product. -/
def Modes.fromDigits (q : Ordered v o z) : Modes (K := K) b Bool (q.products p) :=
  let f := (digitLabels K.len Z.moving.α).toEquiv.prodCongr (digitLabels K.len b.shape.Wire).toEquiv
  Modes.fromAlphabet p (e.trans ((Equiv.refl D).prodCongr f)) (by
    intro g x
    change ((e (p g x)).1, digitLabels K.len Z.moving.α (e (p g x)).2.1,
      digitLabels K.len b.shape.Wire (e (p g x)).2.2) =
      ((e x).1, digitLabels K.len Z.moving.α (e x).2.1,
        TorusCovariance.dual Bool b.shape (2 ^ K.len) g (digitLabels K.len b.shape.Wire (e x).2.2))
    rw [he, digitLabels_dual]) q

include he in
/-- The same permutation which relates the two ordered products
acts on the unrestricted register by the prescribed change of marking. -/
theorem digit_comparison (q : Ordered v o z) (tame : Radicals.Tame (2 ^ K.len) v)
    (start : o.first = o.second) (M : AddAut (Columns Z.moving.α K)) :
    let f := Modes.fromDigits (b := b) p e he q
    let move := f.move M
    let bridge := f.bridge z.first z.second M
    (q.products p).Passive move ∧
    (q.products p).arc * matrix move = matrix bridge * (q.products p).common ∧
    ∀ x, f.read (bridge x) = labels (b.change z.first z.second M) Bool (f.read x) := by
  intro f move bridge
  have pass : (q.products p).Passive move :=
    f.passive ((labels M Bool).prodCongr (Equiv.refl _)) (fun _ => rfl)
  refine ⟨pass, ?_, f.changed z.first z.second M⟩
  have matched := q.identity p tame start
  change (q.products p).arc = label (q.products p).act z.first z.second *
    (q.products p).common at matched
  rw [← pass.2.2.eq, matched, label, ← mul_assoc, ← map_mul]
  rfl

end
end SectionConjecture.LogBound.EndpointFlags

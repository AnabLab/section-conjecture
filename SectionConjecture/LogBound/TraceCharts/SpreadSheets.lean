import SectionConjecture.LogBound.TraceCharts.BlockRooms
import SectionConjecture.LogBound.JointPlan.Centres.SpreadFrames

/-!
# One integral base for all the room sheets

Trmark 189–209. A translated cover need not be integral. Invert on the
original spread precisely the elements that are units on the cover. This
choice precedes all levels and vertices. It permits the same central sheets
to be issued on the integral base and read on the whole translated cover.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open SheetAlgebras

namespace SpreadSheets

variable {B E A : Type} [CommRing B] [CommRing E] [CommRing A]
  (φ : B →+* E)

/-- Every denominator here is already invertible on the whole translated cover. -/
abbrev denominators : Submonoid B := (IsUnit.submonoid E).comap φ.toMonoidHom

/-- One spread for all levels, prior to translation. -/
abbrev Base := Localization (denominators φ)

/-- The base is integral even when the translated cover has several components. -/
theorem domain [IsDomain B] [Nontrivial E] : IsDomain (Base φ) := by
  apply IsLocalization.isDomain_of_le_nonZeroDivisors (Base φ) (M := denominators φ)
  intro x hx
  apply mem_nonZeroDivisors_of_ne_zero
  exact fun h => (show IsUnit (φ x) from hx).ne_zero (by rw [h, map_zero])

/-- Read the localized coefficients on every component. -/
def toCover : Base φ →+* E :=
  IsLocalization.lift (M := denominators φ) (g := φ) fun x => x.property

theorem toCover_base (x : B) : toCover φ (algebraMap B (Base φ) x) = φ x :=
  IsLocalization.lift_eq (g := φ) (M := denominators φ) (fun x => x.property) x

variable {φ} {C : PuncturedLineData A} {c : A} {b : A →+* B}

/-- Each required separation descends to this single base. -/
theorem clear (h : ClearOver C c (φ.comp b)) :
    ClearOver C c ((algebraMap B (Base φ)).comp b) := by
  intro i hi ne
  rw [RingHom.comp_apply, RingHom.comp_apply, ← map_sub]
  have unit : IsUnit (φ (b c - b i)) := by rw [map_sub]; exact h i hi ne
  exact IsLocalization.map_units (Base φ) (⟨_, unit⟩ : denominators φ)

end SpreadSheets

/-- The room and vertex data at one named factor of the issued diagram.
No markings or choices of a geometric point are part of the factor. -/
structure SpreadSheet {B E : Type} [CommRing B] [CommRing E] (φ : B →+* E) where
  A : Type
  [ring : CommRing A]
  C : PuncturedLineData A
  c : A
  G : Type
  [group : Group G]
  F : Torsor C.B G
  e : ℕ+
  room : Room c F e
  b : A →+* B
  sep : ClearOver C c (φ.comp b)

attribute [instance] SpreadSheet.ring SpreadSheet.group

namespace SpreadSheet

open SpreadSheets
variable {B E : Type} [CommRing B] [CommRing E] {φ : B →+* E} (r : SpreadSheet φ)

/-- The finite étale algebra used for computing the issued degree. -/
abbrev issued := Sheet r.room (clear r.sep)

/-- The actual algebra at the translated vertex. -/
abbrev actual := Sheet r.room r.sep

/-- A single complex point of the translated cover witnesses nontriviality
of every issued factor, by fullness of the original room. -/
theorem nonzero (χ : E →+* ℂ) : Nontrivial r.issued := by
  let t := χ.comp (toCover φ)
  let x := (solEquiv r.room (clear r.sep) t).symm
    (r.room.full (t.comp (central r.room (clear r.sep)))).some
  exact x.toRingHom.domain_nontrivial

variable {K : Type} [Field K]

/-- The pointwise base-change input. Both point sets retain the values of
every room function, including factors unused by a particular walk. -/
def Extends (K : Type) [Field K] : Prop :=
  ∀ χ : E →+* K, ∃ q : Sol (χ.comp (toCover φ)) r.issued ≃ Sol χ r.actual,
    ∀ x z, q x (res r.room r.sep z) = x (res r.room (clear r.sep) z)

theorem base : (toCover φ).comp ((algebraMap B (Base φ)).comp r.b) = φ.comp r.b :=
  RingHom.ext fun x => toCover_base φ (r.b x)

end SpreadSheet
end SectionConjecture.LogBound.TraceCharts

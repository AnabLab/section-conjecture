import SectionConjecture.LogBound.MarkedCharts.PassCoeffs
import SectionConjecture.LogBound.GeneratingLine.SourceDisk

/-!
# The affine readings in the chart of the displayed line

Trmark 189–211. The horizontal coefficients use the same lift as
before the pass. Their evaluations agree on every row of the spread.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.RootedSweep

open OAI.AlgebraicGeometry.ZilberPink Transport Tangent
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open MarkedCharts Polynomial

variable {k E T : Type} [Field k] [CharZero k] [IsAlgClosed k] [CommRing E]
    [CommRing T] [IsDomain T] {g : ℕ} {f f' : MvPolynomial (Fin g) k →+* E}
    {A : RationalChart f} {A' : RationalChart f'}
    {p : E[X] →+* T} {q : T →+* E} (D : MovingChart A p q) (D' : MovingChart A' p q)
    {σ : k →+* ℂ} {w w' : E →+* ℂ}
    {hw : ∀ i : k, w (f (MvPolynomial.C i)) = σ i}
    {hw' : ∀ i : k, w' (f' (MvPolynomial.C i)) = σ i}

local notation "J₀" => D.orderedHall σ w hw
local notation "J₁" => D'.orderedHall σ w' hw'

theorem reads_on_pass (φ : Hom J₁ J₀) (h : D'.incl.comp φ.ψ = D.incl)
    (u : E →+* ℂ) {O : VariationTuple} {b : TupleIndex O → (J₀).A}
    (read :
      letI : Algebra A.R[X] (J₀).A := D.param
      ReadsTuple (J := J₀) O b (u.comp A.incl)) :
    letI : Algebra A'.R[X] (J₁).A := D'.param
    ReadsTuple (J := J₁) O (φ.ψ ∘ b) (u.comp A'.incl) := by
  obtain ⟨a, m, ha, hb, hm⟩ := read
  let c := D.passCoeff D' φ.ψ
  have same (x : A.R) : u (A'.incl (c x)) = u (A.incl x) :=
    congrArg u (D.passCoeff_incl D' φ.ψ h x)
  refine ⟨fun j i => c (a j i), fun j i => c (m j i), ?_,
    fun j i => (same _).trans (hb j i), fun j i => (same _).trans (hm j i)⟩
  intro j i
  refine (congrArg φ.ψ (ha j i)).trans ((D.passCoeff_poly D' φ.ψ h _).trans ?_)
  simp only [Polynomial.map_add, Polynomial.map_mul, map_X, map_C]
  rfl

end SectionConjecture.LogBound.SeedEstimates.RootedSweep

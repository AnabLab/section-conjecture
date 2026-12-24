import SectionConjecture.LogBound.EndpointFlags.Read

/-!
# All fibres of the actual joint reading have the same size

Section 21 (`lem:permfix`), the additional inert coordinates in
[S, cloud-templates]. Restrict characters on the two ambient
strings to the original register. A choice of representatives
only gives a bijection of sets. No splitting of groups is needed.
-/

namespace SectionConjecture.LogBound.TapCoordinates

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

open EndpointFlags
variable {b : RegisterMatch.Layout Z S I d₀} {J : Type}
    {t : Run b.shape (2 ^ K.len)} (e : Modes (K := K) b J t)


/-- Reading is additive on the two ambient label strings,
before reintroducing the earlier modes. -/
def projection (b : RegisterMatch.Layout Z S I d₀) (J : Type) (K : Region) :
    Ambient b J K →+ Labels (Register Z K) J :=
  AddMonoidHom.mk' (fun x => b.read x.1 x.2) (by
    intro x y
    funext j
    refine AddChar.ext _ _ fun u => ?_
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Layout.applied, AddChar.add_apply]
    ac_rfl)

/-- Every character tuple occurs in the ambient modes. -/
theorem full (b : RegisterMatch.Layout Z S I d₀) (J : Type) (K : Region) :
    Function.Surjective (projection b J K) := by
  intro x
  obtain ⟨u, v, h⟩ := b.onto x
  exact ⟨(u,v), h⟩

/-- The two unused registers are the original Taylor label
and the kernel of restriction on the two ambient strings. -/
def fibres : t.labels ≃ Labels (Register Z K) J ×
    (e.base × (projection b J K).ker) :=
  let f := projection b J K
  let q := (AddSubgroup.addGroupEquivQuotientProdAddSubgroup (s := f.ker)).trans
    ((QuotientAddGroup.quotientKerEquivOfSurjective f (full b J K)).toEquiv.prodCongr
      (Equiv.refl _))
  e.split.trans (((Equiv.refl _).prodCongr q).trans ((Equiv.prodAssoc _ _ _).symm.trans
    (((Equiv.prodComm _ _).prodCongr (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _))))

/-- These are exactly the labels read by the endpoint flags. -/
theorem first (x : t.labels) : (fibres e x).1 = e.read x := rfl

end
end SectionConjecture.LogBound.TapCoordinates

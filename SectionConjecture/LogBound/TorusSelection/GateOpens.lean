import SectionConjecture.LogBound.TraceCharts.ReadBoth
import SectionConjecture.LogBound.PeriodBoxes.DivisorMetric
import SectionConjecture.LogBound.TraceCharts.GrowthCover
import SectionConjecture.LogBound.MarkedCentres.Constants
import SectionConjecture.LogBound.TorusSelection.GateTasks

/-!
# The field and working opens of the marked lists

Trmean 126–133 and 190–268, trperiod 981–1013 and addendum §23.8.
Enlarge the coefficient field before the model. Keep each working
box on the common perturbation chart, with its own period region.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusSelection

noncomputable section

open SAV IntermediateField Filter Topology
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV Marking AffinePackets Fibres SmallDivision
open Counterexample.Coordinates.Prepared

attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Algebra.IsAlgebraic ℚ k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {l : o.Charts f.π.toProjector}

open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open Counterexample.Original.Charts
open AV.Local Vertical.Coefficients RowAssembly
open Counterexample Counterexample.Coordinates
open MarkedSelection TorusCharts MarkedTransfer Vertical Division

namespace Coverage

open TorusLevels OAI.NumberTheory.Transcendence.Groups
open scoped Classical

variable {e : Setup l}

variable {a : StageAt e} {u : RegisterAt a}
variable [NumberField f.π.F] [Algebra f.π.F ℂ]

open PeriodBoxes

variable {z : LocalAt u}

/-- Field tests and local neighbourhoods may be specified in advance.
The complex cut is fixed before the arbitrary working boxes. -/
structure Requirements (z : LocalAt u) where
  K : IntermediateField ℚ k
  finite : FiniteDimensional ℚ K
  E₀ : IntermediateField f.π.F ℂ_[p]
  prior : FiniteDimensional f.π.F E₀
  ι : Type
  fin : Fintype ι
  origin : PeriodBoxes.Origin f.π.A f.π.a
  cuts : ι → Cut f.π.A
  positive : 0 < f.π.a
  near : ∀ D : z.s.Ring c, ℕ → Set (D.S → ℂ_[p])
  mem : ∀ D j, near D j ∈ 𝓝 (D.localPoint : D.S → ℂ_[p])

attribute [local instance] Requirements.fin

namespace Requirements

variable (T : Requirements z)

/-- The common perturbation and cuts used for every period reading. -/
abbrev div := Cut.divisors T.origin T.cuts T.positive

/-- Retain the tests on the actual opens and the given rational list. -/
def Holds (q : WorkingAt z) : Prop :=
  T.E₀ ≤ q.E ∧ Contains q.E T.K ∧
    ∀ j, (OrdinaryLevels.refineOpens q.Xp q.Hl (q.U₀ j)).W ⊆
      (T.near q.D j ∩ q.Xp.guard q.D) ∩ MarkedJets.domain q.Hl ∧
      (q.w j).U ⊆ TraceRows.good T.div.M

/-- The region comes from the period coordinates of that same box. -/
def region (q : WorkingAt z) (j : ℕ) : TraceRows.Region f.π.a :=
  (T.div.sections (q.w j).w.c).region

omit [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k] [NumberField f.π.F] in
/-- No choice of model or working boxes enters the field enlargement. -/
theorem opens {P : WorkingAt z → Prop} (h : ∀ q, T.Holds q → P q) : Opens z P := by
  intro Xp
  let := T.finite
  let := T.prior
  obtain ⟨E₁, h₁, he, hK⟩ := MarkedCentres.include_field T.K T.E₀
  refine ⟨E₁, h₁, ?_⟩
  intro D E t hf le ready inc Hl L hc
  refine ⟨fun j => ⟨T.near D j, T.mem D j, TraceRows.good T.div.M, T.div.working⟩, ?_⟩
  intro _ w hs
  apply h
  exact ⟨he.trans le, fun a ha => le (hK a ha), fun j => ⟨Set.Subset.rfl, (w j).inside⟩⟩

end Requirements

namespace Certificates

variable (K : Certificates e)

omit [IsAlgClosed k] in
/-- Package the field and cut data once per local site. Only their
consequences on the supplied model enter the next certificate. -/
theorem opens_of_requirements
    (choose : ∀ {a : StageAt e} {u : RegisterAt a} (z : LocalAt u), K.site z →
      ∃ T : Requirements z, ∀ q, T.Holds q → K.model q) :
    K.opensTask := by
  intro a u z hz
  obtain ⟨T, hT⟩ := choose z hz
  exact T.opens hT

end Certificates

open TraceCharts Projection.Geometry AlgebraicGeometry

namespace Requirements

/-- Prepend one cut, retaining the old family and the perturbation chart. -/
def prependCut (T : Requirements z) (V : Cut f.π.A) : Requirements z where
  K := T.K
  finite := T.finite
  E₀ := T.E₀
  prior := T.prior
  ι := Option T.ι
  fin := inferInstance
  origin := T.origin
  cuts := fun i => i.elim V T.cuts
  positive := T.positive
  near := T.near
  mem := T.mem

omit [IsAlgClosed k] [NumberField f.π.F] in
/-- The target cut is selected before any box. The original reading
cuts remain at their old indices under some. Every complex working
box avoids all these divisors together. -/
theorem opens_target (T : Requirements z) (d : l.T.R) (hd : l.T.origin d ≠ 0)
    {P : WorkingAt z → Prop} (h : ∀ V : Cut f.π.A,
      (targetCart f.π.toProjector).hom ⁻¹ᵁ V.locus ≤ (principalEmb l.T d).opensRange →
      ∀ q, (T.prependCut V).Holds q → P q) : Opens z P := by
  obtain ⟨V, hV⟩ := exists_target_principal f.π.toProjector l.T d hd
  exact (T.prependCut V).opens (h V (hV V le_rfl))

end Requirements

open TraceCharts InverseChart LocalSplitting.Receiver Pullback Vertical.Family

attribute [local instance] PairPatch.ring PairPatch.alg

namespace Requirements

variable (T : Requirements z) (D₀ : Perturbation f.π.toProjector)
  (ν : InverseChart.Parameters l.T.origin (fun y : e.Y => y.val))
  {den : l.T.R} (hd : l.T.origin den ≠ 0)
  (B : PairPatch l.T den ((fun y : e.Y => y.val) ∘ ν.index) ν.coord)
  (v₀ : D₀.W.R →ₐ[k] B.A)
  (hpoint : (target f.π.toProjector).map v₀ (chartPoint D₀.W) =
    (target f.π.toProjector).map B.right (chartPoint l.T))
  (H₀ : B.RightData) (e₀ : ν.J ≃ Fin f.π.a)
  (he : ∀ i, H₀.args (.inr i) = v₀ (D₀.params (e₀ i)))
  (E₀ : Type) [CommRing E₀] [Algebra (Localization.Away den) E₀]
  [Algebra.Etale (Localization.Away den) E₀]

include he hpoint hd in
omit [IsAlgClosed k] [NumberField f.π.F] in
/-- Impose the principal target and the two readings together. Each
working box uses its actual coordinates on one common chart. -/
theorem opens_readable :
    Opens z (fun q => ∃ U V : Cut f.π.A,
      let A := (({ T with origin := D₀.q } : Requirements z).prependCut U).prependCut V
      (targetCart f.π.toProjector).hom ⁻¹ᵁ V.locus ≤ (principalEmb l.T den).opensRange ∧
      A.Holds q ∧
      ∀ (j : ℕ) (p₀ : Nat.Primes) (c N : ℕ) (P b t : ℝ), 0 < b → 0 < t →
        ∀ᶠ κ : ℝ in atTop,
          D₀.ReadsBoth l.T ν B H₀ e₀ E₀ A.cuts A.positive (q.w j).w.c p₀ c N P b t κ) := by
  obtain ⟨U, hU⟩ := D₀.reads_both l.T ν e.gen B v₀ hpoint H₀ e₀ he E₀
  let S := ({ T with origin := D₀.q } : Requirements z).prependCut U
  apply S.opens_target den hd
  intro V hV q h
  let A := S.prependCut V
  exact ⟨U, V, hV, h, fun j =>
    hU A.cuts (some none) le_rfl A.positive (q.w j).w.c⟩

end Requirements

end Coverage
end
end SectionConjecture.LogBound.TorusSelection

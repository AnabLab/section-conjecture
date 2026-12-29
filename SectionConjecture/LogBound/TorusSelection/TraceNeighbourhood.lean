import SectionConjecture.LogBound.TorusSelection.ModelSite
import SectionConjecture.LogBound.MarkedSelection.AcceptedCompact

/-!
# Compact control at every working open

Choose the neighbourhood of the origin for the actual pair patch together
with the reading and target cuts. Intersect it with the complex condition
before the working family is chosen. The trace needs the compact estimate
at every index, including the first ones.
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

open TorusExpansion TorusSamples PeriodBoxes
open TraceCharts Projection.Geometry AlgebraicGeometry
open InverseChart LocalSplitting.Receiver Pullback Vertical.Family

attribute [local instance] PairPatch.ring PairPatch.alg Requirements.fin

omit [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k] [NumberField f.π.F] in
/-- Impose an additional neighbourhood at every index of the family. -/
theorem Requirements.opens_within {z : LocalAt u} (T : Requirements z)
    {V : Set ((model f.π.A).pt (base f.π.F ℂ))} (hV : V ∈ 𝓝 0)
    {P : WorkingAt z → Prop}
    (h : ∀ q, T.Holds q → (∀ j, (q.w j).U ⊆ V) → P q) : Opens z P := by
  intro Xp
  let := T.finite
  let := T.prior
  obtain ⟨E₁, h₁, he, hK⟩ := MarkedCentres.include_field T.K T.E₀
  refine ⟨E₁, h₁, ?_⟩
  intro D E t hf le ready inc Hl L hc
  refine ⟨fun j => ⟨T.near D j, T.mem D j, TraceRows.good T.div.M ∩ V,
    inter_mem T.div.working hV⟩, ?_⟩
  intro _ w hs
  apply h
  · exact ⟨he.trans le, fun a ha => le (hK a ha), fun j =>
      ⟨Set.Subset.rfl, fun _ hx => ((w j).inside hx).1⟩⟩
  · exact fun j _ hx => ((w j).inside hx).2

variable {nᵣ Nᵣ : ℕ} {Vᵣ : Universal (Projection.Geometry.target f.π.toProjector) nᵣ}
  {Uᵣ : ScalarOpen Vᵣ.family}
  {Kᵣ Lᵣ : Type} [Field Kᵣ] [Field Lᵣ] [Algebra (MvPolynomial (Fin nᵣ) Uᵣ.C.R) Kᵣ]
  [Algebra Kᵣ Lᵣ] {Bᵣ : TorusCharts.Centre Uᵣ Nᵣ Kᵣ Lᵣ}
  {ϑ : Type} {Jᵣ Iᵣ Hᵣ : ϑ → Type} {Dᵣ : ∀ t, Bᵣ.Paths (Jᵣ t) (Iᵣ t) (Hᵣ t)}
  {σᵣ : k →+* ℂ} {sᵣ : Vᵣ.family.Normalized l.T} {ιᵣ : Type} {zᵣ : ιᵣ → l.T.R}
  {Λ : Type}
  {r : (Centre.Paths.jointPaths Dᵣ).OnCover sᵣ zᵣ σᵣ} {C : ArcChart l (fun g : e.Y => g.val)}
  {Ls : SeedLines r} {F : Ls.Frames Λ} {Menus : SeedMenus (e := e) r} {C₀ : ℕ}
  {z : LocalAt u}

namespace SeedSite

variable (s : SeedSite r C Ls F Menus C₀ z)

local notation "compact₀" =>
  compact_accepted (l := l) (f := f) s.patch.left s.patch.right s.patch.plus.toRingHom
    (r.P.Cover Bᵣ.ring) s.patch.atOrigin s.patch.pointL s.patch.pointR s.imm

/-- The neighbourhood giving the compact set for the common lifts. -/
def traceNeighbourhood : Set ((model f.π.A).pt (base f.π.F ℂ)) :=
  (compact₀).choose_spec.2.choose

omit [NumberField f.π.F] in
theorem traceNeighbourhood_mem : s.traceNeighbourhood ∈ 𝓝 0 :=
  (compact₀).choose_spec.2.choose_spec.1

end SeedSite

variable [Finite ϑ]

/-- The zeroth open and each later one use the same requirement. -/
def ModelCert.CompactAt {q : WorkingAt z} (m : ModelCert r C Ls F Menus C₀ q) : Prop :=
  ∀ j, (q.w j).U ⊆ m.site.traceNeighbourhood

set_option maxHeartbeats 400000 in
omit [NumberField f.π.F] in
/-- Choose the compact neighbourhood on the seed site before the model.
The original two cuts and both readings refer to that very site. -/
theorem SeedSite.opens_compact (s : SeedSite r C Ls F Menus C₀ z) :
    Opens z (fun q => ∃ m : ModelCert r C Ls F Menus C₀ q, m.site = s ∧ m.CompactAt) := by
  have := r.P.etale Bᵣ.ring
  obtain ⟨U, hU⟩ := s.Dp.reads_both l.T s.S.b e.gen s.patch s.pv s.hvp s.right s.pe
    s.hargs (r.P.Cover Bᵣ.ring)
  obtain ⟨V, hV⟩ := exists_target_principal f.π.toProjector l.T r.P.d r.P.regular
  let A := (s.requirements.prependCut U).prependCut V
  apply A.opens_within s.traceNeighbourhood_mem
  intro q holds small
  exact ⟨⟨s, U, V, hV V le_rfl, holds, fun j =>
    hU A.cuts (some none) le_rfl A.positive (q.w j).w.c⟩, rfl, small⟩

end Coverage
end
end SectionConjecture.LogBound.TorusSelection

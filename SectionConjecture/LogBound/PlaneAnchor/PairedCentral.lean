import SectionConjecture.LogBound.PlaneAnchor.ExteriorPath
import SectionConjecture.LogBound.PlaneAnchor.PairedExterior
import SectionConjecture.LogBound.PlaneAnchor.PairedLabelledTests
import SectionConjecture.LogBound.PlaneAnchor.PairedPaths
import SectionConjecture.LogBound.PlaneAnchor.PlacedDisks

/-!
# Subdivide a path through the two central slices

For trperiod, Lemma `lem:gen`, C2.12–15. The two lifts of the
same projective path give a common affine path and individual
realizations on the marked exteriors.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source

open AlgebraicGeometry CategoryTheory Filter Topology Metric Set Smoothing PlaneEquation
open OAI.NumberTheory.Transcendence Analytic Betti Geo PeriodBounds MarkedSystems GeometricFamilies
open OAI.AlgebraicGeometry.ZilberPink Jacobi Tangent
open Cell

variable [Current] {H J : Hall} {s₀ : H.Mark} {S : PlaneSpread H.A (H.loc s₀).toRingHom}
    {d : ℕ} {W : S.Source d} {r : W.Restriction J}
    {ι : Type} [Fintype ι] {y : ι → J.A} {b : Terms d → J.A}
    {q : SFT.Cart (Sp.map r.p.ψ) r.I.Z (model W.a).sft} {L : PencilFamily y b q}
    [DecidableEq S.o] [DecidableEq S.a] {B : Type} [Fintype B] [DecidableEq B]
    {m : Marking L.P.star.U.H (Rows S B) (single (model L.coeffsAt).sft) 1}
    {lat : m.Lattice} {u : L.Adjoints W.hd m}

local notation "G" => ((S.o ⊕ S.a) ⊕ Unit)
local notation "par" => ((ι → ℂ) × (Terms d → ℂ) × ℂ)

variable [TopologicalSpace (Option ((S.o ⊕ S.a) ⊕ Unit))]
    [DiscreteTopology (Option ((S.o ⊕ S.a) ⊕ Unit))]

variable {s : J.Mark} {g : Terms d → ℂ} {e : (ι → ℂ) → J.Pt}
    {mark ref : ((ι → ℂ) × (Terms d → ℂ) × ℂ) → ℂ → L.P.star.U.H.Mark}

local notation "p" => (J.loc s ∘ y)

open Node.NeckBlocks Smoothing.Exterior
open scoped unitInterval

local notation "eqn" => analyticPencil (fun t => Sol.toRingHom (e t)) (r.p.ψ ∘ W.a) b
local notation "fam" => localForm (fun t => Sol.toRingHom (e t)) (r.p.ψ ∘ W.a) b
local notation "pt" => J.seat (J.loc s)

namespace PairedExterior

variable (F : PairedExterior r L m lat u s g e mark ref)

/-- A central slice and the two normalized exteriors included in it. -/
structure Centered {k : Terms d → ℂ} {μ : par → ℂ → L.P.star.U.H.Mark}
    {win : Node.Chart.SeamWindow eqn (fun i : Option G => (F.axes.chart i).chart k) p k}
    {D : Node.CutReading eqn (fun i : Option G => (F.axes.chart i).chart k) p k F.N
      win F.reading_radius (fun _ => F.radius) (fun _ => F.radius) F.cuts.c}
    (M : MarkedExterior L.P (r.p.ψ ∘ W.a) b L.coeffsAt e D μ) where
  i : C(r.I.Z.pt pt, total win.U fam)
  Z : M.T.Slice ⟨(p, k, 0), mem_of_mem_nhds M.nh⟩ i
  image : ∀ z, (i z).val = ((p, k, 0), r.planeView (J.loc s) z)
  E : F.domains.Exteriors F.radius Z.old M.T.label

set_option maxHeartbeats 400000 in
/-- Place the original central fibre on the chosen marked product. -/
theorem centered [T2Space (r.I.Z.pt pt)]
    (hq : q.hom = r.z.hom ≫ W.m.hom.hom)
    {k : Terms d → ℂ} {μ : par → ℂ → L.P.star.U.H.Mark}
    {win : Node.Chart.SeamWindow eqn (fun i : Option G => (F.axes.chart i).chart k) p k}
    {D : Node.CutReading eqn (fun i : Option G => (F.axes.chart i).chart k) p k F.N
      win F.reading_radius (fun _ => F.radius) (fun _ => F.radius) F.cuts.c}
    (M : MarkedExterior L.P (r.p.ψ ∘ W.a) b L.coeffsAt e D μ)
    (read : ∀ z ∈ closedBall (0 : ℂ) F.radius, F.domains.Reads k z) :
    Nonempty (F.Centered M) := by
  letI := isCompact_iff_compactSpace.mp M.compact
  obtain ⟨i, Z, image, -, ⟨E⟩⟩ := F.domains.placed_disks L M.T hq (congrArg Sol.toRingHom F.base)
    (mem_of_mem_nhds M.nh) F.paths.positive read
  exact ⟨⟨i, Z, image, E⟩⟩

variable (A : F.Centered F.moving) (A₀ : F.Centered F.reference)

local notation "family" => (fun t => Sol.toRingHom (e t))
local notation "leg" => AxisDomains.NormalizedPaths.legEnd S

set_option maxHeartbeats 400000 in
/-- Subdivide a prescribed component loop once and use its closed lifts in both products. -/
theorem component_tests (j : B) :
    ∃ D : Arc.Subdivision eqn F.N p g,
      (∀ᶠ v in 𝓝 (Subtype.mk (p, g, (0 : ℂ)) (mem_of_mem_nhds F.moving.nh) : ↥F.moving.V), F.moving.T.ClosedTest F.N D.paired.block v
        (A.E.curve.comp (F.paths.component j).toContinuousMap)) ∧
      (∀ᶠ v in 𝓝 (Subtype.mk (p, 0, (0 : ℂ)) (mem_of_mem_nhds F.reference.nh) : ↥F.reference.V), F.reference.T.ClosedTest F.N D.paired.referenceBlock v
        (A₀.E.curve.comp (F.paths.component j).toContinuousMap)) := by
  let α := (F.paths.component j).toContinuousMap
  let γ : C(I, r.I.Z.pt pt) := ⟨fun t => (r.I.c ≫ r.I.π).an pt (α t).val,
    ((r.I.c ≫ r.I.π).an pt).continuous.comp (continuous_subtype_val.comp α.continuous)⟩
  have he := congrArg Sol.toRingHom F.base
  have aff := F.paths.component_inChart j
  obtain ⟨mem, reg, central⟩ := exterior_path (D := F.axes) A.Z A.image he γ (A.E.curve.comp α)
    (fun t => A.E.curve_eq _) aff
  obtain ⟨-, -, central₀⟩ := exterior_path (D := F.axes) A₀.Z A₀.image he γ (A₀.E.curve.comp α)
    (fun t => A₀.E.curve_eq _) aff
  have closed : α 0 = α 1 := (F.paths.component j).source.trans (F.paths.component j).target.symm
  have project : γ 0 = γ 1 :=
    congrArg (fun z => (r.I.c ≫ r.I.π).an pt (Subtype.val z)) closed
  exact paired_closed_tests (b := b) F.moving.T F.reference.T
    F.moving.C₀.embed F.moving.C₀.base F.reference.C₀.embed F.reference.C₀.base
    (mem_of_mem_nhds F.moving.nh) (mem_of_mem_nhds F.reference.nh)
    (ordered_nodal r family p) F.hol F.analytic F.face ((r.planeView (J.loc s)).comp γ)
    (A.E.curve.comp α) (A₀.E.curve.comp α) mem aff reg central central₀
    (congrArg (r.planeView (J.loc s)) project) (congrArg A.E.curve closed)
    (congrArg A₀.E.curve closed)

set_option maxHeartbeats 400000 in
/-- Read the same directed curve leg in both central products. -/
theorem curve_tests [T2Space (r.I.Z.pt pt)] (j : G) :
    ∃ D : Arc.Subdivision eqn F.N p g,
      (∀ᶠ v in 𝓝 (Subtype.mk (p, g, (0 : ℂ)) (mem_of_mem_nhds F.moving.nh) : ↥F.moving.V), F.moving.T.LegTest F.N D.paired.block v
        (A.E.curve.comp (F.paths.curveArc j (leg j)))) ∧
      (∀ᶠ v in 𝓝 (Subtype.mk (p, 0, (0 : ℂ)) (mem_of_mem_nhds F.reference.nh) : ↥F.reference.V), F.reference.T.LegTest F.N D.paired.referenceBlock v
        (A₀.E.curve.comp (F.paths.curveArc j (leg j)))) := by
  let α := F.paths.curveArc j (leg j)
  let γ : C(I, r.I.Z.pt pt) := ⟨fun t => (r.I.c ≫ r.I.π).an pt (α t).val,
    ((r.I.c ≫ r.I.π).an pt).continuous.comp (continuous_subtype_val.comp α.continuous)⟩
  have he := congrArg Sol.toRingHom F.base
  have aff := F.paths.curveArc_inChart j (leg j)
  obtain ⟨mem, reg, central⟩ := exterior_path (D := F.axes) A.Z A.image he γ (A.E.curve.comp α)
    (fun t => A.E.curve_eq _) aff
  obtain ⟨-, -, central₀⟩ := exterior_path (D := F.axes) A₀.Z A₀.image he γ (A₀.E.curve.comp α)
    (fun t => A₀.E.curve_eq _) aff
  letI := isCompact_iff_compactSpace.mp F.moving.compact
  letI := isCompact_iff_compactSpace.mp F.reference.compact
  obtain ⟨src, dst⟩ := F.paths.curveArc_labels A.Z A.image A.E F.moving_reads j
  obtain ⟨src₀, dst₀⟩ := F.paths.curveArc_labels A₀.Z A₀.image A₀.E F.reference_reads j
  exact paired_leg_tests F.cuts F.moving.T F.reference.T
    F.moving.C₀.embed F.moving.C₀.base F.reference.C₀.embed F.reference.C₀.base
    (mem_of_mem_nhds F.moving.nh) (mem_of_mem_nhds F.reference.nh)
    (ordered_nodal r family p) F.hol F.analytic F.face ((r.planeView (J.loc s)).comp γ)
    (A.E.curve.comp α) (A₀.E.curve.comp α) mem aff reg central central₀
    (some j, true) (if pencilSigns S j = 1 then (none, true) else (some j, false))
    src dst src₀ dst₀

set_option maxHeartbeats 400000 in
/-- Use the two lower rims for the return on the joining line. -/
theorem line_tests (j : G) (hj : pencilSigns S j = 1) :
    ∃ D : Arc.Subdivision eqn F.N p g,
      (∀ᶠ v in 𝓝 (Subtype.mk (p, g, (0 : ℂ)) (mem_of_mem_nhds F.moving.nh) : ↥F.moving.V), F.moving.T.LegTest F.N D.paired.block v
        (A.E.line.comp (F.paths.lineArc ⟨j, hj⟩))) ∧
      (∀ᶠ v in 𝓝 (Subtype.mk (p, 0, (0 : ℂ)) (mem_of_mem_nhds F.reference.nh) : ↥F.reference.V), F.reference.T.LegTest F.N D.paired.referenceBlock v
        (A₀.E.line.comp (F.paths.lineArc ⟨j, hj⟩))) := by
  let α := F.paths.lineArc ⟨j, hj⟩
  let γ : C(I, r.I.Z.pt pt) := ⟨fun t => (r.I.l ≫ r.I.π).an pt (α t).val,
    ((r.I.l ≫ r.I.π).an pt).continuous.comp (continuous_subtype_val.comp α.continuous)⟩
  have he := congrArg Sol.toRingHom F.base
  have aff := F.paths.lineArc_inChart ⟨j, hj⟩
  obtain ⟨mem, reg, central⟩ := exterior_path (D := F.axes) A.Z A.image he γ (A.E.line.comp α)
    (fun t => A.E.line_eq _) aff
  obtain ⟨-, -, central₀⟩ := exterior_path (D := F.axes) A₀.Z A₀.image he γ (A₀.E.line.comp α)
    (fun t => A₀.E.line_eq _) aff
  obtain ⟨src, dst⟩ := F.paths.lineArc_labels A.Z A.E ⟨j, hj⟩
  obtain ⟨src₀, dst₀⟩ := F.paths.lineArc_labels A₀.Z A₀.E ⟨j, hj⟩
  exact paired_leg_tests F.cuts F.moving.T F.reference.T
    F.moving.C₀.embed F.moving.C₀.base F.reference.C₀.embed F.reference.C₀.base
    (mem_of_mem_nhds F.moving.nh) (mem_of_mem_nhds F.reference.nh)
    (ordered_nodal r family p) F.hol F.analytic F.face ((r.planeView (J.loc s)).comp γ)
    (A.E.line.comp α) (A₀.E.line.comp α) mem aff reg central central₀
    (none, false) (some j, false) src dst src₀ dst₀

end PairedExterior
end SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source

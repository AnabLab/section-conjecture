import SectionConjecture.LogBound.PlaneAnchor.BranchDomains
import SectionConjecture.LogBound.PlaneAnchor.ComponentEnds
import SectionConjecture.LogBound.PlaneAnchor.PencilTotal

/-!
# Projective readings on the two normalization components

For trperiod, Lemma `lem:gen`, C2.12–16, fix the two families of branch
parameters before specifying a point of the coefficient face. Their
values at all points of the small closed disks, including the rims,
are read in the given projective chart, with the tree branch included.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source

open AlgebraicGeometry CategoryTheory Filter Topology Metric Set Smoothing PlaneEquation
open OAI.NumberTheory.Transcendence Analytic PeriodBounds MarkedSystems

variable {H J : Hall} {s₀ : H.Mark} {S : PlaneSpread H.A (H.loc s₀).toRingHom}
    {d : ℕ} {W : S.Source d} (r : W.Restriction J) (x : J.Pt)
    {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {e : B → J.A →+* ℂ} {p : B} {b : Terms d → J.A}

local notation "G" => ((S.o ⊕ S.a) ⊕ Unit)
local notation "pt" => J.seat x

/-- All points of the joining line above nodes, including the preimage of P. -/
def lineEnds : Set (r.I.J.pt pt) :=
  (r.I.l ≫ r.I.π).an pt ⁻¹' range (r.I.i.an pt)

variable {r x} (D : FamilyAxes r x e p b)

/-- Parameters on the punctures of both components, in the labelled order. -/
structure AxisDomains where
  curve : (Option G ⊕ {i // pencilSigns S i ≠ 1}) ≃ ↥(branchEnds r x)
  line : Option {i // pencilSigns S i = 1} ≃ ↥(lineEnds r x)
  c : ∀ j : branchEnds r x, BranchParam j.val
  k : ∀ j : lineEnds r x, BranchParam j.val
  upper : ∀ i, (curve (.inl i)).val = upperEnd r x i ∧
    (c (curve (.inl i))).map = (D.high i).map
  lower : ∀ i, (curve (.inr i)).val = selfEnd r x i ∧
    (c (curve (.inr i))).map = (D.self i).lower.map
  attach : ∀ i, (line i).val = lineEnd r x i ∧ (k (line i)).map = (D.line i).lower.map

/-- Fix one numbering and both families of parameters at once. -/
theorem axis_domains : Nonempty (AxisDomains D) := by
  obtain ⟨a, l, c, k, u, v, w⟩ := D.branch_domains
  exact ⟨⟨a, l, c, k, u, v, w⟩⟩

namespace AxisDomains

variable {D} (A : AxisDomains D) (g : Terms d → ℂ)

local notation "view" => r.planeView x

/-- The axis descriptions on every label at one scalar parameter. -/
structure Reads (z : ℂ) : Prop where
  high : ∀ i : Option G,
    PSpace.Rep (view ((r.I.c ≫ r.I.π).an pt ((A.c (A.curve (.inl i))).map z)))
      (triple false (((D.chart i).chart g).xy ((p, g, 0), 0, z)))
  self : ∀ i : {i // pencilSigns S i ≠ 1},
    PSpace.Rep (view ((r.I.c ≫ r.I.π).an pt ((A.c (A.curve (.inr i))).map z)))
      (triple false (((D.chart (some i.val)).chart g).xy ((p, g, 0), z, 0)))
  line : ∀ i : Option {i // pencilSigns S i = 1},
    PSpace.Rep (view ((r.I.l ≫ r.I.π).an pt ((A.k (A.line i)).map z)))
      (triple false (((D.chart (i.map Subtype.val)).chart g).xy ((p, g, 0), z, 0)))

/-- Intersecting the conclusion for two values of g lets one use the same
radius and the same component paths for both exterior products. -/
theorem reads : ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ z ∈ closedBall (0 : ℂ) u, A.Reads g z := by
  have ev : ∀ᶠ z in 𝓝 (0 : ℂ), A.Reads g z := by
    filter_upwards [eventually_all.mpr (fun i => D.upper i g),
      eventually_all.mpr (fun i => D.low_curve i g),
      eventually_all.mpr (fun i => D.low_line i g)] with z high low line
    constructor
    · intro i
      rw [(A.upper i).2, SFT.comp_an]
      exact high i
    · intro i
      rw [(A.lower i).2, SFT.comp_an]
      exact low i
    · intro i
      rw [(A.attach i).2, SFT.comp_an]
      exact line i
  obtain ⟨u, hu, sub⟩ := nhds_basis_closedBall.mem_iff.mp ev
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hu)] with t ht
  exact fun _ h => sub (closedBall_subset_closedBall ht.le h)

/-- Deleted open disks on the curve, with the self-nodes on both sides. -/
def curveDisks (u : ℝ) : Set (r.I.C.pt pt) :=
  ⋃ i, (A.c i).map '' ball (0 : ℂ) u

/-- Only the lower disks of the attachments lie on the line. -/
def lineDisks (u : ℝ) : Set (r.I.J.pt pt) :=
  ⋃ i, (A.k i).map '' ball (0 : ℂ) u

/-- Both sets of disks are fixed before either moving pencil is chosen. -/
def deleted (u : ℝ) : Set (r.I.Z.pt pt) :=
  (r.I.c ≫ r.I.π).an pt '' A.curveDisks u ∪ (r.I.l ≫ r.I.π).an pt '' A.lineDisks u

variable {A g} {u : ℝ} {z : ℂ} (R : A.Reads g z)

include R in
/-- The upper axis always comes from the original component. -/
theorem Reads.upper_image (i : Option G) (hz : z ∈ ball (0 : ℂ) u) :
    ∃ y ∈ A.deleted u, PSpace.Rep (view y)
      (triple false (((D.chart i).chart g).xy ((p, g, 0), 0, z))) := by
  exact ⟨_, Or.inl ⟨_, mem_iUnion.mpr ⟨A.curve (.inl i), z, hz, rfl⟩, rfl⟩, R.high i⟩

include R in
/-- The lower axis comes from the curve at a self-node and the line
at each ordinary or distinguished attachment. -/
theorem Reads.lower_image (i : Option G) (hz : z ∈ ball (0 : ℂ) u) :
    ∃ y ∈ A.deleted u, PSpace.Rep (view y)
      (triple false (((D.chart i).chart g).xy ((p, g, 0), z, 0))) := by
  have join (j : Option {i // pencilSigns S i = 1}) :
      ∃ y ∈ A.deleted u, PSpace.Rep (view y)
        (triple false (((D.chart (j.map Subtype.val)).chart g).xy ((p, g, 0), z, 0))) :=
    ⟨_, Or.inr ⟨_, mem_iUnion.mpr ⟨A.line j, z, hz, rfl⟩, rfl⟩, R.line j⟩
  cases i with
  | none => exact join none
  | some i =>
    by_cases hi : pencilSigns S i = 1
    · exact join (some ⟨i, hi⟩)
    · let j : {i // pencilSigns S i ≠ 1} := ⟨i, hi⟩
      exact ⟨_, Or.inl ⟨_, mem_iUnion.mpr ⟨A.curve (.inr j), z, hz, rfl⟩, rfl⟩, R.self j⟩

end AxisDomains
end SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source

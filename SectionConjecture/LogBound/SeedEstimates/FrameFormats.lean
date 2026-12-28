import SectionConjecture.LogBound.SeedEstimates.FrameVisits
import SectionConjecture.LogBound.SeedEstimates.IndexRoutes
import SectionConjecture.LogBound.SeedEstimates.LabelledLeaf

/-!
# The formats of the ordinary trees

Trmark 7–64, 164–182 and trcal 114–189. Use the chosen blocks of each
recipe, keeping repeated positions in their original order.
The ordered frames, base sets and routes retain their original indices.
-/

set_option autoImplicit false

noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates

open OAI.AlgebraicGeometry.ZilberPink Transport
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds MarkedSystems Groups
open Transport.PeriodCalibration MarkedCharts HallFrames GeneratingLine
open ArchSlice Wire.Letters CircleSeed CircleSeed.OrdinaryTree RootedSweep
open HodgeBounds.DiagramBounds Schanuel Presentation CAT Circuit

local instance : Digit := ⟨2, Nat.prime_two⟩
open scoped Grid Alphabet

universe u

/-- The finite geometry before capacities, angles and the choice of a seat.
Each block can have its own flag and determinant bounds. -/
structure FramePages where
  Z : Type
  [finite : Finite Z]
  Leaf : Z → Type u
  recipe : ∀ z, SourceRecipe (Leaf z)
  n : ∀ z, Leaf z → FI
  B : Z → Type
  [blocks : ∀ z, Fintype (B z)]
  index : ∀ z, B z → FI
  N : ∀ z, B z → ℕ
  bound : ∀ z, B z → ℕ
  frames : ∀ z b, FrameCover (index z b).α (N z b) (bound z b)
  [tags : ∀ z b, Finite (frames z b).Tag]
  compact : ∀ z b j, IsCompact ((frames z b).V j)

attribute [instance] FramePages.finite FramePages.blocks FramePages.tags

namespace FramePages

variable (r : FramePages)

/-- The indices, chart and seating recipe do not require transport. -/
abbrev formats : TourFormats.{u} where
  Z := r.Z
  Leaf := r.Leaf
  recipe := r.recipe
  shape z i := LeafSeat.shape (r.n z i)
  F := r.B
  ι := fun z => LeafSeat.cols (r.index z)
  Tag z b := (r.frames z b).Tag
  T z j := (r.frames z j.1).T
  P z j := (r.frames z j.1).P
  block z j := (r.frames z j.1).G.block
  chart z j := (r.frames z j.1).G.chart
  base z j := (r.frames z j.1).V j.2
  compact z j := r.compact z j.1 j.2
  punctured z j := by
    let F := r.frames z j.1
    exact (F.p.block (chosen F.G.full) F.G.block F.G.cusp F.G.large).punctured

/-- The threshold for every named frame and a determinant floor per recipe,
including blocks with no marked neighbourhoods. -/
theorem floors :
    ∃ (n : ℕ) (bound : r.Z → ℕ), ∀ z b, r.N z b ≤ n ∧ r.bound z b ≤ bound z := by
  obtain ⟨n, hn⟩ := (Set.finite_range (fun j : Σ z, r.B z => r.N j.1 j.2)).bddAbove
  choose d hd using fun z => (Set.finite_range (r.bound z)).bddAbove
  exact ⟨n, d, fun z b => ⟨hn ⟨⟨z, b⟩, rfl⟩, hd z ⟨b, rfl⟩⟩⟩

/-- Use the neighbourhood selected for the measured rows. Raising the two
bounds leaves the chosen levels, frame and names unchanged. -/
def measured (z : r.Z) {N d : ℕ} (large : ∀ b, r.N z b ≤ N ∧ r.bound z b ≤ d)
    (V : ∀ j, Set (r.formats.T z j)) (b : r.B z) :
    FrameCover (LeafSeat.cols (r.index z) b) N d :=
  let F := r.frames z b
  let G : NamedFrame F.A F.f F.p N F.det d := {
    F.G with
    plays := { F.G.plays with fits := fun x => (F.G.plays.fits x).mono (large b).1 }
    design := fun y => by
      obtain ⟨u, hu, hdet, hb⟩ := F.G.design y
      exact ⟨u, hu, hdet, hb.trans (large b).2⟩ }
  G.cover F.cov (fun j : F.Tag => V ⟨b, j⟩)

variable {L : ∀ z, (Σ b, (r.frames z b).Tag) → Type}
    (c : ∀ z j, ShearRoutes (r.formats.block z j).gen (L z j))

/-- The original interpolated route is used at each tag. -/
def routes : r.formats.Routes :=
  TourFormats.Routes.ofCharts c (fun z j => ⟨_, (r.frames z j.1).G.plays⟩)

theorem columns (m : TourFormats.Caps (r.routes c))
    (z : r.Z) (b : r.B z) (l : (r.frames z b).Tag) (A : Region)
    (names : (c z ⟨b, l⟩).name = (r.frames z b).G.name) :
    let F := r.frames z b
    ∀ y ∈ F.P.landing, F.P.base y ∈ m.U z ⟨b, l⟩ → ∀ i,
      FrameBound (F.G.chart.B y) (F.G.chart.F y) (F.G.block.gen.note (F.G.name i) y) (m.M z b) :=
  TourFormats.Routes.ofCharts_columns c _ m z ⟨b, l⟩ A names

end FramePages
end SectionConjecture.LogBound.SeedEstimates

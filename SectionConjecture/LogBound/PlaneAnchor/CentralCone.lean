import SectionConjecture.LogBound.PlaneAnchor.ReducedSpan

/-!
# The central cone shared by the incidence and the degeneration

Part of #3672 (input `Prefix` of `Coverage.assemble`). Two constructions meet here, on one Hall
`H` and on the same cohomology classes.

* **The incidence (`CentralCone`).** The reduced incidence cone `g` of the pointed curve: `O`
  labels the self-nodes, `A` the attachments other than `Q` and `P`, `C` is the normalization,
  and the `Q` row is `Q − P` (`labelled_incidence`). With it come a Betti and a de Rham basis of
  the first cohomology of `cone g` at the base mark, the marking, and the central panel `C₀`
  with its unit map. These are the data and the first conclusions of `reduced_span`.
* **The degeneration (`CentralCurve`).** The panel `Y` of the degeneration, with its sound
  variation, moderate growth, weights and Hodge grades, and the inclusion of the same `C₀`.

`reduced_span` turns such an inclusion into the `SpanMaps C₀ Y R F.P` of the seed bridge. Along a
pass `p : Pass S H` they are pulled with `SpanMaps.pull`.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative

open AlgebraicGeometry CategoryTheory Matrix Module
open OAI.NumberTheory.Transcendence Cell PeriodBounds MarkedSystems GeometricFamilies
open SectionConjecture.LogBound.AbelianPanel

/-- **The central cone.** The reduced incidence cone `g` of the pointed curve over `H.A` (`O` the
self-nodes, `A` the other attachments, `C` the normalization, `difference P Q` the `Q` row), a
Betti basis `b` and a de Rham basis `D` of `H¹` of its cone at the base mark, a marking `m` with
`m.b H.zero = b` defining the period frame of `D` on the central panel `C₀`, and the unit map of
`C₀`. These are the hypotheses on the cone and the first conclusions of `reduced_span`. -/
structure CentralCone (H : Hall) where
  /-- The self-nodes, the other attachments and the normalization. -/
  O : SchFT H.A
  A : SchFT H.A
  C : SchFT H.A
  [smoothO : Smooth O.π]
  [projectiveO : IsProjective O.π]
  [smoothA : Smooth A.π]
  [projectiveA : IsProjective A.π]
  [smoothC : Smooth C.π]
  [projectiveC : IsProjective C.π]
  [discreteO : DiscreteTopology (O.pt (H.seat (H.loc H.zero)))]
  [discreteA : DiscreteTopology (A.pt (H.seat (H.loc H.zero)))]
  [connectedC : PathConnectedSpace (C.pt (H.seat (H.loc H.zero)))]
  /-- The reduced incidence map and its two pointed sections, with the `Q` row `Q − P`. -/
  g : Cell.plus (Cell.plus (single O) (single A)) (single (SFT.base (Sp H.A))) ⟶ single C
  P : SFT.base (Sp H.A) ⟶ C
  Q : SFT.base (Sp H.A) ⟶ C
  row : plus.inr (Cell.plus (single O) (single A)) (single (SFT.base (Sp H.A))) ≫ g =
    difference P Q
  /-- The bases of `H¹` of the cone at the base mark. -/
  c : Type
  [fintype : Fintype c]
  [decEq : DecidableEq c]
  b : Basis c ℚ ((cone g).HB (H.seat (H.loc H.zero)) ℚ 1)
  D : Basis c H.A ((cone g).HN 1)
  /-- The marking and the central panel. -/
  m : Marking H c (cone g) 1
  C₀ : Panel 2 H c
  mark_b : m.b H.zero = b
  frame : m.DefinesPeriodFrame D C₀
  sound : C₀.Sound
  unit : (Panel.tate 2 H 0).Map C₀
  unit_mono : unit.Mono

attribute [instance] CentralCone.smoothO CentralCone.projectiveO CentralCone.smoothA
  CentralCone.projectiveA CentralCone.smoothC CentralCone.projectiveC CentralCone.discreteO
  CentralCone.discreteA CentralCone.connectedC CentralCone.fintype CentralCone.decEq

open OAI.AlgebraicGeometry.ZilberPink FlagInterpolation

/-- The degeneration on a given central cone. The incidence map, both bases and
the marked domain of the inclusion are those already chosen for `K`. The target
has the weights and Hodge grades used by `marked_sector_tests`. The smooth plane
coefficient on the punctured family uses the same index type `n`. -/
structure CentralCurve {H : Hall} (K : CentralCone H) where
  /-- The panel of the degeneration. -/
  n : Type
  [fintypeN : Fintype n]
  [decEqN : DecidableEq n]
  [nonemptyN : Nonempty n]
  Y : Panel 2 H n
  soundY : Y.Sound
  growth : Coefficients.Moderate Y.P
  w : n → ℤ
  d : n → ℤ
  weight : ∀ s j, (Y.fiber s).W j = std (-w) (-j)
  grade : ∀ s, (Y.fiber s).F = push (Y.P s).val (std d)
  /-- The inclusion of the central panel. -/
  inc : K.C₀.Map Y
  inc_mono : inc.Mono

attribute [instance] CentralCurve.fintypeN CentralCurve.decEqN CentralCurve.nonemptyN

end SectionConjecture.LogBound.PlaneAnchor.Relative

import SectionConjecture.LogBound.PlaneAnchor.SheetDual
import SectionConjecture.LogBound.PlaneAnchor.CurveMarkData

/-!
# Placing a lifted sheet in the marked family

Use the prescribed inclusion of the complete fibre in the local model.
The affine locus and the exterior are recovered from the model. Choose
the reference point only after the placement.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node.Chart.Cuts.Product.Sheets

open Smoothing.Necks AlgebraicGeometry
open OAI.NumberTheory.Transcendence Betti PeriodBounds MarkedSystems GeometricFamilies
open scoped unitInterval

variable {S G E X O J : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [TopologicalSpace X] [TopologicalSpace O]
    [TopologicalSpace (Option E)] [DiscreteTopology (Option E)]
    {p : S} {g : G} {F : Pencil S G} {A : Option E → Chart S G}
    {u v c : Option E → ℂ} {U V K : Set (S × G × ℂ)} {r : ℝ}
    {π : X → S × G × ℂ} {j : C(F.locus U, X)} {H : Cuts F A U K r u v}
    {N : J → (S × G × ℂ) × ℂ × ℂ → ℂ}
    {R : ∀ e, Reading (A e) p g N (u e) (v e) (c e)}
    {D : Hall} {M : SchFT D.A} {W : Set ((S × G × ℂ) × ℂ)} {loc : ↥W → D.Pt}
    {Z : Sheets F R π V M loc} {P : H.Product π j V O} {w : ↥W} {s : D.Mark}

/-- One placement of the original complete fibre at a logarithmic lift. -/
structure Placement (Z : Sheets F R π V M loc) (P : H.Product π j V O)
    (w : ↥W) (s : D.Mark) where
  i : C(M.pt (D.seat (D.loc s)), X)
  slice : P.Slice (Z.point w) i
  inc : ∀ a h, Z.map ⟨i a, h⟩ = a.val
  d : ∀ e, (R e).Realization F w.val.1 w.val.2
  x : M.pt (D.seat (D.loc s))
  paths : ∀ y, Path x y

namespace Placement

open Topology

/-- The same placed necks are used for the motion, the turn and all
period integrals. -/
abbrev neck (L : Z.Placement P w s) :=
  Smoothing.Necks.assemble fun e => (L.d e).cylinder.place L.slice.affine

omit [TopologicalSpace (Option E)] [DiscreteTopology (Option E)] in
/-- The actual fibre of a smooth geometrically connected projective curve
supplies the basing paths. Neither a trivialization nor a section of the
family is required. -/
theorem of_embedding [TracePurity] [Smooth M.π] [IsProjective M.π]
    [GeometricallyConnected M.π] (dim : ∀ a, M.π.rdim a = 1)
    (hj : Function.Injective j) (base : ∀ z, π (j z) = z.val.1)
    (i : C(M.pt (D.seat (D.loc s)), X)) (hi : IsEmbedding i)
    (hr : Set.range i = {x | π x = w.val.1})
    (inc : ∀ a h, Z.map ⟨i a, h⟩ = a.val) :
    Nonempty (Z.Placement P w s) := by
  obtain ⟨L⟩ := P.slice hj base (Z.point w) i hi hr
  obtain ⟨-, -, path, -⟩ := Smoothing.projective_curve_data M dim (D.seat (D.loc s))
  let x := L.affine ((Z.valid w none).some.cylinder.lift (0, 1))
  exact ⟨i, L, inc, fun e => (Z.valid w e).some, x, fun y => PathConnectedSpace.somePath x y⟩

end Placement
end SectionConjecture.LogBound.PlaneAnchor.Node.Chart.Cuts.Product.Sheets

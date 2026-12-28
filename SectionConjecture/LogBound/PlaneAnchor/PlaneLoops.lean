import SectionConjecture.LogBound.PlaneAnchor.InfinityPoints
import SectionConjecture.LogBound.PlaneAnchor.PlaneCart
import SectionConjecture.LogBound.PlaneAnchor.ComponentSource
import SectionConjecture.LogBound.PlaneAnchor.MarkedOpen
import OAI.NumberTheory.Transcendence.Geo.Point.SubCart
import OAI.NumberTheory.Transcendence.Geo.Smooth.Rdim

/-!
# Smooth affine loops for the given projective marking

The two maps on the affine fibre remember both projections used by
the regular columns. Only the omitted points at infinity have to be
avoided. The integral marking is kept throughout.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneEquation

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies
open Analytic Betti PlaneTest

private theorem loop_inputs : LoopInputs where
  dual := fun X s _ x _ _ b hb => Integral.dual_loops X s x b hb
  avoid := fun C _ _ hd => smooth_avoid C hd

variable {H : Hall} {n : Type} [DecidableEq n] [Fintype n]
local instance hallNoetherian : IsNoetherianRing H.A :=
  Algebra.FiniteType.isNoetherianRing H.E H.A

/-- Keep the affine projection and its commutative square with the
complete fibre, for specialization of the regular columns. -/
theorem loops_on_open {X : SchFT H.A} (U : X.X.Opens)
    (m : Marking H n (Cell.single X) 1) (lat : m.Lattice)
    (s : H.Mark) {C : SchFT ℂ} [Smooth C.π] [IsProjective C.π]
    [PathConnectedSpace C.ratPt] (hd : ∀ x, C.π.rdim x = 1)
    (a : SFT.Cart (Sp.map (H.eval s)) C X)
    (hf : Set.Finite {z : C.ratPt | z.val.support ∉ a.hom ⁻¹ᵁ U}) :
    ∃ (g : GeometricLoop (Cell.singleMap (X.openImm U)) m s)
      (b : SFT.Cart (Sp.map (H.eval s)) g.Y (X.openSub U)) (j : g.Y ⟶ C),
      g.v = Cell.Along.singleCart b ∧ b.Comm a j (X.openImm U) ∧ IsOpenImmersion j.hom := by
  let Y := a.hom ⁻¹ᵁ U
  let k := (C.openImm Y).an (Sp.pt (RingHom.id ℂ))
  have hd' (z : C.ratPt) : 0 < cdim z := by
    rw [C.π.cdim_an, hd]
    exact zero_lt_one
  have missing : (Set.range k)ᶜ = {z : C.ratPt | z.val.support ∉ Y} := by
    ext z
    exact not_congr (SFT.mem_range_openImm Y z)
  have dense := (paths_removal hd' k
    ((C.openImm Y).isOpenEmbedding_an _).isEmbedding.isInducing
    (by rw [missing]; exact hf.countable)).1
  obtain ⟨x⟩ := dense.nonempty
  have seat : (Sp.map (H.eval s)).pt (Sp.pt (RingHom.id ℂ)) = Sp.pt (H.eval s) := by
    rw [Sp.map_pt, Sp.toRingHom_pt, RingHom.id_comp]
  let b := a.openSub Y U rfl
  have sq : b.Comm a (C.openImm Y) (X.openImm U) := a.comm_openImm rfl
  exact ⟨GeometricLoop.ofOpen m _ loop_inputs lat hd Y hf x a b sq seat, b,
    C.openImm Y, rfl, sq, inferInstanceAs (IsOpenImmersion (C.openImm Y).hom)⟩

/-- Specialize the plane equation coefficient by coefficient. Every
mark uses the same affine chart on its original projective fibre. -/
theorem plane_loops {d : ℕ} (a : Terms d → H.A)
    (m : Marking H n (Cell.single (model a).sft) 1) (lat : m.Lattice)
    (sm : Smooth (model a).π) (gc : GeometricallyConnected (model a).π)
    (hd : ∀ x, (model a).π.rdim x = 1)
    (unit : IsUnit (MvPolynomial.eval ![1, 0, 0] (form a))) (s : H.Mark) :
    let X := (model a).sft
    let U := (model a).j ⁻¹ᵁ PSpace.chart (1 : Fin 3)
    let Y := (model (H.eval s ∘ a)).sft
    ∃ (g : GeometricLoop (Cell.singleMap (X.openImm U)) m s)
      (b : SFT.Cart (Sp.map (H.eval s)) g.Y (X.openSub U))
      (t : SFT.Cart (Sp.map (H.eval s)) Y X) (j : g.Y ⟶ Y),
      g.v = Cell.Along.singleCart b ∧ b.Comm t j (X.openImm U) ∧ IsOpenImmersion j.hom ∧
      (model (H.eval s ∘ a)).j = t.hom ≫ (model a).j := by
  intro X U Y
  obtain ⟨t, eq⟩ := plane_cart (H.eval s) a (H.eval s ∘ a) (fun _ => rfl)
  have : Smooth Y.π := MorphismProperty.of_isPullback (P := @Smooth) t.pb sm
  have : IsProjective Y.π := inferInstanceAs (IsProjective (model (H.eval s ∘ a)).π)
  have : GeometricallyConnected Y.π :=
    MorphismProperty.of_isPullback (P := @GeometricallyConnected) t.pb gc
  have dim (x) : Y.π.rdim x = 1 :=
    (Scheme.Hom.rdim_baseChange t.pb x).trans (hd _)
  have : ConnectedSpace Y.X := GeometricallyConnected.connectedSpace Y.π Y.π.isOpenMap
  let : LocallyPathConnectedSpace Y.ratPt := CManifold.lpc _
  let : PathConnectedSpace Y.ratPt := pathConnectedSpace_iff_connectedSpace.mpr
    ((Y.connected_complex_pt_iff (Sp.pt (RingHom.id ℂ))).mpr inferInstance)
  have nz := (unit.map (H.eval s)).ne_zero
  rw [MvPolynomial.eval₂_comp, MvPolynomial.eval₂_eq_eval_map, map_form] at nz
  have e : H.eval s ∘ ![1, 0, 0] = ![(1 : ℂ), 0, 0] := by
    funext i
    fin_cases i <;> simp
  rw [e] at nz
  have hf := infinity_points (H.eval s ∘ a) nz
  rw [eq, Scheme.Hom.comp_preimage] at hf
  obtain ⟨g, b, j, rfl', comm, sub⟩ :=
    loops_on_open (H := H) (X := X) (C := Y) U m lat s dim t hf
  exact ⟨g, b, t, j, rfl', comm, sub, eq⟩

end SectionConjecture.LogBound.PlaneAnchor.PlaneEquation

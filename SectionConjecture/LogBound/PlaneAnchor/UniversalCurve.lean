import SectionConjecture.LogBound.PlaneAnchor.FermatCone
import SectionConjecture.LogBound.PlaneAnchor.FermatDisk
import OAI.NumberTheory.Transcendence.Geo.An.Propagation
import OAI.NumberTheory.Transcendence.Geo.An.Connectivity
import OAI.NumberTheory.Transcendence.Geo.An.Proper
import OAI.NumberTheory.Transcendence.Geo.An.Smooth

/-!
# Dimension and connectedness from the distinguished Fermat fibre

Use the projective quotient of the punctured cone at the rotation
mark. The proper smooth family propagates connectedness from this
one fibre. Its relative dimension is then constant on the total space.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneEquation

open AlgebraicGeometry MvPolynomial
open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence Analytic PeriodBounds.MarkedSystems

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {d : ℕ}
    (A : Plain E (Terms d)) (p : A.H.Pt) (hd : 3 ≤ d)
    (he : form (A.coord p) =
      (X 2 : MvPolynomial (Fin 3) ℂ) ^ d + X 0 ^ d - X 1 ^ d)

include hd he in
/-- The chosen rotation mark is connected in the projective family. -/
theorem fermat_connected : ConnectedSpace ((universal A).pt (A.H.seat p)) := by
  let T := {v : Fin 3 → ℂ | v ≠ 0 ∧ v 2 ^ d + v 0 ^ d = v 1 ^ d}
  let s := A.H.seat p
  let Z := model A.X
  have eq : Z.image s = CP.proj '' T := by
    ext u
    constructor
    · intro h
      obtain ⟨v, hv⟩ := PSpace.exists_rep u
      refine ⟨v, ⟨CP.rep_ne_zero hv, ?_⟩, CP.proj_of_rep hv⟩
      have hx := (mem_fibre A p hv).mp h
      simpa [he, sub_eq_zero] using hx
    · rintro ⟨v, ⟨hv, h⟩, rfl⟩
      rw [show Z.image s = (model A.X).image (A.H.seat p) from rfl,
        mem_fibre A p (CP.rep_proj hv)]
      simpa [he, sub_eq_zero] using h
  have con : IsConnected (Z.image s) := by
    rw [eq]
    exact (fermat_cone d hd).image CP.proj fun _ hv =>
      (CP.regAt_proj (k := .hol) hv.1).continuousAt.continuousWithinAt
  have : CompactSpace (Z.π.An s) := Z.π.compactSpace_an s
  have c : Continuous (Z.incl (s := s)) :=
    continuous_iff_continuousAt.mpr fun x => (Z.hol_incl x).continuousAt
  have emb := c.isClosedEmbedding (Z.injective_incl s)
  exact emb.isEmbedding.toHomeomorph.connectedSpace_iff.mpr
    (isConnected_iff_connectedSpace.mp con)

private theorem geometric {H : Hall} (V : SchFT H.A) [Smooth V.π] [IsProper V.π]
    (u : H.Pt) (h : ConnectedSpace (V.pt (H.seat u))) :
    GeometricallyConnected V.π := by
  have : LocallyOfFiniteType (Sp.map (algebraMap H.E H.A)) :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  rw [Scheme.Hom.geometricallyConnected_iff_an (Sp.map (algebraMap H.E H.A))
    (Sp.pt (algebraMap H.E ℂ))]
  intro t
  obtain ⟨v, rfl⟩ := (Sol.ptHomeo (algebraMap H.E ℂ) H.A).surjective t
  exact (PropagateConnected.assemblyStep.iff V.π H.seat H.seat.continuous u v).mp h

include hd he in
/-- The same smooth family used for the loops is a family of connected
curves on the entire open of forms. -/
theorem universal_curve (sm : Smooth (universal A).π) :
    GeometricallyConnected (universal A).π ∧
      ∀ x, (universal A).π.rdim x = 1 := by
  let V := universal A
  have : Smooth V.π := sm
  have : IsProper V.π := inferInstanceAs (IsProper (model A.X).π)
  have gc := geometric (H := A.H) V p (fermat_connected A p hd he)
  have : ConnectedSpace V.X := GeometricallyConnected.connectedSpace V.π V.π.isOpenMap
  obtain ⟨y, hy⟩ := fermat_disk A p hd he
  exact ⟨gc, fun x => (V.π.isLocallyConstant_rdim.apply_eq_of_preconnectedSpace x _).trans
    ((V.π.cdim_an y).symm.trans hy.cdim_eq)⟩

end SectionConjecture.LogBound.PlaneAnchor.PlaneEquation

import SectionConjecture.LogBound.PlaneAnchor.NeckFamily
import SectionConjecture.LogBound.PlaneAnchor.PlacedCylinder
import SectionConjecture.LogBound.PlaneAnchor.TurnCylinders

/-!
# Moving a placed plane cylinder over a lifted turn

The affine inclusion is a single continuous map on the family over a
parameter domain. The domain can exclude the central fibre. Its restriction
at the initial parameter gives the inclusion of the reference neck.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node

open Smoothing.Necks
open scoped unitInterval

variable {S G : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
    [NormedAddCommGroup G] [NormedSpace ℂ G]

/-- The total affine curve over a set of parameters. -/
def Pencil.locus (F : Pencil S G) (U : Set (S × G × ℂ)) :
    Set ((S × G × ℂ) × ℂ × ℂ) := {q | q.1 ∈ U ∧ F.equation q = 0}

variable {F : Pencil S G} {U : Set (S × G × ℂ)}

/-- Include one fibre in the affine family. -/
def Pencil.insert {y : S × G × ℂ} (hy : y ∈ U) : C(F.fibre y, F.locus U) :=
  ⟨fun x => ⟨(y, x.val), hy, x.property⟩, (continuous_const.prodMk continuous_subtype_val).subtype_mk _⟩

namespace Chart.Cylinder

variable {A : Chart S G} {y : I → S × G × ℂ} {L : I → ℂ} {r : ℝ} {u v : ℂ}
    (M : ∀ t, A.Cylinder F (y t) u v (neck u v (L t)))

/-- Evaluate a rotating neck as a point of the total affine curve. -/
def traceAt (hy : ∀ t, y t ∈ U) (q : I × I × Circle) : F.locus U :=
  Pencil.insert (hy q.1) ((M q.1).lift q.2)

omit [NormedSpace ℂ S] [NormedSpace ℂ G] in
/-- The two endpoints of the lifted base path lie over the same parameter.
Only the change of the logarithm enters the final angular coordinate. -/
theorem traceAt_finish (hy : ∀ t, y t ∈ U) (ey : y 1 = y 0) (el : L 1 = L 0 + spin)
    (s : I) (z : Circle) :
    traceAt M hy (1, s, z) =
      traceAt M hy (0, s, Circle.exp (2 * Real.pi * (s : ℝ)) * z) := by
  apply Subtype.ext
  refine Prod.ext ey ?_
  change (M 1).map (s, z) = (M 0).map (s, Circle.exp (2 * Real.pi * (s : ℝ)) * z)
  generalize h : M 1 = m
  clear h
  revert m
  rw [ey, el]
  intro m
  exact (M 0).turn m s z

variable {X Y E B : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace (Option E)] {π : X → B} {β : I → B} {f : Y → X}
    {N : C(Option E × I × Circle, Y)}

/-- Place the analytic family in the total space of a smoothing. It
satisfies the endpoint twist in the direction used by the loop sweeps. -/
theorem moving (hy : ∀ t, y t ∈ U) (cy : Continuous y) (cl : Continuous L)
    (W : ∀ t, A.Window F (y t) r) (hu : ‖u‖ ≤ r) (hv : ‖v‖ ≤ r) (h : ∀ t, (L t).re < 0)
    (ey : y 1 = y 0) (el : L 1 = L 0 + spin)
    (j : C(F.locus U, X)) (proj : ∀ t x, π (j (Pencil.insert (hy t) x)) = β t)
    (k : C(F.fibre (y 0), Y)) (inc : ∀ x, j (Pencil.insert (hy 0) x) = f (k x))
    (e : Option E) (he : ∀ p, (M 0).place k p = N (e, p)) :
    ∃ D : Moving π β f N e, ∀ q, D.chart q = j (traceAt M hy q) := by
  have hc : Continuous (traceAt M hy) :=
    ((cy.comp continuous_fst).prodMk (continuous_family cy cl W M hu hv h)).subtype_mk _
  have start (p : I × Circle) : j (traceAt M hy (0, p)) = f (N (e, p)) :=
    (inc ((M 0).lift p)).trans (congrArg f (he p))
  refine ⟨⟨j.comp ⟨_, hc⟩, fun t p => proj t ((M t).lift p), start, ?_⟩, fun _ => rfl⟩
  intro s z
  exact (congrArg j (traceAt_finish M hy ey el s z)).trans (start _)

end Chart.Cylinder
end SectionConjecture.LogBound.PlaneAnchor.Node

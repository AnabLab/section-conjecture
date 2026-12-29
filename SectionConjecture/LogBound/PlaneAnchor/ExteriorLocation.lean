import SectionConjecture.LogBound.PlaneAnchor.ExteriorChords
import SectionConjecture.LogBound.PlaneAnchor.TotalAffine

/-!
# The affine coordinates of a point of the product exterior

For trperiod, Lemma `lem:gen`, C2.12–15, identify the point in the
actual affine locus, including the two coordinates used by the path
integrals. A point over time zero cannot be a labelled node.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneEquation.Completion

open AlgebraicGeometry Topology Set Node
open OAI.NumberTheory.Transcendence Analytic

variable {S G E O Y : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [TopologicalSpace O] [TopologicalSpace Y]
    {F : Pencil S G} {A : E → Chart S G} {U K V : Set (S × G × ℂ)} {r : ℝ}
    {u v : E → ℂ} {d : ℕ} {f : S × G × ℂ → Terms d → ℂ}
    {H : Chart.Cuts F A U K r u v} (C₀ : Completion F U f)
    (P : H.Product (fun t : total U f => t.val.1) C₀.j V O)

/-- The affine point of the moving product is determined by the two
ratios on its actual projective image. -/
theorem location (s : ↥V) (o : O) {w : CP (Fin 3)}
    (eq : (P.map (s, o)).val.2 = w) (aff : PSpace.InChart w 1) :
    P.AtPoint s o (PSpace.normVec 1 w 2, PSpace.normVec 1 w 0) := by
  let y := P.map (s, o)
  have hy : y ∈ (C₀.P.chart false).source := by
    rw [C₀.src]
    change PSpace.InChart (P.map (s, o)).val.2 1
    rw [eq]
    exact aff
  let z : F.locus U := C₀.target.symm
    ⟨C₀.P.chart false y, (C₀.P.chart false).map_source hy⟩
  have hz : C₀.j z = y := (C₀.P.chart false).left_inv hy
  have hb : z.val.1 = s.val := by
    rw [← C₀.base z, hz]
    exact P.base s o
  have ha : F.equation (s.val, z.val.2) = 0 := by
    rw [← hb]
    exact z.property.2
  refine ⟨⟨z.val.2, ha⟩, ?_, ?_⟩
  · have h := C₀.read false y hy
    change z.val.2 = _
    rw [← eq]
    exact congrArg Prod.snd h
  · refine Eq.trans ?_ hz
    apply congrArg C₀.j
    exact Subtype.ext (Prod.ext hb.symm rfl)

/-- Both the affine coordinates and the exclusion of nodes on the
central slice, before choosing any marking of the smooth fibres. -/
theorem central_location {p : S} {g : G} {a : E → S → ℂ × ℂ}
    (atNode : ∀ i, (A i).At F p (a i) g)
    {h : (p, g, (0 : ℂ)) ∈ V} {i : C(Y, total U f)}
    (Z : P.Slice ⟨(p, g, 0), h⟩ i) (o : O) {w : CP (Fin 3)}
    (eq : (i (Z.old o)).val.2 = w) (aff : PSpace.InChart w 1) :
    P.AtPoint ⟨(p, g, 0), h⟩ o (PSpace.normVec 1 w 2, PSpace.normVec 1 w 0) ∧
      ∀ j, ¬ PSpace.Rep w (triple false (a j p)) := by
  rw [Z.eq] at eq
  refine ⟨C₀.location P _ o eq aff, ?_⟩
  rw [← eq]
  have m := (P.hits ⟨(p, g, 0), h⟩ _).mp ⟨o, rfl⟩
  exact C₀.misses H atNode m.1 m.2

end SectionConjecture.LogBound.PlaneAnchor.PlaneEquation.Completion

import SectionConjecture.LogBound.PlaneAnchor.DiskExteriors
import SectionConjecture.LogBound.PlaneAnchor.NormalizedPaths
import SectionConjecture.LogBound.PlaneAnchor.AffineMarking

/-!
# The waist relation on the marked product

For trperiod, Lemma `lem:gen`, C2.5 and C2.16. The first waist of each
attachment comes from the boundary of the corresponding disk in the
line. Use the full exterior for this relation, even if the chosen
graph paths avoid further points.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source.AxisDomains

open AlgebraicGeometry CategoryTheory Set Smoothing Smoothing.Necks PlaneEquation
open OAI.NumberTheory.Transcendence Analytic Betti PeriodBounds MarkedSystems GeometricFamilies
open scoped unitInterval

variable {H J : Hall} {s₀ : H.Mark} {S : PlaneSpread H.A (H.loc s₀).toRingHom}
    {d : ℕ} {W : S.Source d} {r : W.Restriction J} {x : J.Pt}
    {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {e : B → J.A →+* ℂ} {p : B} {b : Terms d → J.A}
    {D : FamilyAxes r x e p b} {A : AxisDomains D} {u : ℝ}
    {N : Type} [DecidableEq N] {M : ComponentBasis N (branchEnds r x ∪ atInfinity r x)}

local notation "G" => ((S.o ⊕ S.a) ⊕ Unit)
local notation "pt" => J.seat x

/-- The line relation for the signed tree, with the same angular origin
as the crossing of each neck. -/
theorem NormalizedPaths.relation [TracePurity] [Purity] [CompactSpace (r.I.J.pt pt)]
    [TopologicalSpace (Option G)] (T : A.NormalizedPaths M u)
    {O Y : Type} [TopologicalSpace O] [TopologicalSpace Y]
    {old : C(O, r.I.Z.pt pt)} {label : Option G × Bool → Circle → O}
    (E : A.Exteriors u old label)
    (hJ : BettiRegular (r.I.J.pt pt)) (dim : PureDim (r.I.J.pt pt) 1)
    {near : C(O, Y)} {neck : C(Option G × I × Circle, Y)} {a : Y} {t : I}
    (lo : ∀ i z, near (label (i, false) z) = neck (i, 0, z))
    (L : Loops N near neck t E.curve E.line (fun i => pencilSigns S i = 1) a)
    (phase : L.d = fun _ => 1) : L.Relation := by
  let : Fintype (lineEnds r x) := Fintype.ofEquiv _ A.line
  refine L.relation_of_full_rims hJ dim T.disk T.rim T.closed T.cover T.apart
    A.line E.line ?_
  intro i v
  rw [phase]
  change _ = neck (i.map Subtype.val, 0, (1 : Circle) * Circle.exp (2 * Real.pi * (v : ℝ)))
  rw [one_mul]
  exact (congrArg near (E.seam i (Circle.exp (2 * Real.pi * (v : ℝ)))
    ((T.rim (A.line i)).boundary v) (T.boundary _ v))).trans (lo _ _)

end SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source.AxisDomains

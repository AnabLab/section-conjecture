import SectionConjecture.LogBound.PlaneAnchor.SliceLegs
import SectionConjecture.LogBound.PlaneAnchor.NormalizedPaths

/-!
# The paths on the cut components before selecting a sheet

For trperiod, Lemma `lem:gen`, C2.12–16, the two exterior products
must lift identical paths. Choose these on the two complements of
the open disks. The normalized component loops retain the given
representatives, including when there are no component rows.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source.AxisDomains
namespace NormalizedPaths

open AlgebraicGeometry CategoryTheory Set Smoothing PlaneEquation
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open scoped unitInterval

variable {H J : Hall} {s₀ : H.Mark} {S : PlaneSpread H.A (H.loc s₀).toRingHom}
    {d : ℕ} {W : S.Source d} {r : W.Restriction J} {x : J.Pt}
    {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {e : B → J.A →+* ℂ} {p : B} {b : Terms d → J.A}
    {D : FamilyAxes r x e p b} {A : AxisDomains D}
    {N : Type} [DecidableEq N] {M : ComponentBasis N (branchEnds r x ∪ atInfinity r x)}
    {u : ℝ} (T : A.NormalizedPaths M u)

local notation "G" => ((S.o ⊕ S.a) ⊕ Unit)

/-- The base point of the component loops lies in the retained part. -/
def origin : ↥((A.curveDisks u)ᶜ) := ⟨M.x, T.base⟩

/-- Keep the prescribed representatives, with no conjugating paths. -/
def component (i : N) : Path T.origin T.origin :=
  ⟨⟨fun t => ⟨M.q i t, T.components i t⟩, (M.q i).continuous.subtype_mk _⟩,
    Subtype.ext (M.q i).source, Subtype.ext (M.q i).target⟩

/-- The curve leg starts at the upper end of a labelled crossing. -/
def curveArc (i : G) (j : Option G ⊕ {k // pencilSigns S k ≠ 1}) :
    C(I, ↥((A.curveDisks u)ᶜ)) :=
  let a := A.curve (.inl (some i))
  let b := A.curve j
  ⟨fun t => ⟨T.curve.ext a b t, fun h => by
      obtain ⟨k, hk⟩ := mem_iUnion.mp h
      exact (T.curve.outside a b t).2 k hk⟩, (T.curve.ext a b).continuous.subtype_mk _⟩

/-- The leg on the joining line goes from P to the starting attachment. -/
def lineArc (i : {k // pencilSigns S k = 1}) :
    C(I, ↥((A.lineDisks u)ᶜ)) :=
  let a := A.line none
  let b := A.line (some i)
  ⟨fun t => ⟨T.line.ext a b t, fun h => by
      obtain ⟨k, hk⟩ := mem_iUnion.mp h
      exact (T.line.outside a b t).2 k hk⟩, (T.line.ext a b).continuous.subtype_mk _⟩


/-- The endpoint on the normalization of the curve. Joining paths leave
the curve at the tree node P. A self-node returns on its lower branch. -/
def legEnd (S : PlaneSpread H.A (H.loc s₀).toRingHom) (i : (S.o ⊕ S.a) ⊕ Unit) :
    Option ((S.o ⊕ S.a) ⊕ Unit) ⊕ {j // pencilSigns S j ≠ 1} :=
  if h : pencilSigns S i = 1 then .inl none else .inr ⟨i, h⟩

open Smoothing.Necks

/-- For trperiod.tex 1145–1151, #2721 C2.5 and C2.12–16. Use the same
normalized arcs on any product with these seams. Compare the endpoint
values in `curveArc` and `lineArc` by `Path.source` and `Path.target`.
Apply `ReturnLegs.self` or `ReturnLegs.joining` according to `pencilSigns`.
The equalities concern the paths themselves before comparison of periods.
Medium. -/
theorem placed_legs [TopologicalSpace (Option G)]
    {O Y : Type} [TopologicalSpace O] [TopologicalSpace Y]
    (near : C(O, Y)) (neck : C(Option G × I × Circle, Y))
    (c : C(↥((A.curveDisks u)ᶜ), O)) (j : C(↥((A.lineDisks u)ᶜ), O))
    (high : ∀ i (z : ↥((A.curveDisks u)ᶜ)), z.val = (A.c (A.curve (.inl i))).map u →
      near (c z) = neck (i, 1, 1))
    (low : ∀ i : {i // pencilSigns S i ≠ 1}, ∀ z : ↥((A.curveDisks u)ᶜ),
      z.val = (A.c (A.curve (.inr i))).map u →
      near (c z) = neck (some i.val, 0, 1))
    (line : ∀ i : Option {i // pencilSigns S i = 1}, ∀ z : ↥((A.lineDisks u)ᶜ),
      z.val = (A.k (A.line i)).map u →
      near (j z) = neck (i.map Subtype.val, 0, 1)) :
    ∃ legs : ∀ i, ReturnLegs near neck c j (fun i => pencilSigns S i = 1) i 1 1 1 1,
      (∀ i, (legs i).exteriorArcs.1 = T.curveArc i (legEnd S i)) ∧
      ∀ i (h : pencilSigns S i = 1), (legs i).exteriorArcs.2 = some (T.lineArc ⟨i, h⟩) := by
  have key (i : G) : ∃ L : ReturnLegs near neck c j (fun i => pencilSigns S i = 1) i 1 1 1 1,
      L.exteriorArcs.1 = T.curveArc i (legEnd S i) ∧
        ∀ h : pencilSigns S i = 1, L.exteriorArcs.2 = some (T.lineArc ⟨i, h⟩) := by
    have start : near (c (T.curveArc i (legEnd S i) 0)) = neck (some i, 1, 1) :=
      high (some i) _ (T.curve.ext _ _).source
    by_cases h : pencilSigns S i = 1
    · have e : legEnd S i = .inl none := by simp [legEnd, h]
      refine ⟨.joining h ⟨T.curveArc i (legEnd S i), start,
        high none _ ((T.curve.ext _ _).target.trans (by rw [e]))⟩
        ⟨T.lineArc ⟨i, h⟩, line none _ (T.line.ext _ _).source,
          line (some ⟨i, h⟩) _ (T.line.ext _ _).target⟩, rfl, fun _ => rfl⟩
    · have e : legEnd S i = .inr ⟨i, h⟩ := by simp [legEnd, h]
      exact ⟨.self h ⟨T.curveArc i (legEnd S i), start,
        low ⟨i, h⟩ _ ((T.curve.ext _ _).target.trans (by rw [e]))⟩, rfl,
        fun h' => absurd h' h⟩
  choose legs hl using key
  exact ⟨legs, fun i => (hl i).1, fun i h => (hl i).2 h⟩

end NormalizedPaths
end SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source.AxisDomains

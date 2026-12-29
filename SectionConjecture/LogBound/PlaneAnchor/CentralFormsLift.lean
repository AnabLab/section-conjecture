import SectionConjecture.LogBound.PlaneAnchor.CentralInfinity
import SectionConjecture.LogBound.PlaneAnchor.SignedRestriction
import SectionConjecture.LogBound.PlaneAnchor.AdjointGlue
import SectionConjecture.LogBound.PlaneAnchor.ProperDimension
import OAI.NumberTheory.Transcendence.Geo.QC.DirectImage

/-!
# Lifting differentials with signed boundary values

For a general class one may correct a lift by a connecting class. For
a regular differential use its actual extension with zero cochain at
every label. The latter construction is needed for the Hodge condition.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative

open AlgebraicGeometry CategoryTheory MvPolynomial PlaneEquation PlaneTest Opposite
open OAI.NumberTheory.Transcendence Cell PeriodBounds MarkedSystems Geo LogFam LogSch
open IncidenceSpread Matrix

private theorem glue_column {H : Hall} {X V U W : SchFT H.A}
    {j : V ⟶ X} {k : U ⟶ X} {a : W ⟶ V} {b : W ⟶ U}
    (e : IsOpenExcision j.hom k.hom) (h : IsPullback a.hom b.hom j.hom k.hom)
    {v : (rd (Sp.adj V.π)).cdga.Piece 1} {u : (rd (Sp.adj U.π)).cdga.Piece 1}
    {f : Γ(W.X, ⊤)}
    (eq : Column.restrictForm a v - Column.restrictForm b u = (rd (Sp.adj W.π)).dx₁ f)
    (hf : f = 0) :
    ∃ ω : ((NΓ H.A).obj (op X)).E 1, ((NΓ H.A).map j.op).f 1 ω = (toNΓ V).f 1 v := by
  subst f
  have agree := sub_eq_zero.mp (eq.trans (map_zero (rd (Sp.adj W.π)).dx₁))
  have h' : ((NΓ H.A).map a.op).f 1 ((toNΓ V).f 1 v) =
      ((NΓ H.A).map b.op).f 1 ((toNΓ U).f 1 u) := by
    rw [map_toNΓ, map_toNΓ]
    exact congrArg ((toNΓ W).f 1) agree
  obtain ⟨ω, hw, -⟩ := glue_regular (j := j) (k := k) (a := a) (b := b) e h _ _ h'
  exact ⟨ω, hw⟩

namespace PlaneSpread.Source

variable {H J : Hall} {s₀ : H.Mark} {S : PlaneSpread H.A (H.loc s₀).toRingHom}
  {d : ℕ} {W : S.Source d}
  (r : W.Restriction J) {B : Type} [Fintype B] [DecidableEq B]
  [DecidableEq S.o] [DecidableEq S.a] (e : Rows S B ≃ FrameLabels d)
  (M : r.I.Marked) (U : AffinePart (r.face e)) (P Q : MvPolynomial (Fin 2) J.A)

/-- The labelled schemes are étale. Their complex fibres are finite
by r.links and they are smooth. Equivalently, the specified sections
cover all points, and the relative dimension is locally constant.
The dimension of the curve is one on U. The smooth proper dimension
loci are open and closed and each nonempty locus surjects onto the
connected base. The connected fibre at zero and the section P on U
then give dimension one throughout. -/
theorem label_geometry (part : AffinePart (r.face e)) :
    Etale r.I.O.π ∧ Etale r.I.A.π ∧ ∀ x, r.I.C.π.rdim x = 1 := by
  have := IsProjective.isProper r.I.O.π
  have := IsProjective.isProper r.I.A.π
  have := IsProjective.isProper r.I.C.π
  have := part.opn
  let t := J.seat (J.loc J.zero)
  refine ⟨etale_of_discrete r.I.O t, etale_of_discrete r.I.A t,
    rdim_eq_of_fibre r.I.C t fun y => ?_⟩
  let p := part.P.an t (SFT.basePt t)
  have hp : (part.j.an t p).val.support = part.j.hom p.val.support := Scheme.pt.support_pt _ _
  rw [rdim_eq_of_connected r.I.C y (part.j.an t p), hp, ← zero_add (r.I.C.π.rdim _),
    ← Scheme.Hom.rdim_of_etale part.j.hom p.val.support, ← Scheme.Hom.rdim_comp, part.j.over]
  exact part.dim _

/-- The affine differential with zero cochain represents a relative
class. Use NΓ_subsingleton_high on the three étale source summands
and the smooth affine curve. Under cohConeIso the cochain is
fiber.mk with second component zero. Restricting along inCone thus
recovers precisely the indicated ring class, as in
AbelianPanel.restrict_relativeClass. Apply incidence_lift with
the very same signed source and U.sq to correct the boundary. -/
theorem lift_signed [Etale r.I.O.π] [Etale r.I.A.π]
    (b : (single r.I.C).HN 1)
    (hb : pullN 1 (singleMap U.j) b = Column.ringClass U.V (U.differential P Q)) :
    ∃ z, U.Represents P Q z := by
  exact U.represent_of_extension P Q b hb

/-- The period of a class in the prescribed frame belongs to F¹. -/
def First (z : (Cell.cone r.I.cone).HN 1) : Prop :=
  ∀ s, (M.C₀.P s).val *ᵥ (J.eval s ∘ M.D.equivFun z) ∈ (M.C₀.fiber s).F 1

/-- Use the global form itself with boundary cochain zero. Pull
this representative to the affine chart and to each marked fibre.
On a fibre take the coproduct of the two copies of each label
scheme (self-nodes, attachments and the point). The map from this
étale scheme uses both endpoints, and the signed differences of the
two inclusions give the square of projective_relativeClass_mem_FD
in AbelianPanel/FormTransport. Finally use M.frame on the same class.
An arbitrary lift through incidence_lift would lose the Hodge step. -/
theorem lift_regular [Geo.Comparison] [Etale r.I.O.π] [Etale r.I.A.π]
    (dim : ∀ x, r.I.C.π.rdim x = 1)
    (ω : ((NΓ J.A).obj (op r.I.C)).E 1)
    (res : ((NΓ J.A).map U.j.op).f 1 ω = (toNΓ U.V).f 1 (U.differential P Q)) :
    ∃ z, U.Represents P Q z ∧ First r M z := by
  sorry

set_option maxHeartbeats 400000 in
/-- Lift all columns, using the same de Rham basis and the same
incidence cochains. Glue a low column before taking its class. -/
theorem realize_forms [Geo.Comparison] {κ : Type} [Fintype κ] (Z : Numerators (r.face e) κ) :
    ∃ T : Matrix M.c κ J.A, Realizes M U Z T := by
  obtain ⟨hO, hA, dim⟩ := label_geometry r e U
  obtain ⟨D⟩ := infinity_chart r e U
  obtain ⟨v, f, eq, low⟩ := infinity_forms r e U Z D
  have := U.smooth
  have := TopSite.LocalSlice.assemblyStep.{0,0}
  obtain ⟨b, hb, -⟩ := lift_columns (j := U.j) (k := D.j) (a := D.a) (b := D.b)
    D.exc D.pb U.dim D.dim D.dimW (fun k => U.differential (Z.P k) (Z.Q k)) v f eq
  have lift (k : κ) : ∃ z, U.Represents (Z.P k) (Z.Q k) z ∧ (k ∈ Z.low → First r M z) := by
    by_cases hk : k ∈ Z.low
    · obtain ⟨ω, hw⟩ := glue_column (j := U.j) (k := D.j) (a := D.a) (b := D.b)
        D.exc D.pb (eq k) (low k hk)
      obtain ⟨z, hz, hz'⟩ := lift_regular r e M U (Z.P k) (Z.Q k) dim ω hw
      exact ⟨z, hz, fun _ => hz'⟩
    · obtain ⟨z, hz⟩ := lift_signed r e U (Z.P k) (Z.Q k) (b k) (hb k)
      exact ⟨z, hz, fun h => (hk h).elim⟩
  choose z hz first using lift
  refine ⟨Matrix.of fun i k => M.D.equivFun (z k) i, ?_, ?_⟩
  · intro k
    change U.Represents _ _ (M.D.equivFun.symm (M.D.equivFun (z k)))
    rw [M.D.equivFun.symm_apply_apply]
    exact hz k
  · exact fun s k hk => first k hk s

end PlaneSpread.Source
end SectionConjecture.LogBound.PlaneAnchor.Relative

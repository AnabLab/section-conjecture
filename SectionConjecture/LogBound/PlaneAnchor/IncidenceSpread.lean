import SectionConjecture.LogBound.PlaneAnchor.LabelledIncidence
import SectionConjecture.LogBound.PlaneAnchor.NormalizationSquare
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.ArithmeticSystem

/-!
# The labelled incidence spread over one Hall

Piece I of input 1 (`Prefix`, #2920; C2.16 of #2721). `IncidenceSpread H` is the scheme-level
nodal configuration of the plane projection of the pointed curve, over one Hall `H`: the
normalization `N` of the plane curve `Z` with its node scheme `E`, the two ordered branches at
every node, and the labels of `labelled_incidence` (self-nodes `O`, other attachments `A`, the
attachments `eQ`, `eP` at `Q` and `P`). The fibre tests `offNodes` and `onNodes` (the `off` and `over` of `normalization_square`) hold at every complex
point. It is produced from the field-level configuration (`field_configuration`) by spreading
and shrinking (step I.2), and consumed by `incidence`, which applies `normalization_square` and
`labelled_incidence` (step I.3); its `cone` is the `g` of `reduced_span`.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems

/-- The labelled nodal configuration over `H`. The fields are the hypotheses of
`normalization_square` and `labelled_incidence`, with the branch maps `branch` in place of
the coproduct `p b ≫ j`, and the instances that `reduced_span` needs at the base mark. -/
structure IncidenceSpread (H : Hall) where
  /-- The normalization of the curve, the joining line, the self-nodes and the attachments. -/
  C : SchFT H.A
  J : SchFT H.A
  O : SchFT H.A
  A : SchFT H.A
  /-- The normalization, the node scheme and the plane curve. -/
  N : SchFT H.A
  E : SchFT H.A
  Z : SchFT H.A
  [smoothC : Smooth C.π]
  [projectiveC : IsProjective C.π]
  [smoothO : Smooth O.π]
  [projectiveO : IsProjective O.π]
  [smoothA : Smooth A.π]
  [projectiveA : IsProjective A.π]
  [discreteO : DiscreteTopology (O.pt (H.seat (H.loc H.zero)))]
  [discreteA : DiscreteTopology (A.pt (H.seat (H.loc H.zero)))]
  [connectedC : PathConnectedSpace (C.pt (H.seat (H.loc H.zero)))]
  i : E ⟶ Z
  π : N ⟶ Z
  [closedI : IsClosedImmersion i.hom]
  [properπ : IsProper π.hom]
  /-- The two ordered branches at every node. -/
  branch : Bool → (E ⟶ N)
  branch_π : ∀ b, branch b ≫ π = i
  offNodes : ∀ (s : (Sp H.A).pt ℂ) (z : Z.pt s), z ∉ Set.range (i.an s) →
    ∃! y : N.pt s, π.an s y = z
  onNodes : ∀ (s : (Sp H.A).pt ℂ) (e : E.pt s) (y : N.pt s), π.an s y = i.an s e →
    ∃! b : Bool, (branch b).an s e = y
  c : C ⟶ N
  l : J ⟶ N
  o : O ⟶ E
  attach : A ⟶ E
  eQ : SFT.base (Sp H.A) ⟶ E
  eP : SFT.base (Sp H.A) ⟶ E
  hN : ∀ x : (Sp H.A).pt ℂ, IsHomeomorph
    (Sum.elim (fun z : C.pt x => c.an x z) (fun z : J.pt x => l.an x z))
  hE : ∀ x : (Sp H.A).pt ℂ, IsHomeomorph
    (Sum.elim (Sum.elim (Sum.elim (fun z : O.pt x => o.an x z)
      (fun z : A.pt x => attach.an x z))
      (fun z : (SFT.base (Sp H.A)).pt x => eQ.an x z))
      (fun z : (SFT.base (Sp H.A)).pt x => eP.an x z))
  /-- The two branches of a self-node, and the curve and line branches of an attachment. -/
  r : Bool → (O ⟶ C)
  b : A ⟶ C
  k : A ⟶ J
  Q : SFT.base (Sp H.A) ⟶ C
  P : SFT.base (Sp H.A) ⟶ C
  jQ : SFT.base (Sp H.A) ⟶ J
  jP : SFT.base (Sp H.A) ⟶ J
  t : J ⟶ SFT.base (Sp H.A)
  htQ : jQ ≫ t = 𝟙 _
  htP : jP ≫ t = 𝟙 _
  ho : ∀ z, o ≫ branch z = r z ≫ c
  haC : attach ≫ branch true = b ≫ c
  haJ : attach ≫ branch false = k ≫ l
  hQC : eQ ≫ branch true = Q ≫ c
  hQJ : eQ ≫ branch false = jQ ≫ l
  hPC : eP ≫ branch true = P ≫ c
  hPJ : eP ≫ branch false = jP ≫ l

namespace IncidenceSpread

attribute [instance] smoothC projectiveC smoothO projectiveO smoothA projectiveA
  discreteO discreteA connectedC closedI properπ

variable {H : Hall} (K : IncidenceSpread H)

local notation "T" => SFT.base (Sp H.A)

/-- The labelled incidence map of `labelled_incidence`, from the self-nodes, attachments and
the `Q` and `P` rows to the normalization and the joining line. -/
def map : (((Cell.single K.O).plus (Cell.single K.A)).plus (Cell.single T)).plus (Cell.single T) ⟶
    (Cell.single K.C).plus (Cell.single K.J) :=
  Cell.plus.desc
    (Cell.plus.desc
      (Cell.plus.desc
        (Cell.plus.lift (Cell.singleMap (K.r true) - Cell.singleMap (K.r false)) 0)
        (Cell.plus.lift (Cell.singleMap K.b) (-Cell.singleMap K.k)))
      (Cell.plus.lift (Cell.singleMap K.Q) (-Cell.singleMap K.jQ)))
    (Cell.plus.lift (Cell.singleMap K.P) (-Cell.singleMap K.jP))

/-- Contract the joining line to `P`. -/
def contract : (Cell.single K.C).plus (Cell.single K.J) ⟶ Cell.single K.C :=
  Cell.plus.desc (𝟙 (Cell.single K.C)) (Cell.singleMap K.t ≫ Cell.singleMap K.P)

/-- The reduced incidence cone: the `g` of `reduced_span`. -/
def cone : ((Cell.single K.O).plus (Cell.single K.A)).plus (Cell.single T) ⟶ Cell.single K.C :=
  Cell.plus.inl _ (Cell.single T) ≫ K.map ≫ K.contract

/-- Step I.3: `normalization_square` and `labelled_incidence` on the spread. The `Q` row of the
reduced cone is `Q − P`, and on every complex fibre the cone comparison maps are bijective in
Betti cohomology (the second one under the hypotheses on the joining line). -/
theorem incidence [BettiExcision] :
    let α := Cell.plus.desc (Cell.plus.desc
      (Cell.plus.desc (Cell.singleMap K.o) (Cell.singleMap K.attach))
      (Cell.singleMap K.eQ)) (Cell.singleMap K.eP)
    let β := Cell.plus.desc (Cell.singleMap K.c) (Cell.singleMap K.l)
    let d := Cell.singleMap (K.branch true) - Cell.singleMap (K.branch false)
    ∃ (w : α ≫ d = K.map ≫ β) (z : d ≫ Cell.singleMap K.π = 0)
      (s : Cell.plus.fst _ (Cell.single T) ≫ K.cone = K.map ≫ K.contract),
      let u := Cell.coneMap K.map K.cone (Cell.plus.fst _ (Cell.single T)) K.contract s
      let v := Cell.coneMap K.map d α β w ≫ Cell.coneDesc d (Cell.singleMap K.π) z
      Cell.plus.inr ((Cell.single K.O).plus (Cell.single K.A)) (Cell.single T) ≫ K.cone =
        Cell.singleMap K.Q - Cell.singleMap K.P ∧
      ∀ (x : (Sp H.A).pt ℂ) (R : Type) [CommRing R],
        Function.Bijective (Cell.pullB x R 1 v) ∧
        (Function.Surjective (Cell.pullB x R 0 (Cell.singleMap K.t)) →
          Subsingleton ((Cell.single K.J).HB x R 1) →
          Function.Bijective (Cell.pullB x R 1 u)) := by
  have : Algebra.FiniteType ℚ H.A := Algebra.FiniteType.trans (S := H.E) inferInstance inferInstance
  have : LocallyOfFiniteType (Sp.map (algebraMap ℚ H.A)) :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  obtain ⟨hj, he, hsq, hc, hpq, hpj, hb, -⟩ :=
    normalization_square (Sp.map (algebraMap ℚ H.A)) K.i K.π K.branch K.branch_π K.offNodes K.onNodes
  have key := labelled_incidence K.i K.π _ _ he hsq hc _ hpq hb K.c K.l K.o K.attach K.eQ K.eP
    K.hN K.hE K.r K.b K.k K.Q K.P K.jQ K.jP K.t K.htQ K.htP
    (fun z => by rw [hpj]; exact K.ho z) (by rw [hpj]; exact K.haC) (by rw [hpj]; exact K.haJ)
    (by rw [hpj]; exact K.hQC) (by rw [hpj]; exact K.hQJ)
    (by rw [hpj]; exact K.hPC) (by rw [hpj]; exact K.hPJ)
  simp only [hpj] at key
  exact key

end IncidenceSpread

end SectionConjecture.LogBound.PlaneAnchor.Relative

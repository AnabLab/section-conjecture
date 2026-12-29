import OAI.NumberTheory.Transcendence.MixedTate.Nori.JacTransport
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Marking.Functoriality

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing

open AlgebraicGeometry Module
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies Betti
open OAI.NumberTheory.Transcendence.IteratedPeriods.Etale

/-- At the anchor of a hall, a Betti marking and its étale comparison give a leg whose
rational adic cohomology has the Betti rank. -/
private lemma finrank_anchor [BettiMarkingLaws] (K : Hall) {X : Cell (SchFT K.A)}
    (hX : BettiStiff X) (p : ℕ) [Fact p.Prime] (i : ℤ) :
    ∃ l : X.Leg (K.port K.a),
      finrank ℚ (X.HB (K.seat K.a) ℚ i) = finrank ℚ_[p] (l.cell.ET p i) := by
  rw [← K.loc_zero]
  obtain ⟨d, m, -⟩ := BettiMarkingLaws.lattice K hX i
  obtain ⟨b, -⟩ := BettiMarkingLaws.basis p m K.zero ⟨_, _, X.isCart_bc _⟩
  exact ⟨_, by rw [finrank_eq_card_basis (m.b K.zero), finrank_eq_card_basis b]⟩

/-- Étale transport between two legs gives equal rational adic ranks. -/
private lemma finrank_leg {K : Hall} {X : Cell (SchFT K.A)} (hX : LisseCohomology X)
    (p : ℕ) [Fact p.Prime] (i : ℤ) {y z : (Sp K.A).GeomPt} (l : X.Leg y) (r : X.Leg z) :
    finrank ℚ_[p] (l.cell.ET p i) = finrank ℚ_[p] (r.cell.ET p i) := by
  obtain ⟨g⟩ := EtSite.path_nonempty y z
  exact (Deep.ATower.Hom.ratEquiv (hX.transportTower p i l r g)
    fun _ => (hX.transportHet _ i l r g).bijective).finrank_eq

/-- Every complex point of a hall has the Betti ranks of the anchor: re-anchor the hall at
the point and compare both anchors through rational adic cohomology. -/
private lemma finrank_point [BettiMarkingLaws] {H : Hall} {X : Cell (SchFT H.A)}
    (hX : BettiStiff X) (x : H.Pt) (i : ℤ) :
    finrank ℚ (X.HB (H.seat x) ℚ i) = finrank ℚ (X.HB (H.seat H.a) ℚ i) := by
  obtain ⟨l, hl⟩ := finrank_anchor { H with a := x } hX 2 i
  obtain ⟨r, hr⟩ := finrank_anchor H hX 2 i
  exact hl.trans ((finrank_leg (BettiMarkingLaws.sound H hX).toLisseCohomology 2 i l r).trans
    hr.symm)

/-- Move connectedness from the distinguished fibre to every complex
point of the base using the degree-zero Betti system. The same argument
identifies the size of the component block. C2.5 of #2721, trperiod,
Lemma `lem:gen`. -/
theorem connected_marks [BettiMarkingLaws] {H : Hall} (C : SchFT H.A)
    (h : BettiStiff (Cell.single C))
    [PathConnectedSpace (C.pt (H.seat (H.loc H.zero)))] (x : H.Pt) :
    PathConnectedSpace (C.pt (H.seat x)) ∧
    finrank ℚ ((Cell.single C).HB (H.seat x) ℚ 1) =
      finrank ℚ ((Cell.single C).HB (H.seat (H.loc H.zero)) ℚ 1) := by
  have key (i : ℤ) : finrank ℚ ((Cell.single C).HB (H.seat x) ℚ i) =
      finrank ℚ ((Cell.single C).HB (H.seat (H.loc H.zero)) ℚ i) := by
    rw [H.loc_zero]
    exact finrank_point h x i
  refine ⟨?_, key 1⟩
  have h1 : finrank ℚ (cohom ℚ (C.pt (H.seat x)) 0) = 1 := by
    rw [← (Cell.singleB (H.seat x) ℚ 0 C).finrank_eq, key 0,
      (Cell.singleB (H.seat (H.loc H.zero)) ℚ 0 C).finrank_eq,
      ← (constEquiv _ ℚ ℚ).finrank_eq, finrank_self]
  have : Nonempty (C.pt (H.seat x)) := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have : Subsingleton (cohom ℚ (C.pt (H.seat x)) 0) :=
      ⟨fun _ _ => value_ext fun y => isEmptyElim y⟩
    rw [finrank_zero_of_subsingleton] at h1
    exact zero_ne_one h1
  have : FiniteDimensional ℚ (cohom ℚ (C.pt (H.seat x)) 0) :=
    Module.finite_of_finrank_eq_succ h1
  let f := (constClass (A := ℚ) (C.pt (H.seat x))).toRatLinearMap
  have hinj : Function.Injective f := constClass_injective
  have hsurj : Function.Surjective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [finrank_self, h1])).mp hinj
  exact pathConnectedSpace_iff_Hzero.mpr ⟨hinj, hsurj⟩

end SectionConjecture.LogBound.PlaneAnchor.Smoothing

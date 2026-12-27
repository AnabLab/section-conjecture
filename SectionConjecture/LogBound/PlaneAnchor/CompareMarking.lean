import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Marking.Systems

/-!
# A common arithmetic transport for the incidence cone and singular fibre

This file proves C2.16–17 of the plan on issue #2721, as specified in issue #3166:
the marking on the reduced incidence cone transfers to the full cone and singular fibre
with the same arithmetic transport.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative

open AlgebraicGeometry CategoryTheory Module
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies
open OAI.NumberTheory.Transcendence.IteratedPeriods.Etale

namespace CompareMarking

/-- Pullback equality at one mark extends along paths to every mark. -/
lemma pull_eq [BettiMarkingLaws] [ConnectingMapLaws]
    {H : Hall} {n : Type} {W X : Cell (SchFT H.A)} {i : ℤ}
    (u : W ⟶ X) (hW : BettiStiff W) (hX : BettiStiff X)
    (m : Marking H n X i) (w : Marking H n W i) (s₀ : H.Mark)
    (h₀ : ∀ j, Cell.pullB (H.seat (H.loc s₀)) ℚ i u (m.b s₀ j) = w.b s₀ j) :
    ∀ s j, Cell.pullB (H.seat (H.loc s)) ℚ i u (m.b s j) = w.b s j := by
  intro s j
  let q : Path.Homotopic.Quotient s₀ s := .mk (PathConnectedSpace.somePath _ _)
  have e := ConnectingMapLaws.pull_top u ℚ i hW hX
    (q.map (H.seat.comp H.loc)) (m.b s₀ j)
  change hW.tr ℚ i (q.map (H.seat.comp H.loc))
      (Cell.pullB (H.seat (H.loc s₀)) ℚ i u (m.b s₀ j)) =
    Cell.pullB (H.seat (H.loc s)) ℚ i u
      (hX.tr ℚ i (q.map (H.seat.comp H.loc)) (m.b s₀ j)) at e
  rw [h₀ j, BettiMarkingLaws.move hW w q j, BettiMarkingLaws.move hX m q j] at e
  exact e.symm

/-- Cartesian geometric fibres give compatible legs for a cohomology pullback. -/
def routes {H : Hall} {W X : Cell (SchFT H.A)} (u : W ⟶ X) (s : H.Mark) :
    ShearRoutes u (H.port (H.loc s)) :=
  ⟨⟨_, _, W.isCart_bc _⟩, ⟨_, _, X.isCart_bc _⟩, _, Cell.Along.comm_bc ..⟩

/-- Rationalization preserves a commuting square of adic towers. -/
lemma rat_square {p : ℕ} [Fact p.Prime] {A B C D : Deep.ATower p}
    (f : A.Hom B) (g : C.Hom D) (r : A.Hom C) (s : B.Hom D)
    (h : s.comp f = g.comp r) (v : A.Rat) :
    s.rat (f.rat v) = g.rat (r.rat v) := by
  have e := (Deep.ATower.Hom.comp_rat s f).symm.trans
    ((congrArg Deep.ATower.Hom.rat h).trans (Deep.ATower.Hom.comp_rat g r))
  exact DFunLike.congr_fun e v

/-- A commuting rationalized square transports any pair of identified vectors. -/
lemma rat_square_marked {p : ℕ} [Fact p.Prime] {A B C D : Deep.ATower p}
    (f : A.Hom B) (g : C.Hom D) (r : A.Hom C) (s : B.Hom D)
    (h : s.comp f = g.comp r) (v : A.Rat) (w : B.Rat) (hv : f.rat v = w) :
    g.rat (r.rat v) = s.rat w :=
  (rat_square f g r s h v).symm.trans (congrArg s.rat hv)

/-- A commuting comparison identifies matrices in the same independent output family. -/
lemma matrix_eq {K : Type*} [CommRing K] {n : Type*} [Fintype n]
    {A B C D : Type*} [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    [AddCommGroup C] [Module K C] [AddCommGroup D] [Module K D]
    {M N : Matrix n n K} {x : n → A} {y : n → B} {z : n → C} {w : n → D}
    (r : A →ₗ[K] B) (f : B →ₗ[K] D) (s : C →ₗ[K] D)
    (hr : Expresses M (r ∘ x) y) (hs : Expresses N (s ∘ z) w)
    (hf : ∀ j, f (y j) = w j) (he : ∀ j, f (r (x j)) = s (z j))
    (hw : LinearIndependent K w) : M = N :=
  ((hr.map f).congr he hf).unique hs hw

/-- The marked vectors agree under the rational étale pullback. -/
lemma et_pull [ConnectingMapLaws]
    {p : ℕ} [Fact p.Prime] {H : Hall} {n : Type}
    {W X : Cell (SchFT H.A)} {i : ℤ} (u : W ⟶ X)
    {m : Marking H n X i} {w : Marking H n W i}
    (s : H.Mark) (a : ShearRoutes u (H.port (H.loc s)))
    (hb : ∀ j, Cell.pullB (H.seat (H.loc s)) ℚ i u (m.b s j) = w.b s j) (j : n) :
    (a.pull p i).rat (m.et p s a.r j) = w.et p s a.l j := by
  exact ((ConnectingMapLaws.pull_cmp p i a).rational (m.b s j)).trans
    (congrArg (a.l.arrow.etLift p i (Cell.pt_idC _)) (hb j))

/-- The rational étale marked family is linearly independent. -/
lemma et_independent [BettiMarkingLaws]
    {p : ℕ} [Fact p.Prime] {H : Hall} {n : Type}
    {W : Cell (SchFT H.A)} {i : ℤ} (w : Marking H n W i)
    (t : H.Mark) (a : W.Leg (H.port (H.loc t))) :
    LinearIndependent ℚ_[p] (w.et p t a) := by
  obtain ⟨b, hb, _⟩ := BettiMarkingLaws.basis p w t a
  exact FormsBasis.linearIndependent ⟨b, hb⟩

/-- The defining transport equation expressed as a matrix relation. -/
lemma tr_expresses {p : ℕ} [Fact p.Prime] {H : Hall} {n : Type}
    [DecidableEq n] [Fintype n] {X : Cell (SchFT H.A)} {i : ℤ}
    {m : Marking H n X i} {R : ArithmeticSystem p H n}
    (h : m.DefinesArithmeticTransport R) (s t : H.Mark)
    (q : H.Route (H.loc s) (H.loc t))
    (l : X.Leg (H.port (H.loc s))) (r : X.Leg (H.port (H.loc t))) :
    Expresses (R.tr s t q).val
      ((h.ready.transportTower p i l r q).rat ∘ m.et p s l) (m.et p t r) :=
  ⟨h.tr s t q l r⟩

set_option maxHeartbeats 400000 in
/-- Transported marked vectors agree under pullback on each arithmetic route. -/
lemma transport_vectors [ConnectingMapLaws]
    {p : ℕ} [Fact p.Prime] {H : Hall} {n : Type}
    {W X : Cell (SchFT H.A)} {i : ℤ} (u : W ⟶ X)
    {m : Marking H n X i} {w : Marking H n W i}
    (hW : LisseCohomology W) (hX : LisseCohomology X)
    (s t : H.Mark) (q : H.Route (H.loc s) (H.loc t))
    (a : ShearRoutes u (H.port (H.loc s))) (b : ShearRoutes u (H.port (H.loc t)))
    (hb : ∀ j, Cell.pullB (H.seat (H.loc s)) ℚ i u (m.b s j) = w.b s j) (j : n) :
    (b.pull p i).rat ((hX.transportTower p i a.r b.r q).rat (m.et p s a.r j)) =
      (hW.transportTower p i a.l b.l q).rat (w.et p s a.l j) :=
  rat_square_marked (a.pull p i) (b.pull p i)
    (hX.transportTower p i a.r b.r q) (hW.transportTower p i a.l b.l q)
    (ConnectingMapLaws.pull_ar p i hW hX q a b)
    (m.et p s a.r j) (w.et p s a.l j) (et_pull u s a hb j)

set_option maxHeartbeats 400000 in
/-- Pullback equality of markings identifies every arithmetic transport matrix. -/
lemma tr_eq [BettiMarkingLaws] [ConnectingMapLaws]
    {p : ℕ} [Fact p.Prime] {H : Hall} {n : Type} [DecidableEq n] [Fintype n]
    {W X : Cell (SchFT H.A)} {i : ℤ} (u : W ⟶ X)
    (a : (s : H.Mark) → ShearRoutes u (H.port (H.loc s)))
    {m : Marking H n X i} {w : Marking H n W i}
    {R S : ArithmeticSystem p H n}
    (hR : m.DefinesArithmeticTransport R) (hS : w.DefinesArithmeticTransport S)
    (hb : ∀ s j, Cell.pullB (H.seat (H.loc s)) ℚ i u (m.b s j) = w.b s j)
    (s t : H.Mark) (q : H.Route (H.loc s) (H.loc t)) :
    (R.tr s t q).val = (S.tr s t q).val := by
  let r := hR.ready.transportTower p i (a s).r (a t).r q
  let z := hS.ready.transportTower p i (a s).l (a t).l q
  exact matrix_eq r.rat ((a t).pull p i).rat z.rat
    (tr_expresses hR s t q (a s).r (a t).r) (tr_expresses hS s t q (a s).l (a t).l)
    (et_pull u t (a t) (hb t))
    (transport_vectors u hS.ready hR.ready s t q (a s) (a t) (hb s))
    (et_independent w t (a t).l)

/-- Markings identified by pullback define the same arithmetic system, including shifts. -/
lemma transport_eq [BettiMarkingLaws] [ConnectingMapLaws]
    {p : ℕ} [Fact p.Prime] {H : Hall} {n : Type} [DecidableEq n] [Fintype n]
    {W X : Cell (SchFT H.A)} {i : ℤ} (u : W ⟶ X)
    (a : (s : H.Mark) → ShearRoutes u (H.port (H.loc s)))
    {m : Marking H n X i} {w : Marking H n W i}
    {R S : ArithmeticSystem p H n}
    (hR : m.DefinesArithmeticTransport R) (hS : w.DefinesArithmeticTransport S)
    (hb : ∀ s j, Cell.pullB (H.seat (H.loc s)) ℚ i u (m.b s j) = w.b s j) :
    R = S := by
  apply Score.rod_ext
  funext s t q
  exact Units.ext (tr_eq u a hR hS hb s t q)

end CompareMarking

/-- In C2, W is the full incidence cone, X the contraction to P and Z the
singular fibre. Only X needs a period frame. Its Q − P entry retains
F_J(j_Q) − F_J(j_P) from the line primitive and uses −δ(1) as positive
generator on Q → P. This result transfers the supplied marking. -/
theorem compare_marking [BettiMarkingLaws] [ConnectingMapLaws]
    {H : Hall} {n : Type} [DecidableEq n] [Fintype n]
    {W X Z : Cell (SchFT H.A)} (u : W ⟶ X) (v : W ⟶ Z)
    (hW : BettiStiff W) (hX : Compatible X) (hZ : BettiStiff Z)
    {m : Marking H n X 1} {d : Basis n H.A (X.HN 1)} {P : Panel 2 H n}
    (hp : m.DefinesPeriodFrame d P) (s₀ : H.Mark)
    (hu : Function.Bijective (Cell.pullB (H.seat (H.loc s₀)) ℚ 1 u))
    (hv : Function.Bijective (Cell.pullB (H.seat (H.loc s₀)) ℚ 1 v)) :
    ∃ (w : Marking H n W 1) (k : Marking H n Z 1),
      w.DefinesArithmeticTransport P.toArithmeticSystem ∧
      k.DefinesArithmeticTransport P.toArithmeticSystem ∧
      ∀ s i, Cell.pullB (H.seat (H.loc s)) ℚ 1 u (m.b s i) = w.b s i ∧
        Cell.pullB (H.seat (H.loc s)) ℚ 1 v (k.b s i) = w.b s i := by
  let eu := LinearEquiv.ofBijective (Cell.pullB (H.seat (H.loc s₀)) ℚ 1 u) hu
  let ev := LinearEquiv.ofBijective (Cell.pullB (H.seat (H.loc s₀)) ℚ 1 v) hv
  let bW := (m.b s₀).map eu
  obtain ⟨w, hw, _⟩ := BettiMarkingLaws.marking hW s₀ bW
  let bZ := bW.map ev.symm
  obtain ⟨k, hk, _⟩ := BettiMarkingLaws.marking hZ s₀ bZ
  have huw : ∀ s j, Cell.pullB (H.seat (H.loc s)) ℚ 1 u (m.b s j) = w.b s j := by
    apply CompareMarking.pull_eq u hW (BettiMarkingLaws.solid hX) m w s₀
    intro j
    rw [hw]
    exact (Basis.map_apply (m.b s₀) eu j).symm
  have hvw : ∀ s j, Cell.pullB (H.seat (H.loc s)) ℚ 1 v (k.b s j) = w.b s j := by
    apply CompareMarking.pull_eq v hW hZ k w s₀
    intro j
    rw [hk, hw]
    exact ev.apply_symm_apply (bW j)
  obtain ⟨R, hR, _⟩ := BettiMarkingLaws.rod 2 hW w
  obtain ⟨S, hS, _⟩ := BettiMarkingLaws.rod 2 hZ k
  have eR : P.toArithmeticSystem = R :=
    CompareMarking.transport_eq u (CompareMarking.routes u)
      hp.toDefinesArithmeticTransport hR huw
  have eS : S = R :=
    CompareMarking.transport_eq v (CompareMarking.routes v) hS hR hvw
  exact ⟨w, k, eR.symm ▸ hR, (eS.trans eR.symm) ▸ hS, fun s j ↦ ⟨huw s j, hvw s j⟩⟩

end SectionConjecture.LogBound.PlaneAnchor.Relative

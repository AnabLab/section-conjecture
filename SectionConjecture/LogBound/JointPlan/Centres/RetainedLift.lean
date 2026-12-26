import SectionConjecture.LogBound.JointPlan.Centres.Lift
import SectionConjecture.LogBound.JointPlan.Centres.PairedDisplays

/-!
# Both centre calculations on one retained lift

Lemma 17.1, trrank 200–227 and 268–287. Keep the ordinary test at
the selected embedding, the locations with their common scale and
the flags of both extensions on the same matrices that give the
display bounds. Use a fixed reference lift to compare Hodge records.
The two integral shifts are supplied later for the whole population.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.JointPlan.Centres

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows
open OAI.AlgebraicGeometry.ZilberPink Nonstandard Grid ValuedLattice
open scoped Alphabet
open FlagInterpolation MarkedWires Restriction MeasuredFlags Filter Topology

variable {W I X O : FI} {h d R : ℕ} {b : CentralBand}
  (c a : WireSide W h d R b) (B : Scales.Band) (energy : ℝ)

/-- The geometric fields of a pair that can be selected on this
lift, before specifying the two integral shifts. The arithmetic
bound uses `u`, while the reduced presentations use `w`. -/
structure LiftMatrices.CentresAt (w u : ℕ) (z : LiftMatrices W I X O h d R) where
  ordinary : OrdinaryAt B u R z.data.jets.ordinary z.data.jets.ordinaryEquationColumn
    z.data.jets.embedding
  main : Location z.data false
  arc : Location z.data true
  scales : main.inputScale = arc.inputScale
  E : Extension main
  E' : Extension arc
  conv : Conversion E (z.mainDisplay c energy w).activeBound
  cm : CentralFlags (c.presentation I X O w) E (z.mainDisplay c energy w)
    energy (c.kernelMarker energy)
  ca : CentralFlags (a.presentation I X O w) E' (z.arcDisplay a energy w)
    energy (a.kernelMarker energy)

namespace WireSide

open MarkedSystems.FormalFlags

/-- The scalar part of the long list. This includes the independent copy of D,
the equations, and the same scalar columns as the short list. -/
abbrev LongScalar (Z : Systems) :=
  (Z.duplicate.α ⊕ Z.equations.α) ⊕ Z.shape.shared.α

/-- Put all the moving columns first, before any restriction or quotient. -/
def listOrder (Z : Systems) : Z.moving.α ⊕ LongScalar Z ≃ ListIndex Z.shape :=
  (Equiv.sumAssoc _ _ _).symm.trans
    (Equiv.sumCongr (Equiv.sumAssoc _ _ _).symm (Equiv.refl _))

/-- The full preimage of a flag under the coordinate change. -/
def uncut (Z : Systems) (F : Tape ℂ (ListIndex Z.shape)) :
    Tape ℂ (Z.moving.α ⊕ LongScalar Z) :=
  let e : (Z.moving.α ⊕ LongScalar Z → ℂ) →ₗ[ℂ] (ListIndex Z.shape → ℂ) :=
    { toFun := fun v => v ∘ (listOrder Z).symm
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  fun r => (F r).comap e

/-- The direct sum on arbitrary inputs is equivalent to two independent tests
in the coordinates of the original basis. In particular this tests the forgotten
columns and does not restrict the duplicate D to agree with the moving list. -/
theorem uncut_eq_plus_iff (Z : Systems) (U : FlagMatrix Z.shape)
    (M : Tape ℂ Z.moving.α) (A : Tape ℂ (LongScalar Z)) :
    uncut Z U.tape = ModuleFlag.plus M A ↔
      ∀ r v, U.passes r (v ∘ (listOrder Z).symm) ↔
        v ∘ Sum.inl ∈ M r ∧ v ∘ Sum.inr ∈ A r := by
  have h (r : ℤ) (v : Z.moving.α ⊕ LongScalar Z → ℂ) :
      v ∈ uncut Z U.tape r ↔ U.passes r (v ∘ (listOrder Z).symm) :=
    U.mem_iff _ _
  constructor
  · intro e r v
    rw [← h, e]
    rfl
  · intro e
    funext r
    apply Submodule.ext
    intro v
    exact (h r v).trans (e r v)

/-- Restriction to the second list keeps exactly the shared scalar flag. This
is the pullback used by `ProbeProducts.shortPoint`, including the two inputs. -/
theorem short_of_uncut (Z : Systems) {F : Tape ℂ (ListIndex Z.shape)}
    {M : Tape ℂ Z.moving.α} {A : Tape ℂ (LongScalar Z)}
    (hF : uncut Z F = ModuleFlag.plus M A) :
    FlagInterpolation.pull (Groups.matInr Z.shape.extra.α Z.shape.shared.α ℂ) F =
      FlagInterpolation.pull (Groups.matInr (Z.duplicate.α ⊕ Z.equations.α) Z.shape.shared.α ℂ) A := by
  funext r
  apply Submodule.ext
  intro v
  simp only [FlagInterpolation.pull, Submodule.mem_comap, Matrix.mulVecLin_apply,
    Groups.matInr_mulVec]
  let y : LongScalar Z → ℂ := Sum.elim 0 v
  let x : Z.moving.α ⊕ LongScalar Z → ℂ := Sum.elim 0 y
  have he : x ∘ (listOrder Z).symm = Sum.elim (0 : Z.shape.extra.α → ℂ) v := by
    funext j
    rcases j with ((j | j) | j) | j <;> rfl
  rw [← he]
  change x ∈ uncut Z F r ↔ y ∈ A r
  rw [hF]
  change ((0 : Z.moving.α → ℂ) ∈ M r ∧ y ∈ A r) ↔ _
  simp

local notation "Z₀" => systems W h d R I X O

/-- Data to retain for the comparison of the ordinary product with the marked
states (trmark 7–63). Both flags are equalities on the entire ambient list.
The scalar flags on the short list are their restrictions to the shared columns. -/
structure RawBlocks (M : Matrices W I X O h d R) where
  activeMoving : Tape ℂ W.α
  activeScalar : Tape ℂ (LongScalar Z₀)
  dormantMoving : Tape ℂ W.α
  dormantScalar : Tape ℂ (LongScalar Z₀)
  active : uncut Z₀ M.first.tape = ModuleFlag.plus activeMoving activeScalar
  dormant : uncut Z₀ M.second.tape = ModuleFlag.plus dormantMoving dormantScalar

variable {H : Ranks.Hodge h d R} (A : HodgeData (systems W h d R I X O).shape H)
  (energy : ℝ) (w : ℕ) {M : Matrices W I X O h d R}

/-- Markers of the scalar list before identifying the two D blocks. -/
def longScalarMarker : LongScalar Z₀ → ℝ :=
  Sum.elim (Sum.elim (fun z => columnMarker R energy (.inr z))
    (fun _ => 200 * (R : ℝ) + energy)) (scalarMarker A energy)

/-- The two direct sums and the marker identity hold on the very display
used for transfer, at the same wire label and with the twist on all of W. -/
theorem RawBlocks.display (q : RawBlocks M) :
    let D := c.display A energy w M
    uncut Z₀ D.active = ModuleFlag.plus q.activeMoving q.activeScalar ∧
    uncut Z₀ D.dormant = ModuleFlag.plus q.dormantMoving q.dormantScalar ∧
    D.marker ∘ listOrder Z₀ =
      Sum.elim (twistMarker R energy M.moving) (longScalarMarker A energy) := by
  refine ⟨q.active, q.dormant, ?_⟩
  funext j
  rcases j with j | ((j | j) | j) <;> rfl

end WireSide

/-- One choice of both centres and of both full direct sums per lift.
Use `Nonempty (Σ q : z.Nomination …, extra i x z q)` for `keep i x z` to
retain the resets of all markings to the same nominated centres. -/
structure LiftMatrices.Nomination (w u : ℕ) (z : LiftMatrices W I X O h d R) where
  centres : z.CentresAt c a B energy w u
  common : WireSide.RawBlocks z.common
  arc : WireSide.RawBlocks z.arc

variable {S E K : Type} [CommRing S] [CommRing E] [Algebra S E]
  [Field K] [IsAlgClosed K] [CharZero K] [Algebra.IsAlgebraic ℚ K]
  [Module.Free S E] [Module.Finite S E] [Algebra.Etale S E] [Nontrivial E]
  (P : LiftPairing (S := S) E K) (v : ℕ → K →+* ℂ)
  (w u : ℕ → ℕ) (σ : ℕ → ℝ) (C : ℝ) (n : ℕ)

/-- Require one Hodge record across the selected representatives.
Keep any other tests of these same matrices available to the caller. -/
def LiftPairing.centreTest (H : Ranks.Hodge h d R)
    (keep : ∀ i, P.Γ i → LiftMatrices W I X O h d R → Prop)
    (i : ℕ) (x : P.Γ i) (z : LiftMatrices W I X O h d R) : Prop :=
  z.H = H ∧ Nonempty (z.CentresAt c a B energy (w i) (u i)) ∧ keep i x z

/-- The moving cuts, two block identifications and orientations
required to compute the flags of this side. -/
def WireSide.Blocks {H : Ranks.Hodge h d R}
    {A : HodgeData (systems W h d R I X O).shape H} {arc : Bool}
    {p : Location A arc} (F : Extension p) (w : ℕ) (M : WireSide.Matrices W I X O h d R) :
    Prop :=
  c.basis.MovingCuts M.moving c.forgotten ∧
    (∃ G J, BlockTests (c.presentation I X O w) F M.first M.second G J) ∧
    M.first.Exhibits (c.presentation I X O w) arc ∧
    M.second.Exhibits (c.presentation I X O w) arc

/-- Compare the two forgotten bases before the common Tate shift.
The active and dormant tapes contribute separately. -/
def WireSide.sameKernel (w : ℕ) (M N : WireSide.Matrices W I X O h d R) : Prop :=
  let p := c.presentation I X O w
  let q := a.presentation I X O w
  Fintype.card c.source.forgotten.α = Fintype.card a.source.forgotten.α ∧
  (∑ j, c.forgotten j) = (∑ j, a.forgotten j) ∧
  ht (p.kernel M.first.tape) = ht (q.kernel N.first.tape) ∧
  ht (p.kernel M.second.tape) = ht (q.kernel N.second.tape)

/-- The common shift contributes the same amount to both sides
because the two bases have equal size. Hence the raw kernel lengths
agree for every endpoint and active fraction. -/
theorem WireSide.sameKernel.raw (w : ℕ) {H : Ranks.Hodge h d R}
    (A : HodgeData (systems W h d R I X O).shape H)
    (M N : WireSide.Matrices W I X O h d R) (h : c.sameKernel a w M N) (r η : ℝ) :
    (c.presentation I X O w).rawLength (c.display A energy w M) (c.kernelMarker energy) r η =
      (a.presentation I X O w).rawLength (a.display A energy w N) (a.kernelMarker energy) r η := by
  obtain ⟨hcard, hsum, h₁, h₂⟩ := h
  change RankTests.gross (c.kernelMarker energy)
    ((c.presentation I X O w).kernel M.first.tape)
    ((c.presentation I X O w).kernel M.second.tape) r η =
    RankTests.gross (a.kernelMarker energy)
    ((a.presentation I X O w).kernel N.first.tape)
    ((a.presentation I X O w).kernel N.second.tape) r η
  simp only [RankTests.gross, WireSide.kernelMarker, twistMarker, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, hcard, hsum, h₁, h₂]

open LiftPairing

omit [IsAlgClosed K] [Module.Free S E] [Module.Finite S E] [Algebra.Etale S E] [Nontrivial E] in
/-- Use an ordinary certificate on the identified equation columns.
This form accepts the certificate transported from the cleared list,
even when its row order differs from that of the Hodge jets. -/
theorem available_of_ordinary
    (keep : ∀ i, P.Γ i → LiftMatrices W I X O h d R → Prop)
    (i : ℕ) (x : P.Γ i) {H : Ranks.Hodge h d R}
    (A : HodgeData (systems W h d R I X O).shape H)
    (hA : A.jets.atPlace (place v i) ∧ OrdinaryAt B (u i) R A.jets.ordinary
      A.jets.ordinaryEquationColumn A.jets.embedding) :
  ∀ (p : Location A false) (q : Location A true) (_ : p.inputScale = q.inputScale)
    (F : Extension p) (G : Extension q) (M N : WireSide.Matrices W I X O h d R),
  let z : LiftMatrices W I X O h d R := ⟨_, A, M, N⟩
  Conversion F (z.mainDisplay c energy (w i)).activeBound →
  c.Blocks F (w i) M → a.Blocks G (w i) N →
  M.Bounded A energy (u i) (σ i) C n b.radius →
  N.Bounded A energy (u i) (σ i) C n b.radius →
  c.sameKernel a (w i) M N → keep i x z →
  P.available c a v energy w u σ C n
    (P.centreTest c a B energy w u H keep) i x z := by
  obtain ⟨hp, ord⟩ := hA
  intro p q heq F G M N z conv hM hN bm bn hk ht
  refine ⟨hp, ⟨bm, bn, ?_⟩, rfl, ?_, ht⟩
  · exact WireSide.sameKernel.raw c a energy (w i) A M N hk
  · obtain ⟨mc, ⟨_, _, hc⟩, ec, dc⟩ := hM
    obtain ⟨ma, ⟨_, _, ha⟩, ea, da⟩ := hN
    exact ⟨⟨ord, p, q, heq, F, G, conv,
      c.centralFlags A energy (w i) M mc hc ec dc,
      a.centralFlags A energy (w i) N ma ha ea da⟩⟩

attribute [local instance] PriceRows.Minors.field PriceRows.Minors.number PriceRows.Minors.finite
variable {e : Even h} {v₀ : Place}
  (ref : LiftGeometry (systems W h d R I X O).shape e R v₀)
  (l base eqs X₀ out : ℝ)

omit [IsAlgClosed K] [Module.Free S E] [Module.Finite S E] [Algebra.Etale S E] [Nontrivial E] in
/-- Pass the joint arithmetic test at the actual embedding to the two
display calculations. The active conversion uses the supplied bound
on the moving display. Both sets of flags refer to the same jets. -/
theorem available_of_retained :
  ∀ (keep : ∀ i, P.Γ i → LiftMatrices W I X O h d R → Prop)
    (i : ℕ) (x : P.Γ i)
    (g : LiftGeometry (systems W h d R I X O).shape e R (place v i))
    (r : ref.chart.SameRanks g.chart) (ho : g.omitted d = ref.omitted d) (hR : 0 < R)
    (incl : K →+* qbar) (τ : qbar →+* ℂ) (_ : τ.comp incl = v i),
  let A := ref.data g d l base eqs X₀ out r ho hR
  let t := MarkedPivots.test (k := K) (show _ → K from A.jets.ordinary)
    (show _ → MvPolynomial _ K from A.jets.ordinaryEquationColumn) incl R
  τ.comp t.ι ∈ RowTests.ordinary t.val ((u i : ℝ) ^ (B.α + 10 * B.upper)) →
  ∀ (p : Location A false) (q : Location A true) (_ : p.inputScale = q.inputScale)
    (F : Extension p) (G : Extension q) (M N : WireSide.Matrices W I X O h d R),
  let z : LiftMatrices W I X O h d R := ⟨_, A, M, N⟩
  Conversion F (z.mainDisplay c energy (w i)).activeBound →
  c.Blocks F (w i) M → a.Blocks G (w i) N →
  M.Bounded A energy (u i) (σ i) C n b.radius →
  N.Bounded A energy (u i) (σ i) C n b.radius →
  c.sameKernel a (w i) M N → keep i x z →
  P.available c a v energy w u σ C n
    (P.centreTest c a B energy w u (ref.hodge d l base eqs X₀ out) keep) i x z := by
  intro keep i x g r ho hR incl τ he A t hgood
  have ord : OrdinaryAt B (u i) R (show _ → K from A.jets.ordinary)
      (show _ → MvPolynomial _ K from A.jets.ordinaryEquationColumn) (τ.comp incl) :=
    OrdinaryAt.of_retained incl τ hgood
  rw [he] at ord
  exact available_of_ordinary c a B energy P v w u σ C n keep i x A
    ⟨ref.atPlace_data g d l base eqs X₀ out r ho hR, ord⟩

/-- The two integral cutoff tests in the conclusion of the simultaneous
shift construction, on the same lift and before slot selection. -/
def Presentations.LiftsAt {w : ℕ → ℕ} {S : MarkedWires.Shape} {f : Frame S h d}
    (p : Presentations f w R) (i : ℕ) (x : f.Γ i) : Prop :=
  ∀ j, (p.main i).vector (fun b => (p.mainShift i j b : ℂ)) (unitP j) (unitD j)
      0 0 0 0 0 ∈ cutoff (f.mainFlags i x).marker (columnMarker R p.energy j) ∧
    (p.arc i).vector (fun b => (p.arcShift i j b : ℂ)) (unitP j) (unitD j)
      0 0 0 0 0 ∈ cutoff (f.arcFlags i x).marker (columnMarker R p.energy j)

namespace LiftPairing

variable (T : ∀ i, P.Γ i → Option (LiftMatrices W I X O h d R))
  (D : ∀ i, P.Γ i → Reference h d → ℝ)
  (torsion : ∀ i, (a.polynomial (w i)).c = 0)
  (m : ℕ → Request h d ⊕ Coeff h d R → c.source.forgotten.α → ℤ)
  (m' : ℕ → Request h d ⊕ Coeff h d R → a.source.forgotten.α → ℤ)

local notation "chosen" => P.pairedFrame c a v energy w u σ C n T D

/-- Present the two reductions using the original saturated bases.
Shifts belong to the two integral diagrams, independent of the lift. -/
abbrev pairedPresentations : Presentations chosen w R :=
  (chosen).presentations w
    (c.basis.integral I X O b.band c.polynomial w)
    (a.basis.integral I X O b.band a.polynomial w) torsion
    (c.kernelMarker energy) (a.kernelMarker energy) energy m m'

local notation "forms" => P.pairedPresentations c a energy v w u σ C n T D torsion m m'

variable {H : Ranks.Hodge h d R}
  {keep : ∀ i, P.Γ i → LiftMatrices W I X O h d R → Prop}

/-- Construct the pair from *specified* centres on this lift. A caller
can retain a dependent witness on these centres in `keep`, for example
the full direct sum of the two blocks and the reset of every marking
to this same nomination. Both locations and extensions here are
definitionally those of `q`. No choice is made inside a marking. -/
def pairAtOfCentres {i : ℕ} {x : P.Γ i} {z : LiftMatrices W I X O h d R}
    (hz : T i x = some z) (hv : z.data.jets.atPlace (place v i))
    (hvalid : z.Valid c a energy (w i) (u i) (σ i) C n)
    (q : z.CentresAt c a B energy (w i) (u i)) (hs : (forms).LiftsAt i x) :
    PairAt forms B u z.H i x :=
  let h := P.pairedFrame_at c a v energy w u σ C n T D hz
  { data := z.data
    place := h.2.2.symm ▸ hv
    ordinary := q.ordinary
    main := q.main
    arc := q.arc
    scales := q.scales
    commonExtension := q.E
    arcExtension := q.E'
    conversion := by rw [h.1]; exact q.conv
    commonFlags := by rw [h.1]; exact q.cm
    arcFlags := by rw [h.2.1]; exact q.ca
    kernel := by rw [h.1, h.2.1]; exact hvalid.kernel
    commonLift := fun j => (hs j).1
    arcLift := fun j => (hs j).2 }

/-- Select once per retained lift, before any request or marking. The extra
data can identify the two summands on the original bands, retain the scalar
endpoints and specify the resets to this nomination for every marking.
Use the `centres` of the first projection for `pairAtOfCentres`. -/
def nominated
    (extra : ∀ i, P.Γ i → (z : LiftMatrices W I X O h d R) →
      z.Nomination c a B energy (w i) (u i) → Type*)
    (ht : ∀ i x z, T i x = some z → P.centreTest c a B energy w u H
      (fun i x z => Nonempty (Σ q, extra i x z q)) i x z)
    {i : ℕ} {x : P.Γ i} {z : LiftMatrices W I X O h d R} (hz : T i x = some z) :
    Σ q, extra i x z q :=
  Classical.choice (ht i x z hz).2.2

/-- Recover the geometric witnesses on a good lift, at the two
displays already installed in the frame. Use the very same Hodge
record and the very same shifts as for the other lifts. -/
theorem pairAt_of_centreTest
    (ht : ∀ i x z, T i x = some z → P.centreTest c a B energy w u H keep i x z)
    {i : ℕ} {x : P.Γ i} (hx : x ∈ (chosen).good i) (hs : (forms).LiftsAt i x) :
    Nonempty (PairAt forms B u H i x) := by
  obtain ⟨z, hz, hv, hvalid⟩ := (P.mem_pairedFrame_good c a v energy w u σ C n T D i x).mp hx
  obtain ⟨hH, ⟨q⟩, _⟩ := ht i x z hz
  subst H
  exact ⟨P.pairAtOfCentres c a B energy v w u σ C n T D torsion m m' hz hv hvalid q hs⟩

end LiftPairing

end
end SectionConjecture.LogBound.JointPlan.Centres

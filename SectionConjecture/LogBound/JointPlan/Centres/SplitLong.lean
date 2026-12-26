import SectionConjecture.LogBound.JointPlan.Centres.LongBlocks

/-!
# The assembled probes represent the original measured lists

For trrank 45–98 and 293–360, transfer the moving and scalar probes
separately on the supplied sheet. The same permutation identifies
their measurements with the original long measurement and their
ordinary tensor with the prescribed long point. Pair this with the
unchanged short probe and read the product in the two nominated charts.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.JointPlan.ProbeProducts

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows
open Nonstandard Grid ValuedLattice
open scoped Alphabet Schanuel.Circuit
open Filter Topology
open Active Active.Stage Realization MeasuredFlags ScalarCopy ScalarCopy.Labels
open FlagInterpolation (Tape Fits ReindexesFlags)
open Centres Centres.WireSide MarkedWires MarkedSystems FormalFlags Jet.PowerFrame Availability

attribute [local instance] MarkedWires.Family.first MarkedWires.Family.second

variable {Z : Systems} {V : Flags.Survey} {sch : V.Schedule} {h d : ℕ}

/-- Keep the column indices as parameters of the internal predicates. -/
private def BlockData [M : World] [Arith M] [BandRules M] (P : ℕ) (I K L : Type)
    [FrameIx I] [FrameIx K] [FrameIx L]
    (F G : iFlt ℂ I) (w : iVec ℝ I) (F' G' : iFlt ℂ K) (v : iVec ℝ K)
    (F₀ G₀ : iFlt ℂ L) (w₀ : iVec ℝ L)
    (o : ★((⬡(ixOf (I ⊕ K))).α ≃ (⬡(ixOf L)).α)) : Prop :=
  ☆(Fits P F) ∧ ☆(Fits P G) ∧ (∀ j, |asVec ℝ I w j| ≤ P) ∧
  ☆(Fits P F') ∧ ☆(Fits P G') ∧ (∀ j, |asVec ℝ K v j| ≤ P) ∧
  ☆(ReindexesFlags o (ModuleFlag.plus F F') F₀) ∧
  ☆(ReindexesFlags o (ModuleFlag.plus G G') G₀) ∧
  ☆(w₀ ∘ o = Sum.elim w v)

/-- The display gives the two ranges and marker bounds on this same internal index. -/
private theorem block_data (P : ℕ) (D : ℕ → Display Z.shape) (B : ℕ → LongBlocks Z) :
    ∀ᵂ M, ∀ [BandRules M] (i : ★ ℕ),
      test {n | (B n).Reads (D n) ∧ Fits P (D n).active ∧ Fits P (D n).dormant ∧
        ∀ x, |(D n).marker x| ≤ P} i →
      let I := (columns Z.moving).E
      let K := (columns (FI.of (LongScalar Z))).E
      let L := (columns Z.shape.extra).E ⊕ (columns Z.shape.shared).E
      ∃ o : ★((⬡(ixOf (I ⊕ K))).α ≃ (⬡(ixOf L)).α), ☆(o = ActiveRegister.longPerm Z) ∧
      BlockData P I K L
        ✧((B i).F) ✧((B i).G) ✧((B i).w) ✧((B i).F') ✧((B i).G') ✧((B i).v)
        ✧((D i).active) ✧((D i).dormant) ✧((D i).marker) o := by
  eventually M =>
  intro _ i hB
  let I := (columns Z.moving).E
  let K := (columns (FI.of (LongScalar Z))).E
  let L := (columns Z.shape.extra).E ⊕ (columns Z.shape.shared).E
  obtain ⟨o, ho⟩ : ∃ o : ★((⬡(ixOf (I ⊕ K))).α ≃ (⬡(ixOf L)).α), ☆(o = ActiveRegister.longPerm Z) := by
    transfer +merge
    exact ⟨_, rfl⟩
  unfold test at hB
  unfold BlockData
  refine ⟨o, ho, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · transfer +merge [hB]
    exact (LongBlocks.fits_blocks hB.1.1 hB.2.1).1
  · transfer +merge [hB]
    exact (LongBlocks.fits_blocks hB.1.2.1 hB.2.2.1).1
  · intro j
    unfold asVec
    rw [‡(Stage.cast_nat P)]
    transfer +merge [hB]
    rename_i j
    rw [← show (D i).marker (ActiveRegister.longPerm Z (.inl j)) = (B i).w j from congrFun hB.1.2.2 (.inl j)]
    exact hB.2.2.2 _
  · transfer +merge [hB]
    exact (LongBlocks.fits_blocks hB.1.1 hB.2.1).2
  · transfer +merge [hB]
    exact (LongBlocks.fits_blocks hB.1.2.1 hB.2.2.1).2
  · intro j
    unfold asVec
    rw [‡(Stage.cast_nat P)]
    transfer +merge [hB]
    rename_i j
    rw [← show (D i).marker (ActiveRegister.longPerm Z (.inr j)) = (B i).v j from congrFun hB.1.2.2 (.inr j)]
    exact hB.2.2.2 _
  · transfer +merge [hB, ho]
    subst ho
    exact hB.1.1
  · transfer +merge [hB, ho]
    subst ho
    exact hB.1.2.1
  · transfer +merge [hB, ho]
    subst ho
    exact hB.1.2.2

private def columnMap [M : World] [Arith M] [BandRules M] (I K L : Type)
    [FrameIx I] [FrameIx K] [FrameIx L]
    (J : Band) (o : ★((⬡(ixOf (I ⊕ K))).α ≃ (⬡(ixOf L)).α)) :
    Hom (J.line (I ⊕ K)) (J.line L) :=
  J.mapZ ✧(MatrixApprox.basisMap ℤ o)

/-- Transfer the assembled point and its relabeling together. -/
private theorem split_stitch (a : Family Z.shape h d) (s : ℕ) (Q : GridInputs.Input sch) (P : ℕ)
    (W : ∀ i, LocalScale (Q.engine i).arena) (u : ℕ → ℕ) (σ : ℕ → ℝ)
    (B : ℕ → LongBlocks Z) :
    ∀ᵂ M, ∀ [Arith M] [BandRules M] (i : ★ ℕ),
      let I := (columns Z.moving).E
      let K := (columns (FI.of (LongScalar Z))).E
      let L := (columns Z.shape.extra).E ⊕ (columns Z.shape.shared).E
      let J := (a.labels s sch.scale).band i
      ∀ o : ★((⬡(ixOf (I ⊕ K))).α ≃ (⬡(ixOf L)).α), ☆(o = ActiveRegister.longPerm Z) →
      ∃ r : Relabel (J.line (I ⊕ K)) (J.line L),
      r.Mirrors (columnMap I K L J o) ∧
      longAt a s Q (fun n => splitLong a s Q P W u σ n (B n)) i =
      r.play (Band.stitch
        (((ProbeState.probeAt (I := I) (Q.sheetAt W i) P (Active.value u i) (Active.Stage.sample σ i)
          ✧((B i).F) ✧((B i).G) ✧((B i).w)).band J).pack
         ((ProbeState.probeAt (I := K) (Q.sheetAt W i) P (Active.value u i) (Active.Stage.sample σ i)
          ✧((B i).F') ✧((B i).G') ✧((B i).v)).band J))) := by
  eventually M =>
  intro _ _ i I K L J o ho
  unfold columnMap Relabel.Mirrors Band.mapZ Relabel.play Band.stitch Wire.Register.pack
    ProbeState.probeAt longAt splitLong J Labels.band GridInputs.Input.sheetAt
    Active.value Active.Stage.sample
  transfer +merge [ho]
  subst ho
  exact ⟨_, ActiveRegister.reindexGate_mirrors _ _, rfl⟩

/-- The internal permutation makes both blocks finite. Apply the measurement
comparison to the actual point of the long list. -/
private theorem rep_assembled (P : ℕ) : ∀ᵂ M, ∀ [Arith M] [BandRules M]
    (I K L : Type) [FrameIx I] [FrameIx K] [FrameIx L]
    [DecidableEq I] [DecidableEq K] [DecidableEq L] [Fintype L]
    {k β : ★ ℝ} {a : ★ Arena} {c : ℕ} (m : GridSystem k a c) (h : m.Generic β)
    (W : Sheet a) {F G : iFlt ℂ I} {w : iVec ℝ I} {F' G' : iFlt ℂ K} {v : iVec ℝ K}
    {F₀ G₀ : iFlt ℂ L} {w₀ : iVec ℝ L}
    {o : ★((⬡(ixOf (I ⊕ K))).α ≃ (⬡(ixOf L)).α)}
    (J : Band) {Z : Availability.Case L} {u : L → ℝ} (x : (J.line L).Register a),
    BlockData P I K L F G w F' G' v F₀ G₀ w₀ o →
    (∃ r : Relabel (J.line (I ⊕ K)) (J.line L),
      r.Mirrors (columnMap I K L J o) ∧
      x = r.play (Band.stitch (((ProbeState.probeAt W P k β F G w).band J).pack
        ((ProbeState.probeAt W P k β F' G' v).band J)))) →
    (∀ j, Grid.In P j → m.Sound (I := Unit) (cellAt W j) (m.node j)) →
    Valid k J → Markers k Z u → Z.Good k →
    Z.F = asFlt ℂ L F₀ → Z.G = asFlt ℂ L G₀ → (∀ i, u i = st (asVec ℝ L w₀ i)) →
    m.toRegisterModel.Rep x ((measure m h).run J Z) := by
  eventually M =>
  intro _ _ I K L _ _ _ _ _ _ _ k β a c m h W F G w F' G' v F₀ G₀ w₀ o J Z u x
    hd hr hW hj hz hc ha hb hu
  obtain ⟨p, _⟩ := ‡mirrored (I ⊕ K) L o
  have hI : Finite I := Finite.of_injective (fun x => p.eqv (.inl x))
    (p.eqv.injective.comp Sum.inl_injective)
  have hK : Finite K := Finite.of_injective (fun x => p.eqv (.inr x))
    (p.eqv.injective.comp Sum.inr_injective)
  let := Fintype.ofFinite I
  let := Fintype.ofFinite K
  obtain ⟨r, hm, rfl⟩ := hr
  obtain ⟨hF, hG, hw, hF', hG', hv, h₁, h₂, he⟩ := hd
  exact ‡(ProbePairing.rep_internal P) I K L m h W F G w F' G' v F₀ G₀ w₀ J o hW
    hF hG hw hF' hG' hv hj hz hc ha hb hu h₁ h₂ he hm

/-- The assembled long point represents the measurement of the full grid. -/
theorem rep_split (a : Family Z.shape h d) (s : ℕ) (Q : GridInputs.Input sch) (P : ℕ)
    (W : ∀ i, LocalScale (Q.engine i).arena) (u : ℕ → ℕ) (σ : ℕ → ℝ)
    (D : ℕ → Display Z.shape) (B : ℕ → LongBlocks Z) :
    ∀ᵂ M, ∀ [Arith M] [BandRules M] [Finite (columns Z.shape.extra).E]
      [Finite (columns Z.shape.shared).E]
      (i : ★ ℕ) {ar : ★ Arena} (e : Q.arenaAt i = ar) {c : ℕ}
      (m : GridSystem (Active.value u i) ar c) {β : ★ ℝ} (hβ : m.Generic β)
      {v : (columns Z.shape.extra).E ⊕ (columns Z.shape.shared).E → ℝ}
      {Y : Availability.Case ((columns Z.shape.extra).E ⊕ (columns Z.shape.shared).E)},
      β = Active.Stage.sample σ i →
      test {n | (B n).Reads (D n) ∧ Fits P (D n).active ∧ Fits P (D n).dormant ∧
        ∀ x, |(D n).marker x| ≤ P} i →
      (∀ j, Grid.In P j → m.Sound (I := Unit) (cellAt (e ▸ Q.sheetAt W i) j) (m.node j)) →
      Y.F = asFlt ℂ _ ✧((D i).active) → Y.G = asFlt ℂ _ ✧((D i).dormant) →
      Markers (Active.value u i) Y v → (∀ j, v j = st (asVec ℝ _ ✧((D i).marker) j)) →
      Y.Good (Active.value u i) → Valid (Active.value u i) ((a.labels s sch.scale).band i) →
      m.toRegisterModel.Rep
        (cast (congrArg (fun ar => (((a.labels s sch.scale).band i).wire
          ((columns Z.shape.extra).sum (columns Z.shape.shared))).Register ar) e)
          (longAt a s Q (fun n => splitLong a s Q P W u σ n (B n)) i))
        ((measure m hβ).run ((a.labels s sch.scale).band i) Y) := by
  eventually M =>
  intro _ _ _ _ i ar e c m β hβ v Y hb hB hW hYF hYG hM hv hc hj
  subst e hb
  let I := (columns Z.moving).E
  let K := (columns (FI.of (LongScalar Z))).E
  let L := (columns Z.shape.extra).E ⊕ (columns Z.shape.shared).E
  obtain ⟨o, ho, hd⟩ := ‡(block_data P D B) i hB
  have hs := ‡(split_stitch a s Q P W u σ B) i o ho
  exact ‡(rep_assembled P) I K L m hβ (Q.sheetAt W i) ((a.labels s sch.scale).band i)
    (longAt a s Q (fun n => splitLong a s Q P W u σ n (B n)) i) hd hs hW hj hM hc hYF hYG hv

section Family

variable (a : Family Z.shape h d) (width ε : ℝ) (Q : GridInputs.Input sch)
  {u : ℕ → ℕ} (hu : ∀ i, u i = sch.scale i ^ 2) {N : ℕ} {vr : Grid.Rates}
  (G : GridInputs.Layer Q N vr) {P : ℕ} (hP : P + 1 ≤ N) {Γ : ℕ → Type}
  (good : ∀ i, Set (Γ i)) (disp : ∀ i, Γ i → Display Z.shape)
  (B : ∀ i, Γ i → LongBlocks Z)
  (hb : ∀ᶠ i in (Q.Z.U : Filter ℕ), ∀ x ∈ good i, (B i x).Reads (disp i x))
  (hm : ∀ᶠ i in (Q.Z.U : Filter ℕ), ∀ x ∈ good i, ∀ j, |(disp i x).marker j| ≤ P)
  (hf : ∀ᶠ i in (Q.Z.U : Filter ℕ), ∀ x ∈ good i,
    Fits P (disp i x).active ∧ Fits P (disp i x).dormant)
  (σ : ℕ → ℝ)

include hu hP hb hm hf in
/-- The transfer works for every eventually good sequence, on its supplied grid. -/
theorem splitLong_reps :
    LongReps a ((Z.shape.format width).levels ε) Q G σ good disp
      (fun i x => splitLong a ((Z.shape.format width).levels ε) Q P G.sheet u σ i (B i x)) := by
  intro u' v hu' c U hU hl hz l hgood
  obtain rfl : u' = u := funext fun i => (hu' i).trans (hu i).symm
  have he : {i | (B i (l i)).Reads (disp i (l i)) ∧ Fits P (disp i (l i)).active ∧
      Fits P (disp i (l i)).dormant ∧ ∀ x, |(disp i (l i)).marker x| ≤ P} ∈ indices hU := by
    rw [hl]
    filter_upwards [hb, hm, hf, hgood] with i br mr fr hi
    exact ⟨br _ hi, (fr _ hi).1, (fr _ hi).2, mr _ hi⟩
  filter_upwards [(mem hU).mp he,
    hU.eventually (rep_split a ((Z.shape.format width).levels ε) Q P G.sheet u' σ (fun i => disp i (l i))
      fun i => B i (l i))] with q t hq
  intro _ _ _ g y hg hs e
  obtain ⟨hβ, e', hs⟩ := hs
  exact hq q.i e g.m g.generic hβ t (fun j hj => hs j (in_mono (by omega) hj)) hg.active
    hg.dormant g.markers hg.marker g.costs.good g.valid

/-- Pair the assembled long point with the unchanged scalar sublist. -/
def splitProduct (a : Family Z.shape h d) (s : ℕ) (Q : GridInputs.Input sch) (P : ℕ)
    (W : ∀ i, LocalScale (Q.engine i).arena) (u : ℕ → ℕ) (σ : ℕ → ℝ) (i : ℕ)
    (D : Display Z.shape) (B : LongBlocks Z) :
    (Q.engine i).arena (wireAt a s sch.scale i).X :=
  ProbePairing.product (a.labels s sch.scale) i (splitLong a s Q P W u σ i B)
    (shortPoint a s Q P W u σ i D)

include hu hP hb hm hf in
/-- The two products use the same list, sheet, grid and markers. -/
theorem splitProduct_reps :
    Reps a ((Z.shape.format width).levels ε) Q G σ good disp
      (fun i x => splitProduct a ((Z.shape.format width).levels ε) Q P G.sheet u σ i
        (disp i x) (B i x)) := by
  let x := fun i z => splitLong a ((Z.shape.format width).levels ε) Q P G.sheet u σ i (B i z)
  let y := fun i z => shortPoint a ((Z.shape.format width).levels ε) Q P G.sheet u σ i (disp i z)
  intro u' v hu' c U hU hl hz l hgood
  have hx := splitLong_reps a width ε Q hu G hP good disp B hb hm hf σ hu' U hU hl hz l hgood
  have hy := shortPoint_reps a width ε Q hu G hP good disp hm hf σ hu' U hU hl hz l hgood
  filter_upwards [hx, hy,
    hU.eventually RelabelKit.event, hU.eventually PackKit.event,
    hU.eventually (ProbePairing.rep_product_cast (a.labels _ sch.scale)
      Q.engine (fun i => x i (l i)) (fun i => y i (l i)))]
    with q h₁ h₂ k₁ k₂ hp
  intro _ _ _ g y' hg hs e
  exact hp q.i e (h₁ g y' hg hs e) (h₂ g y' hg hs e)

end Family

open ActiveRegister

/-- After both chart changes, the shifted product is the tensor of the actual
moving and scalar points in the nominated coordinates (trmark 7–31). -/
theorem run_splitProduct (a : Family Z.shape h d) (s : ℕ) (Q : GridInputs.Input sch) (P : ℕ)
    (W : ∀ i, LocalScale (Q.engine i).arena) (u : ℕ → ℕ) (σ : ℕ → ℝ) (i : ℕ)
    (D : Display Z.shape) (B : LongBlocks Z) (t : ℝ)
    {Y Y' : Type} [AddCommGroup Y] [AddCommGroup Y']
    (eM : (bandWireAt (sch := sch) a s Z.moving i).X ≃+ Y)
    (eA : (bandWireAt (sch := sch) a s (scalar Z) i).X ≃+ Y') :
    let K := (a.labels s sch.scale).region i
    let m := B.movingPoint (W i) P (u i) (σ i) K
    let v := stitchedScalar Z K (B.scalarPoint (W i) P (u i) (σ i) K)
      (shortPoint a s Q P W u σ i D)
    let e := (activeEquiv Z (a.labels s sch.scale) i).trans (eM.prodCongr eA)
    Schanuel.Circuit.run e.toEquiv
        ((Q.engine i).arena.shift (splitProduct a s Q P W u σ i D B) t) =
      Schanuel.Circuit.run eM.toEquiv ((Q.engine i).arena.shift m t) ⊠
        Schanuel.Circuit.run eA.toEquiv ((Q.engine i).arena.shift v t) := by
  intro K m v e
  change Schanuel.Circuit.run ((activeEquiv Z (a.labels s sch.scale) i).toEquiv ⨟
    (eM.toEquiv ⨷ eA.toEquiv))
    ((Q.engine i).arena.shift (splitProduct a s Q P W u σ i D B) t) = _
  rw [Schanuel.Circuit.run_seq, splitProduct, splitLong]
  rw [run_activeEquiv_shift_product', Arena.shift_pack, Schanuel.Circuit.run_par]

end

end SectionConjecture.LogBound.JointPlan.ProbeProducts

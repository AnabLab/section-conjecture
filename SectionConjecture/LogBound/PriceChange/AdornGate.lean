import SectionConjecture.LogBound.PriceChange.GateWithin
import SectionConjecture.LogBound.ScalarSteps.PlayedTurns

/-!
# Scalar gates with the prepared ancillary registers

The scalar calculation in trcal 449–495 introduces no new charge for
the passive registers of the original diagram (trcal 153–189). Unzip
the page and move all the auxiliary factors to the left, so the very
same gate can act on its Taylor modes and the active scalar page.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Circuit CAT Presentation Filter
open HodgeBounds RecoveryOrders
open scoped Alphabet Kronecker

variable [Digit] [OperatorBounds] [Stabilize.{1,1}]
  {A : Arena} {G : Glow A} {F : ThermalInput} {S : Mask (Safe F.C.mood)}
  (r : RecoveryOrders G F S) {Y : Type} [PeriodBounds.Alphabet Y] {Q : SeedTable}
  (d : SeedPreparation Q Y) (n : ℕ)

local notation "Y₀" => Safe.post (F.page n Y)
local notation "Z₀" => Safe.post (ThermalInput.page F n (SeedPreparation.W d))
local notation "B₀" => Safe.post (ThermalInput.page F n (Y × SeedPreparation.W d))
local notation "P₀" =>
  Safe.post (Reg.safe (ArithmeticPlans.modes (K r n) (SeedPreparation.pile d)) F.C.mood)
local notation "T₀" => Safe.post (table r n (Y × SeedPreparation.W d) (SeedPreparation.pile d))

variable (M : ThermalReg (F.b.env F.side F.price).thermalScale)

/-- Move the ancillary alphabet and the idle modes out of the active registers. -/
def scalarLayout : M ◇ T₀ ⇝ (Z₀ ◇ P₀) ◇ M ◇ Y₀ :=
  let unzip : B₀ ◇ P₀ ⇝ Y₀ ◇ Z₀ ◇ P₀ :=
    (invG (F.zipG n Y d.W).toDoor ⨷ idG) ⨟ assocG
  (idG ⨷ unzip) ⨟ invG assocG ⨟ swapG

/-- Extend the scalar gate to the full prepared output layout. -/
def adornGate (g : M ◇ Y₀ ⇝ M ◇ Y₀) : M ◇ T₀ ⇝ M ◇ T₀ :=
  let p := scalarLayout r d n M
  p ⨟ (idG ⨷ g) ⨟ invG p

/-- The daily numbering that moves the ancillary page and its idle modes
before the active Taylor modes and scalar page. -/
def scalarLayoutEquiv (i : F.ι) : (M ◇ T₀) i ≃ ((Z₀ ◇ P₀) ◇ M ◇ Y₀) i :=
  let unzip := ((rowZip (pageLen F.B n) Y d.W i).symm.prodCongr (Equiv.refl (P₀ i))).trans
    (Equiv.prodAssoc (Y₀ i) (Z₀ i) (P₀ i))
  (((Equiv.refl (M i)).prodCongr unzip).trans
    (Equiv.prodAssoc (M i) (Y₀ i) ((Z₀ ◇ P₀) i)).symm).trans
    (Equiv.prodComm ((M ◇ Y₀) i) ((Z₀ ◇ P₀) i))

/-- The gate that changes register order uses the daily scalar numbering. -/
theorem scalarLayout_perm :
    scalarLayout r d n M = MatrixIso.perm (scalarLayoutEquiv r d n M) := by
  have zip : (F.zipG n Y d.W).toDoor =
      MatrixIso.perm (X := Y₀ ◇ Z₀) (Y := B₀) (rowZip _ Y d.W) := rfl
  unfold scalarLayout
  simp only [zip, MatrixIso.perm_idG, MatrixIso.perm_invG, MatrixIso.perm_assocG,
    MatrixIso.perm_swapG, MatrixIso.perm_par, MatrixIso.perm_seq]
  rfl

/-- On the full prepared register, the scalar matrix acts with an
identity on the passive registers in their prescribed numbering. -/
theorem adornGate_mat (i : F.ι) (g : M ◇ Y₀ ⇝ M ◇ Y₀) :
    (adornGate r d n M g).mat i =
      Matrix.reindex (scalarLayoutEquiv r d n M i).symm (scalarLayoutEquiv r d n M i).symm
        ((1 : Matrix ((Z₀ ◇ P₀) i) ((Z₀ ◇ P₀) i) ℂ) ⊗ₖ g.mat i) := by
  rw [adornGate, scalarLayout_perm, Equiv.reindex_pmat]
  rfl

section
open VolumeComparison Puiseux Groups FullRows TerminalBudget

variable {J L : Type} [Field L] [NumberField L] {e : J → ℕ+}

/-- Put the stored action on the prepared page in exactly the same order as
the gate. This is chosen before the evaluation port. -/
def adornPiece (i : F.ι) (u : Piece L e ((M ◇ Y₀) i)) : Piece L e ((M ◇ T₀) i) :=
  (u.prepend ((Z₀ ◇ P₀) i)).relabel (scalarLayoutEquiv r d n M i).symm

/-- Adding the passive registers preserves the entire cost of the ordered product. -/
theorem adornPiece_cost (i : F.ι) (u : Piece L e ((M ◇ Y₀) i)) :
    (adornPiece r d n M i u).cost = u.cost := rfl

/-- The arithmetic reading of a scalar gate, for instance the one supplied by
`Schedule.terminal_reads`, still holds on the prepared page at the same port. -/
theorem adornPiece_reads [Fintype J] (i : F.ι) {g : M ◇ Y₀ ⇝ M ◇ Y₀}
    {u : Piece L e ((M ◇ Y₀) i)} {p : Port J L .arch} (h : u.Reads p (g.mat i)) :
    (adornPiece r d n M i u).Reads p ((adornGate r d n M g).mat i) := by
  rw [adornGate_mat]
  exact (h.prepend ((Z₀ ◇ P₀) i)).relabel (scalarLayoutEquiv r d n M i).symm

end

/-- The gate on the prepared output has the same two rate bounds. -/
theorem adornGate_within {g : M ◇ Y₀ ⇝ M ◇ Y₀} {a : ℝ}
    (h : ArchDecay.Within (W := F.b.env F.side F.price) g a) :
    ArchDecay.Within (W := F.b.env F.side F.price) (adornGate r d n M g) a := by
  rw [adornGate, scalarLayout_perm]
  exact TerminalBudget.Physical.perm_within _ (interposed_within _ h)

private theorem layout_run (x : AuxiliaryCompletion F.C S (F.page n Y)) :
    run (scalarLayout r d n M) (basePt M ⊠ (r.adorn d n x).cell) =
      ((r.dress n d.anc).val.cell ⊠ (r.restful n d.pile).cell) ⊠ (basePt M ⊠ x.cell) := by
  have hx : (r.adorn d n x).cell =
      run (F.zipG n Y d.W).toDoor (x.cell ⊠ (r.dress n d.anc).val.cell) ⊠
        (r.restful n d.pile).cell := rfl
  rw [hx, scalarLayout, run_seq, run_seq, run_par, run_id, run_seq, run_par, run_inv,
    run_id, run_assoc, run_inv_assoc, run_swap]

/-- The prepared ancillary states on the two sides are identical, so their
presence does not affect the scalar displacement. -/
theorem adornGate_dist (g : M ◇ Y₀ ⇝ M ◇ Y₀)
    (x y : AuxiliaryCompletion F.C S (F.page n Y)) :
    dist (run (adornGate r d n M g) (basePt M ⊠ (r.adorn d n x).cell))
        (basePt M ⊠ (r.adorn d n y).cell) =
      dist (run g (basePt M ⊠ x.cell)) (basePt M ⊠ y.cell) := by
  rw [← dist_run (scalarLayout r d n M)]
  rw [adornGate, run_seq, run_seq, run_inv', layout_run, layout_run, run_par, run_id,
    dist_pack_left]

open ScalarSteps Matrix PadicSchanuel Polylogarithm FourierFrames
open TorusPaths TorusActions TorusCovariance
open OAI.AlgebraicGeometry.ZilberPink.Grid (ScaleCap)

variable [AddCommGroup Y] [∀ R, WSpace (Dome F.C S R)]
    {s : Shape} {N : ℕ} [NeZero N] (pc : GL s.Wire (ZMod N) →* Equiv.Perm Y)

/-- Trcal 449–495, with the two outer comparisons of trchoice 425–438.
Use the active scalar gate on the played, marked points. Pay for both
endpoint errors together and retain the same allowance for the gate and
its inverse on the full output. The cast precedes the choice of markings,
Taylor modes and gate. -/
theorem played_gate_at_targets (t : RecoveryOrders G F S) (h : r.Hot) (hk : 1 < F.k)
    {J J' ε δ : ℝ} {z y : A Y} {x : Bool → G Y}
    {a : Bool → ∀ c : r.Cast, Dome F.C S (F.page c.n Y)}
    (p : ∀ i, r.season.Plays (x i) (a i)) :
    ∀ᶠ c : r.Cast in r.season.L, ∀ m, c.n = m + 3 →
      ∀ (v : Bool → F.ι → s.Q → ℂ) (b : ∀ i j, Endpoint N (point (v i j))),
      (∀ᶠ j in F.C.U,
        let e := fun i => pc (between (s := s) (marking N (v i j)) (b i j))
        (dist (thaw G J' z) (run (e false) (x false)) +
          dist (run (e true) (x true)) (thaw G J y)) /
          (ScaleCap.width * √(Real.log F.k)) < 7 * ε / 128 - δ) →
      ∀ (M : ThermalReg (F.b.env F.side F.price).thermalScale),
      let V := (F.page c.n Y).post
      let u := fun i => run (R := ThermalReg (F.b.env F.side F.price).thermalScale)
        (turn (pageAction F c.n pc) (v i) (b i)) (a i c).val.cell
      ∀ g : M ◇ V ⇝ M ◇ V,
        dist (run g (basePt M ⊠ u false)) (basePt M ⊠ u true) ≤ δ * signal F.k m →
        ArchDecay.Within (W := F.b.env F.side F.price) g (δ * signal F.k m) →
        let G' := adornGate t d c.n M g
        dist (run G' (basePt M ⊠ (t.target d J' c z).cell))
            (basePt M ⊠ (t.target d J c y).cell) ≤ 7 * ε / 128 * signal F.k m ∧
          ArchDecay.Within (W := F.b.env F.side F.price) G' (δ * signal F.k m) := by
  filter_upwards [played_turn_errors pc r t d h hk (J := J) (J' := J') (ε := ε)
    (δ := δ) (z := z) (y := y) p] with c hc m hm v b room M V u g step rate G'
  refine ⟨?_, adornGate_within t d c.n M rate⟩
  obtain ⟨w, hw, errors⟩ := hc m hm v b room
  have move := adornGate_dist t d c.n M g (w false).val (w true).val
  rw [hw false, hw true] at move
  refine (dist_triangle4 _ (run G' (basePt M ⊠ (t.adorn d c.n (w false).val).cell))
    (basePt M ⊠ (t.adorn d c.n (w true).val).cell) _).trans ?_
  rw [dist_run, dist_pack_left, dist_pack_left, add_right_comm]
  exact (add_le_add errors (move.trans_le step)).trans_eq (by ring)

end
end SectionConjecture.LogBound.PriceChange

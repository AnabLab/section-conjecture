import SectionConjecture.LogBound.PriceChange.Control
import SectionConjecture.LogBound.PriceChange.PairDesign
import SectionConjecture.LogBound.LeafLinks.Calibrated
import SectionConjecture.LogBound.LeafLinks.ProductGate
import SectionConjecture.LogBound.PassiveWindows.JointCast
import OAI.NumberTheory.Transcendence.Schanuel.Winding.Basic

/-!
# A common gate bound for the physical pair

Trmean 53–60, trmark 475–478 and W5. Use the calibration of each
issued mesh before assembling the marked rows. Tensor products add
costs across the piles. The sampled block diagonal, the Fourier
change, the amplifier and the preparation permutations introduce
no further cost. The same bound applies to both matrix directions.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange

noncomputable section

open Filter OAI.Analysis.Harmonic OAI.Analysis.MatrixNorm
open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit Window
open HodgeBounds HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost Construction JointPlan Flags
open VolumeComparison HodgeBounds.DiagramBounds
open ProductDisks BoundaryCosts
open ArchProducts FinitePanels PassiveWindows
open SeedEstimates LeafLinks LeafGates LeafPlacement LeafColumns
open ArchDecay (Within)
open scoped Alphabet Matrix.Norms.L2Operator Kronecker Grid

local instance gateSky : InterpolationSystem := recovery.sky

section Motions

variable {ι : Type} {F : Pod ι} {X Y : Safe F.C.mood}

/-- The matrices at all constant phases have the same cost on a
single large set of pages. -/
def PhaseBound (F : Pod ι) {X : Safe F.C.mood} (f : (ι → Spin) → Mov X X) (a : ℝ) : Prop :=
  ∀ᶠ i in F.b.U, ∀ t : Spin,
    ‖(f fun _ => t).mat i‖ ≤ Real.exp (a / F.b.t i) ∧
    ‖(f fun _ => t).back i‖ ≤ Real.exp (a / F.b.t i)

variable {f : (ι → Spin) → Mov X X} {g : (ι → Spin) → Mov Y Y} {a b : ℝ}

theorem PhaseBound.tensor (h : PhaseBound F f a) (k : PhaseBound F g b) :
    PhaseBound F (fun t => (f t).par (g t)) (a + b) := by
  filter_upwards [h, k] with i hi ki t
  rw [add_div, Real.exp_add]
  exact ⟨(Matrix.l2_opNorm_kronecker_le _ _).trans
    (mul_le_mul (hi t).1 (ki t).1 (norm_nonneg _) (Real.exp_pos _).le),
    (Matrix.l2_opNorm_kronecker_le _ _).trans
    (mul_le_mul (hi t).2 (ki t).2 (norm_nonneg _) (Real.exp_pos _).le)⟩

theorem PhaseBound.rows {A B : Reg ι} {m : (ι → Spin) → ArithmeticPlans.Action F.C A}
    (h : PhaseBound F m a) (e : ∀ i, A i ≃ B i) :
    PhaseBound F (fun t => onRows (B := B) e (m t)) a := by
  filter_upwards [h] with i hi t
  rw [onRows_mat, onRows_back, Matrix.l2_opNorm_reindex, Matrix.l2_opNorm_reindex]
  exact hi t

private theorem pile_nonneg (p : Pile) : 0 ≤ DiagramBounds.size p := by
  induction p with
  | one => exact zero_le_one
  | join _ _ ha hb => exact add_nonneg ha hb

variable {L : Type} [Field L] {ℓ : PrescribedBranch L} {σ : L →+* ℂ}

/-- Pass from the arithmetic rating to the actual pilot at each phase. -/
theorem phase_shot {A : Reg ι} {G : Fleet Bool L A}
    (h : ∀ᶠ i in F.b.U, ℓ.Sturdy σ (F.b.t i) a (G i)) :
    PhaseBound F (X := A.safe F.C.mood) (fun t => ℓ.play F.b σ t A G) a := by
  filter_upwards [h, pilot_reads (F := F) h] with i hi hr t
  rw [← (hr t).mat, ← (hr t).back]
  exact ⟨ValuationType.on_arch.mp (hi t).1.1.cost, ValuationType.on_arch.mp (hi t).1.2.cost⟩

variable [Digit] {P : SeedTable} {Z : Type} [PeriodBounds.Alphabet Z] {p : Pile}
    {K : ArithmeticPlans ι} {u : K.GateEvaluation P (Fleet Bool L)}

/-- One slot of the pile pays for each shot. Spare modes cost zero. -/
theorem phase_follow (ha : 0 ≤ a)
    (h : ∀ j, ∀ᶠ i in F.b.U, ℓ.Sturdy σ (F.b.t i) a (u j i))
    (l : SeedLeaf P Z p) :
    PhaseBound F (follow K F ℓ σ u l) (DiagramBounds.size p * a) := by
  induction l with
  | known p e =>
    unfold follow
    simp only [LeafPlacement.motion]
    refine .of_forall fun i _ => ?_
    have hi := Real.one_le_exp (div_nonneg (mul_nonneg (pile_nonneg p) ha) (F.W.t_pos i).le)
    exact ⟨Matrix.l2_opNorm_one_le.trans hi, Matrix.l2_opNorm_one_le.trans hi⟩
  | shot j e =>
    unfold follow
    simp only [LeafPlacement.motion, DiagramBounds.size, one_mul]
    exact (phase_shot (F := F) (h j)).rows _
  | tensor a b ha hb =>
    unfold follow
    simp only [LeafPlacement.motion, DiagramBounds.size, add_mul]
    exact (ha.tensor hb).rows _
  | perm e a ha =>
    unfold follow
    simp only [LeafPlacement.motion]
    exact ha.rows _

end Motions

section Gates

variable {ι : Type} {W : Env ι} {B X Y : ThermalReg W.thermalScale} {a b : ℝ}

private theorem under {g : X ⇝ X} (hg : Within g a) (hab : a ≤ b) : Within g b := by
  constructor
  · intro ε hε
    exact (hg.1 ε hε).mono fun i hi => hi.trans
      (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (add_le_add_left hab _) (W.t_pos i).le))
  · intro ε hε
    exact (hg.2 ε hε).mono fun i hi => hi.trans
      (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (add_le_add_left hab _) (W.t_pos i).le))

/-- The belt gate and the single scalar gate share the same ordering of the pair. -/
theorem paired_within {g : B ◇ X ⇝ B ◇ X} {h : Y ⇝ Y}
    (hg : Within g a) (hh : Within h b) : Within (pairedGate g h) (a + b) := by
  have key (i : ι) (M : Matrix (B i × X i) (B i × X i) ℂ) (N : Matrix (Y i) (Y i) ℂ)
      (ε : ℝ) (hm : ‖M‖ ≤ Real.exp ((a + ε / 2) / W.t i))
      (hn : ‖N‖ ≤ Real.exp ((b + ε / 2) / W.t i)) :
      let e := Equiv.prodAssoc (B i) (X i) (Y i)
      ‖e.pmat ℂ * (M ⊗ₖ N) * e.symm.pmat ℂ‖ ≤ Real.exp ((a + b + ε) / W.t i) := by
    intro e
    rw [← Equiv.reindex_pmat, Matrix.l2_opNorm_reindex]
    refine (Matrix.l2_opNorm_kronecker_le _ _).trans
      ((mul_le_mul hm hn (norm_nonneg _) (Real.exp_pos _).le).trans_eq ?_)
    rw [← Real.exp_add, ← add_div]
    ring_nf
  constructor
  · intro ε hε
    filter_upwards [hg.1 _ (half_pos hε), hh.1 _ (half_pos hε)] with i hi hj
    exact key i _ _ ε hi hj
  · intro ε hε
    filter_upwards [hg.2 _ (half_pos hε), hh.2 _ (half_pos hε)] with i hi hj
    let e := Equiv.prodAssoc (B i) (X i) (Y i)
    change ‖e.pmat ℂ * (g.back i ⊗ₖ h.back i * e.symm.pmat ℂ)‖ ≤ _
    rw [← Matrix.mul_assoc]
    exact key i _ _ ε hi hj

/-- Conjugation by the Fourier transform does not change the allowance. -/
theorem dft_within {n : ι → ℕ} [∀ i, NeZero (n i)]
    {g : rackP n ◇ X ⇝ rackP n ◇ X} (hg : Within g a) :
    Within (invG (dftGate n ⨷ idG) ⨟ g ⨟ (dftGate n ⨷ idG)) a := by
  have hf : Within (dftGate n ⨷ (idG : X ⇝ X)) 0 := by
    apply ArchDecay.Within.of_norm_le
    · refine .of_forall fun i => ?_
      rw [zero_div, Real.exp_zero]
      exact (Matrix.l2_opNorm_kronecker_le _ _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) Matrix.l2_opNorm_one_le).trans
          (Winding.l2_dft_le _))
    · refine .of_forall fun i => ?_
      rw [zero_div, Real.exp_zero]
      have he : ‖(dftGate (w := W.thermalScale) n).back i‖ ≤ 1 := by
        rw [dftGate_back, Matrix.l2_opNorm_conjTranspose]
        exact Winding.l2_dft_le _
      exact (Matrix.l2_opNorm_kronecker_le _ _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) Matrix.l2_opNorm_one_le).trans he)
  have hi : Within (invG (dftGate n ⨷ (idG : X ⇝ X))) 0 := ⟨hf.2, hf.1⟩
  simpa only [zero_add, add_zero] using hi.seq (hg.seq hf)

private theorem gate_within {P N : ℕ} [NeZero P] [NeZero N] {m : ι → ℕ} [∀ i, NeZero (m i)]
    (e : P = N) {g : beltP N m ◇ X ⇝ beltP N m ◇ X} (hg : Within g a) :
    Within (LeafLinks.gate (W := W) (X := X) (m := m) e g) a := by
  subst N
  exact hg

end Gates

attribute [local instance] WindowErrors.Arch.nonzero

section Assembly

variable {P d : ℕ} [NeZero P] {w : Regime} {k : ℝ} {c : ProductDisks.Chart w k P d}
    {a : ℝ}

/-- The constant scalar phase has its charged bound on the entire scalar page. -/
theorem PhaseBound.scalar {ι : Type} {F : Pod ι} {X : Safe F.C.mood}
    {f : (ι → Spin) → Mov X X} (h : PhaseBound F f a) (hf : Tracks F f) (t : Spin) :
    Within (W := F.W) (X := X.post) (hf.gate fun _ => t).toDoor a :=
  ArchDecay.Within.of_norm_le (h.mono fun _ hi => (hi t).1) (h.mono fun _ hi => (hi t).2)

/-- Taking all samples of a moving leaf costs the maximum of the block costs. -/
theorem sampled_within (x : LeafColumns.Source c.F c.X) (h : PhaseBound c.F x.f a)
    (θ : Circle → Spin) (z : UnitAddTorus (Fin d)) :
    Within (W := c.F.W) (LeafLinks.sampled c x θ z) a := by
  unfold LeafLinks.sampled
  apply gate_within
  apply ArchDecay.Within.of_norm_le
  · filter_upwards [h] with i hi
    change ‖rowBlockDiagonal (fun j : c.w.all i =>
      (x.f fun _ => θ (c.α z * c.τ i * Window.sample j)).mat i)‖ ≤ _
    rw [l2_norm_rowBlockDiagonal]
    exact (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mpr fun _ => (hi _).1
  · filter_upwards [h] with i hi
    change ‖rowBlockDiagonal (fun j : c.w.all i =>
      (x.f fun _ => θ (c.α z * c.τ i * Window.sample j)).back i)‖ ≤ _
    rw [l2_norm_rowBlockDiagonal]
    exact (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mpr fun _ => (hi _).2

/-- No factor for the number of copies, sampled angles or shear digits.
Any larger gate parameter on the issued design works as well. -/
theorem paired_copies_within (B : OperandLetters.Design) {Y : ThermalReg c.F.W.thermalScale}
    (g : B.I → beltP P c.w.m ◇ c.X.post ⇝ beltP P c.w.m ◇ c.X.post)
    (h : B.I → Y ⇝ Y)
    (D : ∀ l, Fin (B.g l) → ThermalReg c.F.W.thermalScale)
    (cf : ∀ l j i, GHZ.Config (D l j i)) (π : ∀ l i, (c.X.post ◇ Y) i ≃ ∀ j, D l j i)
    {b R : ℝ} (hR : 0 ≤ R) (hK : a + b ≤ B.K) (hab : 0 ≤ a + b)
    (hg : ∀ l, Within (W := c.F.W) (g l) (R * a))
    (hh : ∀ l, Within (W := c.F.W) (h l) (R * b)) :
    ∀ i, Within (W := c.F.W)
      (physicalCopies (c := c) B (fun l => pairedGate (g l) (h l)) D cf π i) (R * B.K) := by
  have hp := mul_nonneg hR (hab.trans hK)
  apply copies_within (W := c.F.W) _ _ _ _ hp
  rintro (l | l)
  · rw [gates, Sum.elim_inl, paired_conj]
    apply under (paired_within (dft_within (hg l)) (hh l))
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left hK hR
  · rw [gates, Sum.elim_inr]
    apply ArchDecay.Within.of_norm_le <;> apply Eventually.of_forall <;> intro i <;>
      exact Matrix.l2_opNorm_one_le.trans (Real.one_le_exp (div_nonneg hp (c.F.W.t_pos i).le))

end Assembly

section Programs

open Seating Arena SeedCompilation Transport Adapter LeafTemplates
open PriceBounds BoundaryCosts.Physical Schanuel.ThermalPrice

private def leafPile : SeedLeafForm → Pile
  | .known p _ => p
  | .shot .. => .one
  | .tensor a b => .join (leafPile a) (leafPile b)
  | .perm a => leafPile a

/-- All leaves of a preparation have the same pile. Read it once
from the first leaf of the menu, before the scale is chosen. -/
private def menuPile : Menu → Pile
  | .leaf f => leafPile f
  | .seg _ l _ => menuPile l

private theorem pile_form [Digit] {P : SeedTable} {Z : Type} [PeriodBounds.Alphabet Z] {p : Pile}
    (l : SeedLeaf P Z p) : leafPile l.form = p := by
  induction l <;> simp [leafPile, *]

private theorem pile_menu [Digit] {P : SeedTable} {Z : Type} [PeriodBounds.Alphabet Z] {p : Pile}
    (a : SeedTree P Z p) : menuPile a.menu = p := by
  induction a with
  | leaf l => exact pile_form l
  | seg _ _ _ h _ => exact h

/-- Per-side allowance in signal units. The shift by three replicas
contributes a factor of two in macro units. -/
def gateAllowance (m : Menu) : ℝ := 2 * DiagramBounds.size (menuPile m)

theorem gateAllowance_menu [Digit] {P : SeedTable} {Z : Type} [PeriodBounds.Alphabet Z] {p : Pile}
    (a : SeedTree P Z p) : gateAllowance a.menu = 2 * DiagramBounds.size p := by
  rw [gateAllowance, pile_menu]

theorem gateAllowance_nonneg (m : Menu) : 0 ≤ gateAllowance m :=
  mul_nonneg zero_le_two (pile_nonneg _)

variable [OriginalSpaceLaws] [Arena.Facts] {k η J ε e : ℝ} {w : Regime}
    {U : Ultrafilter ℕ} {τ : ℕ → ℕ} {T : ∀ i, Thermal (VolumeComparison.tick (τ i))}
    {a : ThermalSamples.Sample k U τ T} [a.c.fuel.Policy]
    [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
    {I : a.c.fuel.SynchronizedShift a.c.fuel.A}

omit [Arena.Facts] in
/-- The calibration bounds the mesh charge by one. Consequently the
menu alone fixes a bound for all shots at all replicas. -/
theorem program_phase (v : SeedEstimates.Program k η J ε)
    {song : Spin → BlockStates v.ι v.R a.c.fuel.A} (hv : v.Calibration (retained a) I song)
    {m : Menu} (hm : v.prep.meal.menu = m) {n r : ℕ} (hn : n = r + 3)
    (l : SeedLeaf (v.p.inputsOf v.ι) (v.Y × v.prep.W) v.prep.pile) :
    PhaseBound a.c.pod (follow (counter k (melodies k η) n) a.c.pod v.ℓ v.place (v.gates n) l)
      (signal k r * gateAllowance m) := by
  have hh : MarkedMesh.charge hv.M η ≤ 1 := (hv.cost.trans (min_le_left ..)).trans hv.unit
  have hu := uMac_pos (one_lt_two.trans_le a.c.large) n
  have he : signal k r * gateAllowance m = DiagramBounds.size v.prep.pile * uMac k n := by
    rw [← hm, gateAllowance_menu, hn, JointCast.native_scale]
    ring
  rw [he]
  apply phase_follow hu.le
  intro j
  filter_upwards [(v.mesh.signalAt (retained a) hv.field j).rates n] with i hi
  exact hi.mono (a.c.pod.W.t_pos i) (mul_le_of_le_one_left hu.le hh)

variable (v : Paired a I w η J ε e) (he : 0 < ε)
    (inner : ∀ β ≤ w.βmax, ∀ z : ℂ, ‖z‖ ≤ Real.exp (-w.C * k) → z ∈ specDom (k ^ β))
    {r n : ℕ} (cal : WindowCalendar w k e)
    {b : (fest I (melodies k η)).Cast} (hb : b.n = r + 3)
    (φ : Phases n) (disk : (v.seed he inner).Disk b)
    {m m' : Menu} (hm : v.moving.prep.meal.menu = m) (hm' : v.scalar.prep.meal.menu = m')
    (hr : Rates ((fest I (melodies k v.η')).K b.n) a.c.pod v.scalar.ℓ v.scalar.place
      (v.scalar.gates b.n))
    (θ : Circle → Spin) (z : UnitAddTorus (Fin n)) (t : Spin)

local notation "mark" => SamplingData.sample (Paired.sampling v he inner) cal r b hb φ
local notation "chart₀" => Seeds.Realized.chart (mark) disk
local notation "src₀" => calibratedSource v he inner b (same v.moving.prep.meal hm)
local notation "src₁" => atSlot v.scalar.prep.meal (same v.scalar.prep.meal hm')
local notation "leftG" => fun j => LeafLinks.sampled (chart₀) ((src₀) j) θ z
local notation "rightG" => fun j => AdmissibleGate.toDoor
  (Tracks.gate (tracks hr ((src₁) j)) (fun _ => t))

/-- The actual physical moving gate on the sampled array. -/
theorem moving_within (l : Slot (LeafPlacement.layout m)) :
    Within (W := a.c.pod.W) ((leftG) l) (signal k r * gateAllowance m) :=
  sampled_within (c := chart₀) ((src₀) l)
    (program_phase (a := a) (I := I) v.moving v.move hm hb _) θ z

omit [Arena.Facts] in
include hb in
/-- The actual scalar gate, for every choice of the private angle. -/
theorem scalar_within (l : Slot (LeafPlacement.layout m')) :
    Within (W := a.c.pod.W) ((rightG) l) (signal k r * gateAllowance m') :=
  (program_phase (a := a) (I := I) v.scalar v.fixed hm' hb ((src₁) l)).scalar
    (tracks hr ((src₁) l)) t

variable {R : Type} {u : R → List ℝ} {τ₀ C K ζ : ℝ}
    (hf : Fits (Sum.elim (pairSites k m m') u) τ₀)
    (F : SignalTerms.Tree R) (q : ℕ) (hc : 0 < C) (hz : 0 < ζ)

local notation "plan" => pairDesign hf F q hc K hz

/-- The copied letters of the paired physical design have a common
bound chosen from the two menus, before the calendar and replica. -/
theorem physical_within (hK : gateAllowance m + gateAllowance m' ≤ K)
    (D : ∀ l, Fin ((plan).g l) → ThermalReg a.c.pod.W.thermalScale)
    (cf : ∀ l j i, GHZ.Config (D l j i))
    (π : ∀ l i, ((chart₀).X.post ◇ (chart₀).Y.post) i ≃ ∀ j, D l j i) :
    ∀ i, Within (W := a.c.pod.W)
      (physicalCopies (c := chart₀) (plan)
        (fun l => pairedGate ((leftG) l.1) ((rightG) l.2)) D cf π i) (signal k r * K) :=
  paired_copies_within (c := chart₀) (plan) (Y := (chart₀).Y.post)
    (fun l => (leftG) l.1) (fun l => (rightG) l.2)
    D cf π (signal_pos (one_lt_two.trans_le a.c.large) r).le hK
    (add_nonneg (gateAllowance_nonneg m) (gateAllowance_nonneg m'))
    (fun l => moving_within v he inner cal hb φ disk hm θ z l.1)
    (fun l => scalar_within v hb hm' hr t l.2)

end Programs

end
end SectionConjecture.LogBound.PriceChange

import SectionConjecture.LogBound.PassiveWindows.MarkedSource
import SectionConjecture.LogBound.PassiveWindows.Costs
import SectionConjecture.LogBound.BoundaryCosts.CenteredModes
import SectionConjecture.LogBound.ScanReading.Dials

/-!
# Calibration with the original moving matrices

In Appendix A (trcal 449–495), the scalar transport is measured using the centred gate.
The original moving matrix may differ from this gate by a scalar. Transfer its logarithmic
shift to the auxiliary compilation before scanning. The same two terms work at every
marking, with a different pair of diagonal gates at each marking.

`pivots_dialled` keeps the arithmetic price expressions and row multiplier of Lemma 22.2.
`MarkedSource.dialledAt` charges the shifts once at the original signal, before the
marked source is repeated. See #2722, E2.9.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.ScanReading

noncomputable section

open OAI.NumberTheory.Transcendence
open Tensor Schanuel Schanuel.Presentation Schanuel.Pairing Schanuel.Window
open Schanuel.Circuit
open WindowPrice (Gates gate)

variable {ι α : Type} {P : ℕ} [NeZero P] {u v : Term α}
  {m : ι → ℕ} [∀ i, NeZero (m i)]
  {W : Env ι} {X : ThermalReg W.thermalScale} [Presentation.Sound]

/-- Read the original compiled terms through raw last matrices, given their two full image
cells. Taking plates before scanning gives the signed reading of Lemma 22.2 (`eq:tworows`). -/
def Compiled.rawReading (p : Fin P) (A : Compiled W (beltP P m ◇ X) u v)
    (L : Gates X.toReg) (Q : (rackP m ◇ X) ⇝ (rackP m ◇ X))
    (x y : Cell W (beltP P m ◇ X))
    (hx : Pushes (u.read fun a => (A.V a).enter A.g) x (gate (gates P m L) false))
    (hy : Pushes (v.read fun a => (A.V a).enter A.g) y (gate (gates P m L) true)) :
    WindowPrice.Reading u v P := by
  have hplate (b : Bool) (z : Term α) (c : Cell W (beltP P m ◇ X))
      (hc : Pushes (z.read fun a => (A.V a).enter A.g) c (gate (gates P m L) b)) :
      c.plate (paired W _) = WindowPrice.operand A.family (gates P m L) b z := by
    have h := (hc.plate (paired W ((beltP P m ◇ X).toReg))).symm
    rw [evaluate A.hg z] at h
    exact h
  exact complex p A.family L Q x y (hplate false u x hx) (hplate true v y hy)
    (bounded A.hg A.left) (bounded A.hg A.right)

end
end SectionConjecture.LogBound.ScanReading

namespace SectionConjecture.LogBound.PassiveWindows

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit ShiftedLattice CAT Window
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost
open Construction JointPlan Flags ProductDisks
open Schanuel.Pairing WindowErrors FinitePanels Volume OperandTests Filter
open scoped Classical Kronecker

local instance dialledInterpolation : InterpolationSystem := recovery.sky

attribute [local instance] Arch.nonzero
attribute [local instance] Operands.lattice Operands.book Operands.metric Operands.priced

variable {α : Type} {u v : Term α} {P d n : ℕ} {r : Regime} {k : ℝ}

namespace Terms

variable {c : ProductDisks.Chart r k P d} [NeZero P] {p : Factors c}

/-- The arithmetic moving matrix on the active register and its image on the full
belt. The logarithmic scalar relating it to the centred gate is fixed on each cloud. -/
structure RawGate (a : Terms u v p) (s : ℝ) where
  matrix : ∀ i : c.ι, (Matrix (a.X i) (a.X i) ℂ)ˣ
  image : a.program.full
  scale : ∀ i, (matrix i).val = (Real.exp (s / c.F.W.t i) : ℂ) • (a.T false).mat i
  pushes : Pushes (a.program.output u) image
    (fun i => (MatrixIso.ident (beltP P c.w.m)).mat i ⊗ₖ (matrix i).val)

variable {a : Terms u v p} {s : ℝ}

/-- Construct the full image directly from the scalar identity on the active register.
No existence assumption on the raw image is needed. -/
def RawGate.ofScale (a : Terms u v p) (s : ℝ)
    (M : ∀ i : c.ι, (Matrix (a.X i) (a.X i) ℂ)ˣ)
    (hM : ∀ i, (M i).val = (Real.exp (s / c.F.W.t i) : ℂ) • (a.T false).mat i) :
    a.RawGate s where
  matrix := M
  image := shift (a.A.full a.T false u) s
  scale := hM
  pushes := by
    rw [ScanReading.Compiled.full, ScanReading.enter_eq_run]
    refine (BoundaryCosts.pushes_run_shift _ _ s).congr fun i => ?_
    rw [hM i, Matrix.kronecker_smul]

/-- The shift on the original input recovers the raw moving image exactly. -/
theorem RawGate.enter_shift (G : a.RawGate s) :
    ((MatrixIso.ident (beltP P c.w.m)).par (a.T false)).enter
      (shift (a.program.output u) s) = G.image := by
  rw [ScanReading.enter_eq_run, BoundaryCosts.run_shift_cell]
  apply (BoundaryCosts.pushes_run_shift _ _ _).unique
  refine G.pushes.congr fun i => ?_
  rw [G.scale i, Matrix.kronecker_smul]

/-- The raw moving matrix paired with the original reference gate. -/
def RawGate.gates (G : a.RawGate s) : WindowPrice.Gates a.X.toReg :=
  fun i b => bif b then ScanReading.unit (a.T true) i else G.matrix i

/-- Read the original two expressions at the prescribed window. Only the moving
matrix changes, and its image is taken before the scan. -/
def RawGate.reading (G : a.RawGate s) (i : Fin P) : WindowPrice.Reading u v P := by
  refine a.A.rawReading i G.gates (a.program.Q i) G.image (a.A.full a.T true v)
    G.pushes ?_
  rw [ScanReading.Compiled.full, ScanReading.enter_eq_run]
  exact Cell.pushes_run _ _

/-- Data for two dials on the frequency register of one marking.
The bound `C` on the shift is shared by the whole list. -/
structure Dials (a : Terms u v p) (C s : ℝ) where
  x : Cell c.F.W a.X
  product : a.A.g = cellO c.F.W (beltP P c.w.m) ⊠ x
  size : ∀ᶠ i in c.F.W.thermalScale.U,
    2 ≤ Fintype.card (beltP (w := c.F.W.thermalScale) P c.w.m i)
  bound : |s| ≤ C

variable {a : Terms u v p} {C s : ℝ}

/-- The arithmetic template already has the required origin factor. Two or more
windows suffice for the dials, independently of the size of each window. -/
def Dials.ofArchCode {H K ζ R : ℝ} {hH : 0 < H}
    (B : GatedTrees.Pair α hH K ζ) (hR : 0 < R)
    (a : Terms (B.term R false) (B.term R true) p)
    (G : ScanReading.Product c.F.W a.X)
    (V : α → (beltP P c.w.m ◇ a.X) ⇝ (beltP P c.w.m ◇ a.X))
    (ho : V B.o = idG)
    (hA : a.A = GatedTrees.archCode (G := G) B hR V ho)
    (hP : 2 ≤ P) (hs : |s| ≤ C) : a.Dials C s where
  x := G.x
  product := by
    rw [hA]
    rfl
  size := by
    filter_upwards with i
    change 2 ≤ Fintype.card (Fin (P * c.w.m i))
    rw [Fintype.card_fin]
    exact hP.trans (Nat.le_mul_of_pos_right _ (NeZero.pos _))
  bound := hs

/-- Change only the compiled bank instructions. The gate, the auxiliary factors and the
two geometric inputs stay fixed. -/
def Dials.terms (D : a.Dials C s) :
    Terms (ScanReading.dialTerm C u) (v.map Sum.inl) p where
  X := a.X
  S := a.S
  j := a.j
  s := a.s
  A := a.A.dialled D.x D.product _ C s
    (ScanReading.two_dials _ D.size (by linarith [neg_abs_le s, D.bound]))
  T := a.T
  Q := a.Q
  x := a.x
  y := a.y
  full := a.full

/-- Only the moving output acquires the scalar shift. -/
theorem Dials.output_left (D : a.Dials C s) :
    D.terms.program.output (ScanReading.dialTerm C u) = shift (a.program.output u) s :=
  a.A.dialled_left D.x D.product _ C s
    (ScanReading.two_dials _ D.size (by linarith [neg_abs_le s, D.bound]))

/-- The reference uses the original leaves. -/
theorem Dials.output_right (D : a.Dials C s) :
    D.terms.program.output (v.map Sum.inl) = a.program.output v :=
  a.A.dialled_right D.x D.product _ C s
    (ScanReading.two_dials _ D.size (by linarith [neg_abs_le s, D.bound]))

/-- The extra cost is charged once, on the full array before taking windows. -/
theorem Dials.dist_moving_le (D : a.Dials C s) :
    dist (D.terms.program.output (ScanReading.dialTerm C u)) D.terms.moving ≤
      dist (a.program.output u) a.moving + |s| := by
  rw [D.output_left]
  exact ScanReading.dist_shift_le (a.program.output u) a.moving s

/-- The comparison to the reference has exactly the old error. -/
theorem Dials.dist_target (D : a.Dials C s) :
    dist (D.terms.program.output (v.map Sum.inl)) D.terms.target =
      dist (a.program.output v) a.target := by
  rw [D.output_right]
  rfl

end Terms

variable {q : Grouped r k d} [NeZero q.P]
    {p : ∀ j, Factors (q.v j)} (a : ∀ j, Terms u v (p j))
    (e : Fin n ≃ Fin q.n) {R : ℝ} (hn : 0 < n) (hr : 0 < R)
    {s : Fin q.m → ℝ} (G : ∀ j, (a j).RawGate (s j))

/-- The arithmetic readings in their original order, with the original terms. -/
def rawReadings (i : Fin n) : WindowPrice.Reading u v q.P :=
  (G (labels q e i).1).reading (labels q e i).2

/-- The two auxiliary expressions give precisely the raw operands at every sampled
position, although their syntax and weights can differ from the arithmetic ones. -/
theorem prices_dialled {C : ℝ} (D : ∀ j, (a j).Dials C (s j)) :
    prices (fun j => (D j).terms) e hn hr = WindowPrice.operands (rawReadings a e G) hn hr := by
  let op := prices a e hn hr
  let b := fun j => (D j).terms
  refine congrArg₂ (fun l r : ∀ i, op.X i => { op with x := l, y := r })
    (x := (prices b e hn hr).x) (x' := (WindowPrice.operands (rawReadings a e G) hn hr).x)
    (y := (prices b e hn hr).y) (y' := op.y) ?_ ?_
  · funext i
    let j := (labels q e i).1
    change (b j).program.left ((b j).program.output (ScanReading.dialTerm C u))
      (labels q e i).2 = scan (labels q e i).2 (G j).image
    rw [show (b j).program.output _ = _ from (D j).output_left]
    exact congrArg (scan (labels q e i).2) (G j).enter_shift
  · funext i
    let j := (labels q e i).1
    change (b j).program.right ((b j).program.output (v.map Sum.inl)) (labels q e i).2 =
      (a j).program.right ((a j).program.output v) (labels q e i).2
    rw [show (b j).program.output _ = _ from (D j).output_right]
    rfl

/-- In particular, the signed comparison of §22.2 uses the original row multiplier,
even though we can measure its operands using the two auxiliary expressions. -/
theorem pivots_dialled {C : ℝ} (D : ∀ j, (a j).Dials C (s j)) (t : ℝ)
    (h : ∀ i, (rawReadings a e G i).Converges (R * t)) :
    (WindowPrice.prices (rawReadings a e G) (R * t)).Pivots
      (prices (fun j => (D j).terms) e hn hr) (Output.Family.weight u v q.P) t := by
  rw [prices_dialled a e hn hr G D]
  exact WindowPrice.pivots _ hn hr (Nat.cast_pos.mpr (NeZero.pos _)) t h

namespace MarkedSource

variable {m : ℕ} {Γ : Type} {β ε : ℝ} {z : UnitAddTorus (Fin d)}
    {X : Γ → ℝ} {op : Operands.{1} n} (S : MarkedSource q m z X op β ε)
    {t : Fin q.m → ℝ} (L : ∀ j, (S.a j).RawGate (t j))
    {C : ℝ} (D : ∀ j, (S.a j).Dials C (t j))

/-- The arithmetic operands at the original signal, before the auxiliary recompilation. -/
abbrev rawOperands : Operands.{1} n :=
  WindowPrice.operands (rawReadings S.a S.e L) S.hn S.hr

/-- Auxiliary instructions for a source measured with centred gates. The shift is
charged to the moving error at the original signal. Its root mean square bound `δ`
can be smaller than the common bound `C` used for choosing one syntax. All other
measurements keep their original witnesses on the same ordered charts. -/
def dialledAt (hβ : 0 ≤ β) {δ : ℝ} (hδ : 0 ≤ δ)
    (ht : ∑ j, |t j| ^ 2 ≤ q.m * δ ^ 2) :
    MarkedSource q m z X (S.rawOperands L) (β + δ / signal k m) ε := by
  refine {
    α := S.α ⊕ Bool × S.α
    u := ScanReading.dialTerm C S.u
    v := S.v.map Sum.inl
    p := S.p
    a := fun j => (D j).terms
    e := S.e
    lift := S.lift
    hn := S.hn
    hr := S.hr
    same := prices_dialled S.a S.e S.hn S.hr L D
    b := S.b
    scale := S.scale
    first := ?_
    second := ?_
    cost := S.cost
    scalar := S.scalar
    geometric := S.geometric }
  · rw [add_mul, div_mul_cancel₀ _ S.hr.ne']
    exact sum_sq_le_add (mul_nonneg hβ S.hr.le) hδ (fun _ => dist_nonneg)
      (fun j => (D j).dist_moving_le) S.first ht
  · simp only [Terms.Dials.dist_target]
    rw [add_mul, div_mul_cancel₀ _ S.hr.ne']
    exact S.second.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_nonneg hβ S.hr.le) (le_add_of_nonneg_right hδ) 2)
      (Nat.cast_nonneg _))

/-- With one uniform bound the auxiliary measurements cost at most `C / signal k m`
extra. Both the marked lift and the ordering at infinity are those of the given source. -/
def dialledNative (hβ : 0 ≤ β) (hC : 0 ≤ C) (he : 0 ≤ ε) :
    NativeSource q m z (X ∘ S.index) (S.rawOperands L) (β + C / signal k m) ε := by
  have ht : ∑ j, |t j| ^ 2 ≤ q.m * C ^ 2 := by
    simpa using Finset.sum_le_sum (s := Finset.univ) fun j _ =>
      pow_le_pow_left₀ (abs_nonneg _) (D j).bound 2
  exact (S.dialledAt L D hβ hC ht).native he

end MarkedSource

end
end SectionConjecture.LogBound.PassiveWindows

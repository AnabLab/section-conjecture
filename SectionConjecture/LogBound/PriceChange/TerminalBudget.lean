import SectionConjecture.LogBound.ArcGates.CompositeEval
import SectionConjecture.LogBound.FullRows.LeafSeries
import SectionConjecture.LogBound.FullRows.Scalar
import SectionConjecture.LogBound.ScalarGates.MixedArch
import SectionConjecture.LogBound.ScalarGates.PureMid
import OAI.NumberTheory.Transcendence.VolumeComparison.ArithmeticTests.ArithmeticGates

/-!
# The terminal gate in additive Taylor coordinates

Trmean 22–31, trchoice 61–88 and Proof-LastGates §§2–3.
An aligned arc step reads a relative gate with labels first.
Place its Taylor register first and undo the two diagonal changes of
coordinates. Changing both endpoint markings then gives the exact
additive port used by the scalar transport estimate.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange.TerminalBudget

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux PeriodBounds Groups
open PadicSchanuel FourierFrames Polylogarithm
open ArcGates ScalarGates TorusActions TorusCovariance FullRows
open Equiv (Perm)
open scoped Kronecker

variable {J K Λ : Type} [Fintype J] [Field K] [Fintype Λ] [DecidableEq Λ]
    (D : ℕ) (p : Port J K .arch)

private def diagonalUnit (u : (Puiseux J K)ˣ) : Air J K (Fin D) where
  val := modeScale D (u : Puiseux J K)
  inv := modeScale D (↑u⁻¹ : Puiseux J K)
  val_inv := by simp [modeScale, Matrix.diagonal_mul_diagonal, ← mul_pow]
  inv_val := by simp [modeScale, Matrix.diagonal_mul_diagonal, ← mul_pow]

private theorem diagonal_absolute {u : Puiseux J K} (hu : Absolute p.σ p.z u) :
    AbsoluteM p.σ p.z (modeScale D u) := by
  intro i j
  rw [modeScale, Matrix.diagonal_apply]
  split
  · exact absolute_pow hu _
  · exact absolute_zero

private theorem diagonal_eval {u : Puiseux J K} (hu : Absolute p.σ p.z u) :
    p.evalM (modeScale D u) = modeScale D (eval p.σ p.z u : ℂ) := by
  ext i j
  simp only [Port.evalM_apply, modeScale, Matrix.diagonal_apply]
  split
  · exact eval_pow' hu _
  · exact eval_zero

variable {S : Shape} {n : ℕ} [NeZero n] (pc : GL S.Wire (ZMod n) →* Perm Λ)
    {i : S.Q} {x y : S.Q → ℂˣ}

private def mark (J K : Type) [Field K] (a b : Endpoint n x) : Air J K (Fin D × Λ) :=
  glTens (1, glPerm _ (pc (between a b)))

private theorem mark_absolute (a b : Endpoint n x) :
    AbsoluteGate p.σ p.z (mark D pc J K a b) :=
  AbsoluteGate.one.kron (AbsoluteGate.perm _)

private theorem mark_eval (a b : Endpoint n x) :
    p.evalM (mark D pc J K a b).val = (extra pc D a b).val := by
  change p.evalM ((1 : Matrix (Fin D) (Fin D) (Puiseux J K)) ⊗ₖ (pc (between a b)).pmat _) = _
  rw [Port.evalM_kron (Port.Clear.one (p := p)).abs (Port.Clear.pmat _).abs,
    Port.evalM_one, Port.evalM_pmat]
  rfl

private theorem inverse_eval {X : Type} [Fintype X] [DecidableEq X]
    {u : Air J K X} (hu : AbsoluteGate p.σ p.z u)
    {U : GL X ℂ} (h : p.evalM u.val = U.val) :
    p.evalM (u⁻¹).val = U.inv := by
  rw [show (u⁻¹).val = u.inv from rfl, ← Matrix.mul_one (p.evalM u.inv), ← U.val_inv,
    ← Matrix.mul_assoc, ← h, ← Port.evalM_mul hu.2 hu.1, u.inv_val, Port.evalM_one,
    Matrix.one_mul]

variable [CharZero K] (c : S.Code) (A : Route n i x y) (a : Endpoint n x) (b : Endpoint n y)
    {ζ : K} (hζ : IsPrimitiveRoot ζ n) (mon : S.active c i → Puiseux J K)
    (deg : S.active c i → ℕ) (l r : ArcCentre J K)

local notation "step₀" => arcGateUnit D hζ (sheetAction_add pc c i)
  (translationAction_add pc i) mon deg l r
local notation "swap₀" => Equiv.prodComm Λ (Fin D)
variable (u v : (Puiseux J K)ˣ) (g : Air J K (Λ × Fin D))

local notation "left₀" => glTens (diagonalUnit D (u ^ n), (1 : Air J K Λ))
local notation "right₀" => glTens (diagonalUnit D (v ^ n), (1 : Air J K Λ))

/-- Restore additive coordinates on the Taylor modes and apply the
given endpoint markings, allowing Laurent units as moving roots. -/
def ofRelative : Air J K (Fin D × Λ) :=
  mark D pc J K A.right b * ((right₀)⁻¹ * (glReindex (swap₀) g * (left₀))) *
    (mark D pc J K A.left a)⁻¹

/-- The arithmetic arc action on the cold modes and scalar labels. -/
def additive : Air J K (Fin D × Λ) :=
  ofRelative D pc A a b l.root r.root (step₀)

variable (ν : AbsoluteValue ℂ ℝ)

omit [NeZero n] [CharZero K] in
private theorem centre_eval {u : (Puiseux J K)ˣ} (ha : Absolute p.σ p.z (u : Puiseux J K))
    (z : Endpoint n x) (h : eval p.σ p.z (u : Puiseux J K) = (z.r i : ℂ)) :
    p.evalM (glTens (diagonalUnit D (u ^ n), (1 : Air J K Λ))).val =
      modeScale D (x i : ℂ) ⊗ₖ (1 : Matrix Λ Λ ℂ) := by
  change p.evalM (modeScale D ((↑(u ^ n)) : Puiseux J K) ⊗ₖ (1 : Matrix Λ Λ (Puiseux J K))) = _
  rw [Units.val_pow_eq_pow_val,
    Port.evalM_kron (diagonal_absolute D p (absolute_pow ha n)) (Port.Clear.one (p := p)).abs,
    Port.evalM_one, diagonal_eval D p (absolute_pow ha n), eval_pow' ha, h,
    ← Units.val_pow_eq_pow_val, z.power]

omit [CharZero K] [NeZero n] in
private theorem diagonal_pow_absolute {w : (Puiseux J K)ˣ}
    (hw : Absolute p.σ p.z (w : Puiseux J K)) (hi : Absolute p.σ p.z (↑w⁻¹ : Puiseux J K)) :
    AbsoluteGate p.σ p.z (diagonalUnit D (w ^ n)) := by
  constructor
  · apply diagonal_absolute
    rw [Units.val_pow_eq_pow_val]
    exact absolute_pow hw n
  · apply diagonal_absolute
    rw [← inv_pow, Units.val_pow_eq_pow_val]
    exact absolute_pow hi n

omit [CharZero K] in
/-- Read a stored relative Taylor step as the additive port of the
same route. No additional growth or smallness conditions are used. -/
theorem ofRelative_eval
    (h₀ : AbsoluteGate p.σ p.z g)
    (hu : Absolute p.σ p.z (u : Puiseux J K)) (hu' : Absolute p.σ p.z (↑u⁻¹ : Puiseux J K))
    (hv : Absolute p.σ p.z (v : Puiseux J K)) (hv' : Absolute p.σ p.z (↑v⁻¹ : Puiseux J K))
    (hleft : eval p.σ p.z u = A.left.r i) (hright : eval p.σ p.z v = A.right.r i)
    (hrel : (p.evalM g.val).reindex (swap₀) (swap₀) =
      (A.relPort pc ν c D A.left A.right).val) :
    AbsoluteGate p.σ p.z (ofRelative D pc A a b u v g) ∧
      p.evalM (ofRelative D pc A a b u v g).val = (A.port pc ν c D a b).val := by
  have hl := diagonal_pow_absolute D p (n := n) hu hu'
  have hr := diagonal_pow_absolute D p (n := n) hv hv'
  have h₁ : AbsoluteGate p.σ p.z (left₀) := hl.kron AbsoluteGate.one
  have h₂ : AbsoluteGate p.σ p.z (right₀) := hr.kron AbsoluteGate.one
  have h₃ : AbsoluteGate p.σ p.z (right₀)⁻¹ := ⟨h₂.2, h₂.1⟩
  have h₄ := (h₀.reindex (swap₀)).mul h₁
  have ha := mark_absolute D p pc A.left a
  have hai : AbsoluteGate p.σ p.z (mark D pc J K A.left a)⁻¹ := ⟨ha.2, ha.1⟩
  have hb := mark_absolute D p pc A.right b
  refine ⟨(hb.mul (h₃.mul h₄)).mul hai, ?_⟩
  have eq : p.evalM (glReindex (swap₀) g * (left₀)).val =
      p.evalM (right₀).val * (A.basic pc ν c D).val := by
    rw [Units.val_mul, Port.evalM_mul (h₀.reindex (swap₀)).1 h₁.1,
      centre_eval D p hu A.left hleft, centre_eval D p hv A.right hright]
    change (p.evalM g.val).reindex (swap₀) (swap₀) * (scaleModes D (x i)).val = _
    rw [hrel, Route.relPort_self, Units.val_mul, Matrix.mul_assoc,
      show ((scaleModes (m := Λ) D (x i))⁻¹).val * (scaleModes D (x i)).val = 1
        from (scaleModes D (x i)).inv_val, Matrix.mul_one]
    rfl
  rw [ofRelative, Units.val_mul, Port.evalM_mul (hb.mul (h₃.mul h₄)).1 hai.1,
    Units.val_mul, Port.evalM_mul hb.1 (h₃.mul h₄).1,
    Units.val_mul, Port.evalM_mul h₃.1 h₄.1, eq,
    ← Matrix.mul_assoc (p.evalM ((right₀)⁻¹).val),
    ← Port.evalM_mul h₃.1 h₂.1, ← Units.val_mul, inv_mul_cancel, Units.val_one, Port.evalM_one,
    Matrix.one_mul, mark_eval,
    inverse_eval p ha (mark_eval D p pc A.left a)]
  rfl

/-- Read the scalar transport in the exact markings of the motor.
The same port supplies both absolute convergence tests. -/
theorem additive_eval
    (aligned : ArcStepAligned (σ := p.σ) (z := p.z) (RingHom.id ℂ) ν c A ζ mon deg l r)
    (hv : Radicals.Tame n ν) (hx : Small ν c i x) (hy : Small ν c i y) :
    AbsoluteGate p.σ p.z (additive D pc c A a b hζ mon deg l r) ∧
      p.evalM (additive D pc c A a b hζ mon deg l r).val = (A.port pc ν c D a b).val := by
  have h₀ : AbsoluteGate p.σ p.z (step₀) :=
    ⟨aligned.absoluteM D, aligned.absoluteM_back D⟩
  exact ofRelative_eval D p pc c A a b l.root r.root (step₀) ν h₀
    aligned.conv_left.absolute_root aligned.conv_left.absolute_root_inv
    aligned.conv_right.absolute_root aligned.conv_right.absolute_root_inv
    aligned.root_left aligned.root_right
    (eq_relPort_of_basic pc A (aligned.basic (pc := pc) D hv hx hy))

/-! ## Reading the two centres from the archimedean estimates -/

section Alignment

open PolyAction (monoEval)

variable {e : J → ℕ+} {h : J → ℝ} (d : ℕ) {β : S.active c i → ℝ}
    (hν : ∀ z, ν z = ‖z‖) (hm : ∀ u, Based (mon u)) (hd : ∀ u, deg u = u.val i)
    (hmon : ∀ u, Bill e none p.σ h 0 (β u) (mon u))
    (hz : ∀ j, ‖p.z j‖ < rad e h j)

include hν hm hd hmon hz hζ

private theorem read_centre {b₀ b₁ : ℝ}
    (u : ArcCentre J K) (z : Endpoint n x)
    (hu : Bill e none p.σ h 0 b₀ (u.root : Puiseux J K))
    (hu' : Bill e none p.σ h 0 b₁ (↑u.root⁻¹ : Puiseux J K))
    (hc : ∀ t, β t + deg t * (b₀ + infinity none / n) ≤ rootCost none n d)
    (hgen : p.σ ζ = z.ζ) (hr : eval p.σ p.z u.root = z.r i)
    (hmark : ∀ t, eval p.σ p.z (mon t) =
      monoEval t.val (Function.update (fun j => (z.r j : ℂ)) i 1)) :
    ArcRootsConverge p.σ p.z n ζ u.root mon deg ∧ Small ν c i x ∧
      ∀ s, eval p.σ p.z (sheetRoot n ζ
        (fun t => mon t * (u.root : Puiseux J K) ^ deg t) s : Puiseux J K) =
        (actual ν c i z).w s := by
  let H := ySlopes (10 * wild none n) h
  have hy : 10 * wild none n ≤ H none / (yOrders e none : ℕ) := by
    simp [H, ySlopes, yOrders]
  have conv := arcRootsConverge_of_bill_arch (e := yOrders e) (h := H)
    hζ d hm hmon hu hu' hc hy hz
  refine ⟨conv, small_of_bill_arch (e := yOrders e) (h := H)
    hν d hmon hu hc hd hz z hr hmark, fun s => ?_⟩
  have harg := map_eval_sheetArg (v := none) (σ := p.σ) (z := p.z) (ζ := ζ)
    (r := fun j => (z.r j : ℂ)) (RingHom.id ℂ)
    conv.absolute_root conv.marked hd hr hmark s
  simp only [RingHom.id_apply] at harg
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hneg : (-2 : ℝ) / n < 0 := div_neg_of_neg_of_pos (by norm_num) hn
  rw [eval_sheetRoot_eq_branchRoot_arch hν hζ (fun t => (hm t).mul (u.aground.pow _))
    (bill_sheetBase_arch d hmon hu hc) hneg (fun j => (hz j).le) s, harg, hgen]
  rfl

/-- The same root bills and inequalities used for storage give the
principal branches and the smallness tests at infinity. Only the
generator, the two moving roots and the stationary monomials must be
matched to the prescribed route. -/
theorem additive_eval_of_bill {bl bl' br br' : ℝ}
    (hl : Bill e none p.σ h 0 bl (l.root : Puiseux J K))
    (hl' : Bill e none p.σ h 0 bl' (↑l.root⁻¹ : Puiseux J K))
    (hr : Bill e none p.σ h 0 br (r.root : Puiseux J K))
    (hr' : Bill e none p.σ h 0 br' (↑r.root⁻¹ : Puiseux J K))
    (hbl : ∀ t, β t + deg t * (bl + infinity none / n) ≤ rootCost none n d)
    (hbr : ∀ t, β t + deg t * (br + infinity none / n) ≤ rootCost none n d)
    (hgen : p.σ ζ = A.left.ζ)
    (hleft : eval p.σ p.z l.root = A.left.r i) (hright : eval p.σ p.z r.root = A.right.r i)
    (hmark : ∀ t, eval p.σ p.z (mon t) =
      monoEval t.val (Function.update (fun j => (A.left.r j : ℂ)) i 1)) :
    AbsoluteGate p.σ p.z (additive D pc c A a b hζ mon deg l r) ∧
      p.evalM (additive D pc c A a b hζ mon deg l r).val = (A.port pc ν c D a b).val := by
  obtain ⟨cl, hx, sl⟩ := read_centre p c hζ mon deg ν d hν hm hd hmon hz l A.left
    hl hl' hbl hgen hleft hmark
  obtain ⟨cr, hy, sr⟩ := read_centre p c hζ mon deg ν d hν hm hd hmon hz r A.right
    hr hr' hbr (hgen.trans (congrArg Units.val A.gen)) hright
    (fun t => (hmark t).trans (congrArg _ (update_left_eq_right A)))
  exact additive_eval D p pc c A a b hζ mon deg l r ν
    ⟨cl, cr, hm, hd, hgen, hleft, hright, hmark, sl, sr⟩ (Or.inl hν) hx hy

end Alignment

variable [NumberField K] {e : J → ℕ+}

omit [CharZero K] in
private theorem mark_free (a b : Endpoint n x) :
    (0 : GrowthBudget K e).Carries (mark D pc J K a b) := by
  have h := ((0 : GrowthBudget K e).carries_one (X := Fin D)).kron
    ((0 : GrowthBudget K e).carries_glPerm (pc (between a b)))
  rwa [GrowthBudget.zero_merge] at h

/-- Rates of an endpoint root and its inverse, at a common price.
A regular endpoint admits a price with zero pole part. -/
def RootPaid (s : GrowthBudget K e) (u : (Puiseux J K)ˣ) : Prop :=
  (∀ v σ, Bill e v σ (s.h v σ) s.m (s.b v σ) (u : Puiseux J K)) ∧
    (∀ v σ, Bill e v σ (s.h v σ) s.m (s.b v σ) (↑u⁻¹ : Puiseux J K))

/-- The diagonal uses powers of the centre up to the Taylor order.
The entrywise estimate costs an additional twice the order at infinity. -/
def modePrice (n : ℕ) (s : GrowthBudget K e) : GrowthBudget K e :=
  (s.dilate (n * D)).puff (D + (D : ℝ))

omit [CharZero K] [NeZero n] in
private theorem diagonal_paid {s : GrowthBudget K e} {u : Puiseux J K}
    (hu : ∀ v σ, Bill e v σ (s.h v σ) s.m (s.b v σ) u) :
    (modePrice D n s).Full (modeScale D (u ^ n)) := by
  have h : ∀ v σ, Quote e v σ (s.h v σ) (s.dilate (n * D)).m
      ((s.dilate (n * D)).b v σ + infinity v * (Fintype.card (Fin D) +
        (Fintype.card (Fin D) : ℝ))) (modeScale D (u ^ n)) := by
    intro v σ
    apply quote_entries
    intro k l
    rw [modeScale, Matrix.diagonal_apply]
    split
    · rw [← pow_mul]
      have hs := GrowthBudget.dilate_mono (le_refl s) (Nat.mul_le_mul_left n k.isLt.le)
      refine ((hu v σ).pow (n * (k : ℕ))).mono le_rfl (s.h_nonneg v σ) ?_ (hs.2.1 v σ)
      intro j
      simpa [nsmul_eq_mul] using hs.1 j
    · exact bill_zero
  refine ⟨(h none (Classical.choice (inferInstance : Nonempty (K →+* ℂ)))).pole, fun v σ => ?_⟩
  apply ((h v σ).mono_b _).bulk
  simp only [modePrice, GrowthBudget.puff_b, infinity, Fintype.card_fin]
  split <;> simp

omit [CharZero K] [NeZero n] in
private theorem scale_paid {s : GrowthBudget K e} {u : (Puiseux J K)ˣ}
    (hu : RootPaid s u) :
    (modePrice D n s).Carries (glTens (diagonalUnit D (u ^ n), (1 : Air J K Λ))) := by
  have hd : (modePrice D n s).Carries (diagonalUnit D (u ^ n)) := by
    constructor
    · change (modePrice D n s).Full (modeScale D (↑(u ^ n) : Puiseux J K))
      rw [Units.val_pow_eq_pow_val]
      exact diagonal_paid D hu.1
    · change (modePrice D n s).Full (modeScale D (↑(u ^ n)⁻¹ : Puiseux J K))
      rw [← inv_pow, Units.val_pow_eq_pow_val]
      exact diagonal_paid D hu.2
  simpa only [GrowthBudget.merge_zero] using hd.kron ((0 : GrowthBudget K e).carries_one (X := Λ))

/-- Charge the original arithmetic gate once and the diagonal of
each centre once. The endpoint permutations have zero price. -/
def price (n : ℕ) (s left right : GrowthBudget K e) : GrowthBudget K e :=
  (modePrice D n right).merge (s.merge (modePrice D n left))

omit [CharZero K] in
theorem ofRelative_paid {φ : K →+* qbar} {s left right : GrowthBudget K e}
    (hs : Stored φ s (upU φ g)) (hl : RootPaid left u) (hr : RootPaid right v) :
    (price D n s left right).Carries (ofRelative D pc A a b u v g) := by
  have h := hs.carries
  rw [downU_up] at h
  have h₀ := (h.reindex (swap₀)).mul (scale_paid D (n := n) hl)
  have h₁ := (scale_paid D (n := n) hr).inv.mul h₀
  simpa only [price, ofRelative, GrowthBudget.merge_zero, GrowthBudget.zero_merge] using
    ((mark_free D pc (e := e) (K := K) A.right b).mul h₁).mul
      (mark_free D pc A.left a).inv

theorem additive_paid {φ : K →+* qbar} {s left right : GrowthBudget K e}
    (hs : Stored φ s (upU φ (step₀))) (hl : RootPaid left l.root) (hr : RootPaid right r.root) :
    (price D n s left right).Carries (additive D pc c A a b hζ mon deg l r) := by
  exact ofRelative_paid D pc A a b l.root r.root (step₀) hs hl hr

omit [CharZero K] [NeZero n] [Fintype J] in
theorem price_regular {s left right : GrowthBudget K e}
    (hs : s.m = 0) (hl : left.m = 0) (hr : right.m = 0) :
    (price D n s left right).m = 0 := by
  ext j
  simp [price, modePrice, hs, hl, hr]

omit [CharZero K] in
/-- Take one budget for every terminal action of a marking array.
The groups may have different mode counts and label types, and the
zero pole bound holds at all choices of the bank depths. -/
theorem common {I : Type} [Fintype I] {X : I → Type} [∀ j, Fintype (X j)]
    [∀ j, DecidableEq (X j)] {u : ∀ j, Air J K (X j)} (s : I → GrowthBudget K e)
    (hu : ∀ j, (s j).Carries (u j)) (hs : ∀ j, (s j).m = 0) :
    (∀ j, (Finset.univ.sup s).Carries (u j)) ∧
      ∀ W : J → ℝ, (Finset.univ.sup s).pit W = 0 := by
  classical
  have h : ∀ t : Finset I, (t.sup s).m = 0 := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | insert i t _ ih => simp [hs i, ih]
  exact ⟨fun j => (hu j).up (Finset.le_sup (f := s) (Finset.mem_univ j)),
    fun W => by simp [GrowthBudget.pit, h]⟩

/-! ## The centres 2, 1 and the intervening time slot -/

omit [CharZero K] in
theorem one_paid :
    RootPaid (0 : GrowthBudget K e) (oneCentre (L := J) (K := K)).root :=
  ⟨fun _ _ => (bill_oneCentre e).1, fun _ _ => (bill_oneCentre e).2⟩

omit [CharZero K] in
theorem two_paid {u : K} (hu : u ≠ 0) :
    RootPaid (scalarBudget e {u}) (twoCentre u hu).root := by
  constructor
  · intro v σ
    refine (bill_constUnit u hu).1.mono_b ?_
    simpa [scalarBudget] using le_abs_self (Real.log ‖σ u‖)
  · intro v σ
    refine (bill_constUnit u hu).2.mono_b ?_
    simpa [scalarBudget, norm_inv, Real.log_inv] using neg_le_abs (Real.log ‖σ u‖)

variable [DecidableEq J]

/-- Use the time slope of the pure motion and a single root offset.
The root price has zero pole part at every depth. -/
def midPrice (e : J → ℕ+) (t : J) (n : ℕ) (θ ρ : K) : GrowthBudget K e :=
  { (scalarBudget e {ρ}).puff (1 / n) with
    h := (pureMidBudget K e n 1 t θ ρ).h
    h_nonneg := (pureMidBudget K e n 1 t θ ρ).h_nonneg
    h_summable := (pureMidBudget K e n 1 t θ ρ).h_summable }

theorem mid_paid {t : J} {θ ρ : K} (hρ : ρ ≠ 0) (hθ : 1 + θ ≠ 0) :
    RootPaid (midPrice e t n θ ρ) (midCentre e t n θ ρ hρ).root := by
  have hoff (v : Option Nat.Primes) (σ : K →+* Arith.completedAt v) :
      (midPrice e t n θ ρ).b v σ = |Real.log ‖σ ρ‖| + infinity v / n := by
    simp only [midPrice, GrowthBudget.puff_b, scalarBudget, Finset.sum_singleton, infinity]
    split <;> simp
  constructor
  · intro v σ
    refine (bill_wMidRoot n θ ρ hρ hθ (slope_le_pureMidBudget e n 1 t θ ρ v σ)).1.mono_b ?_
    rw [hoff]
    exact add_le_add (le_abs_self _) le_rfl
  · intro v σ
    refine (bill_wMidRoot n θ ρ hρ hθ (slope_le_pureMidBudget e n 1 t θ ρ v σ)).2.mono_b ?_
    rw [hoff, map_inv₀, norm_inv, Real.log_inv]
    exact add_le_add (neg_le_abs _) le_rfl

end
end SectionConjecture.LogBound.PriceChange.TerminalBudget

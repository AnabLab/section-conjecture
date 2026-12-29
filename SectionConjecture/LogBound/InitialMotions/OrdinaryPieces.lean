import SectionConjecture.LogBound.PriceChange.OrdinaryRamp
import SectionConjecture.LogBound.InitialMotions.Units
import SectionConjecture.LogBound.InitialMotions.IdentityPieces

/-!
# The ordinary prefix and ramp on one marked table

Trwindow 316–335 and pojunction 146–164. The same bill that prices
the ramp gives the branch of each initial displacement. The deep
point with those roots is both the final point of the pure prefix
and the initial point of the ramp.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.Coding.SmallColumns.Table

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux PeriodBounds Arith
open PadicSchanuel Encoding EncodingParameters OutputJets Groups
open Scales PriceBounds JointPlan.Centres FactorialColumns Equations.Jet
open Components Polynomials Brackets MovingGates.Radial RegisterMatch MarkedWindows
open ShutterMonomials ShutterRoots ShutterPairs ScalarGates FullRows
open ShutterRoots.Marking (archSlot)
open PriceChange.TerminalBudget (axes rampPrice)
open scoped Classical

variable {V T W : FI} {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    {p : Nat.Primes} {θ : F} {R h d a m b₀ : ℕ} {ι : F →+* K} {q : Pair V p θ R}
    {b : Polynomials V q.β R} {hR : 1 < R} {sel v : Fin h → V.α} {anchor : Fin h}
    {B : Band} {c k : ℝ} {E : (FixedColumns.equations V T R).α → MvPolynomial V.α K}
    {x : V.α → PowerSeries F} (A : Table ι q b T W d hR sel v anchor a B m c k E x)
    (U : ShutterRoots.Marking (2 ^ b₀) (multiplier p ⌊ramp B k⌋₊ ^ m)
      (code B true R R k) (ι q.β) (ι θ))
    {L Λ : Type} [Fintype L] [DecidableEq L] [Fintype Λ] [DecidableEq Λ]
    (pc : LabelAction (RegisterMatch.Layout.shape
      (Parameters.layout (parameters V T W hR sel anchor) (Request h d))) b₀ Λ)
    (D : ℕ) (P : V.α → K) (f : V.α → Puiseux L K) {e : L → ℕ+}
    {ρ : (v : Option Nat.Primes) → (K →+* completedAt v) → L → ℝ} {Bρ : L → ℝ}
    (hρ : ∀ i, LocalEstimates.Facet.Rate K (fun v σ => ρ v σ i) (Bρ i))
    {l r : L} {j : ℕ} (hk : 0 ≤ k) (hj : 0 < (j : ℤ))
    (port : Port L K .arch) (hβ : ι q.β ≠ 0) (Y : V.α → ℂˣ)
    (hl : port.z l ≠ 0) (hr : port.z r ≠ 0) (time : ℂˣ)

local notation "route₀" => A.rampRoute U hβ port.σ Y
  (archSlot port.z l hl j) (archSlot port.z r hr j) time


open Polylogarithm TorusActions TorusCovariance InitialMotions PriceChange.TerminalBudget

local notation "shape₀" => RegisterMatch.Layout.shape
  (Parameters.layout (parameters V T W hR sel anchor) (Request h d))

omit [Fintype L] in
private theorem wire_le_ramp (arc : Bool) :
    ρ none port.σ ≤ (A.ordinaryBudget U D P hρ hk arc l r e hj).h none port.σ := by
  unfold ordinaryBudget pertBudget rampBudget
  dsimp only
  refine le_trans ?_ (le_add_of_nonneg_right (smul_nonneg (infinity_nonneg _)
    (add_nonneg (Pi.single_nonneg.mpr zero_le_one) (Pi.single_nonneg.mpr zero_le_one))))
  unfold pertSlope
  apply le_add_of_nonneg_left
  have h := pertSlope_nonneg e l r hj A.physical.rampIndex (A.sharedRates_nonneg hk)
    (A.rampCoeffs U P arc) (2 ^ b₀) (ρ := 0) (fun _ _ => le_rfl) none port.σ
  simp only [pertSlope, Pi.zero_apply, add_zero] at h
  exact h

/-- Put a given marking on the requested side of a vertex. -/
def chooseSide {s : Shape} {n : ℕ} {y : s.Q → ℂˣ} (side : Bool)
    (a b : TorusActions.Endpoint n y) : Vertex s n :=
  ⟨y, if side then b else a, if side then a else b⟩

/-- The list of pieces for a given side of the registered table.
It is independent of the port and of all complex endpoint choices. -/
def arcPieces (arc : Bool) (t : L) (m₀ : ℕ) (hP : ∀ i, P i ≠ 0) (hθ : ι θ ≠ 0)
    {extra : ℕ} (order : Fin extra ≃ (shape₀).Q) :
    Fin (extra + 1) → Piece K e (Fin D × Λ) :=
  let base := identityRoots (shape₀) (2 ^ b₀)
  let route := identityRoute (shape₀) (2 ^ b₀) A.physical.rampIndex
  let cost := rampPrice D l r j (2 ^ b₀) (A.ordinaryBudget U D P hρ hk arc l r e hj)
  let w : Piece K e (Fin D × Λ) := ⟨cost,
    PriceChange.TerminalBudget.ramp D pc route route.left route.right l r j
      (if arc then A.arcRamp U pc D P f e l r t j m₀ else A.commonRamp U pc D P f e l r j)⟩
  pieces order pc e D U.primitive hρ arc ⟨_, base, base⟩
    (A.initial U P f hP hβ hθ arc l t j m₀) w

set_option maxHeartbeats 400000 in
/-- Read the original arithmetic list at an arbitrary port meeting the
root equations. The other marking at each end may vary with the port. -/
theorem fixed_read (φ : K →+* qbar) {μ : AbsoluteValue ℂ ℝ} (hμ : ∀ z, μ z = ‖z‖)
    (hd : l ≠ r) (hle : 2 ^ b₀ * j = (e l : ℕ)) (hre : 2 ^ b₀ * j = (e r : ℕ))
    (hf : ∀ i, Based (f i)) (hfl : ∀ i, f i ∈ freeOf l) (hfr : ∀ i, f i ∈ freeOf r)
    (H : ∀ v (σ : K →+* completedAt v) i, Bill e v σ (ρ v σ) 0 (-10 * wild v (2 ^ b₀)) (f i))
    (hY : ∀ i, port.σ (P i) *
      Complex.exp (Complex.log (1 + eval port.σ port.z (f i)) / (2 ^ b₀ : ℕ)) = Y i)
    (arc : Bool) (t : L) (m₀ : ℕ)
    (ht : if arc then ∃ ht : port.z t ≠ 0, t ≠ l ∧ t ≠ r ∧ time = archSlot port.z t ht m₀
      else port.σ U.time = time)
    {u : L → ℝ} (hh : (A.ordinaryBudget U D P hρ hk arc l r e hj).h none port.σ ≤ u)
    (hz : ∀ i, ‖port.z i‖ < rad e u i)

    (hP : ∀ i, P i ≠ 0) (hθ : ι θ ≠ 0)
    (htime : arc = true → 2 ^ b₀ * m₀ = (e t : ℕ))
    {extra : ℕ} (order : Fin extra ≃ (shape₀).Q)
    (other : TorusActions.Endpoint (2 ^ b₀) (U.values hβ port.σ Y (archSlot port.z l hl j) time))
    (other' : TorusActions.Endpoint (2 ^ b₀) (U.values hβ port.σ Y (archSlot port.z r hr j) time)) :
    let src := A.initial U P f hP hβ hθ arc l t j m₀
    let X := chooseSide (s := shape₀) arc (route₀).left other
    let Z := chooseSide (s := shape₀) arc (route₀).right other'
    let cost := rampPrice D l r j (2 ^ b₀) (A.ordinaryBudget U D P hρ hk arc l r e hj)
    let w := A.arcPieces (l := l) (r := r) U pc D P f hρ hk hj hβ arc t m₀ hP hθ order
    (w 0).cost = cost ∧ cost.m = axes e l r (1 + 3 * D) ∧
    (∀ i : Fin extra, (w i.succ).cost = (src (order i)).fare e D hρ (2 ^ b₀)) ∧
    ∀ raw : Fin (extra + 1) → Matrix (Fin D × Λ) (Fin D × Λ) ℂ,
      (∀ j, AtStep pc D arc (walk order X Z j.succ) (walk order X Z j.castSucc) μ
        (Fin.cons (α := fun _ => (shape₀).Q) A.physical.rampIndex order j)
        (Fin.cons (α := fun _ => (shape₀).Code) A.physical.commonCode (fun _ => 0) j)
        (raw j)) → ∀ j, (w j).Reads port (raw j) := by
  intro src X Z cost w
  have hleu := (A.wire_le_ramp U D P hρ hk hj port arc).trans hh
  have hpos : 0 ≤ ρ none port.σ := fun i => (hρ i).nonneg _ _
  have H' (i : V.α) : Bill e none port.σ u 0 (-10 * wild none (2 ^ b₀)) (f i) :=
    (H none port.σ i).mono hleu (hpos.trans hleu) le_rfl le_rfl
  have root (i : V.α) : (RingHom.id ℂ) (port.σ (P i) *
      eval port.σ port.z (radical (2 ^ b₀) (f i) : Puiseux L K)) = Y i := by
    rw [ArcGates.eval_radical_arch (H' i) (by simp) (hf i) (fun y => (hz y).le)]
    exact hY i
  have hclock : if arc then 2 ^ b₀ * m₀ = (e t : ℕ) ∧ port.z t ≠ 0 ∧
        (RingHom.id ℂ) (port.z t ^ m₀) = (time : ℂ)
      else (RingHom.id ℂ) (port.σ U.time) = (time : ℂ) := by
    split
    next h =>
      simp only [h, ↓reduceIte] at ht
      obtain ⟨hn, _, _, rfl⟩ := ht
      exact ⟨htime h, hn, rfl⟩
    next h =>
      simp only [h] at ht
      exact ht
  have reach := A.initial_reaches (v₀ := none) (e := e) (g := u) U P f hP hβ hθ arc l t j m₀ port.σ port.z
    (RingHom.id ℂ) Y (archSlot port.z l hl j) time hf H' root hle hl rfl hclock
  have pay := A.initial_priced U P f hP hβ hθ arc l t j m₀ hf H
  have read := A.ordinary_additive U pc D P f hρ hk hj port hβ Y hl hr time φ hμ
    hd hle hre hf hfl hfr H hY arc t m₀ ht hh hz (route₀).left (route₀).right
  let rampPiece : Piece K e (Fin D × Λ) := ⟨cost,
    PriceChange.TerminalBudget.ramp D pc (route₀) (route₀).left (route₀).right l r j
      (if arc then A.arcRamp U pc D P f e l r t j m₀ else A.commonRamp U pc D P f e l r j)⟩
  have hramp : rampPiece.Reads port
      ((route₀).port pc μ A.physical.commonCode D (route₀).left (route₀).right).val :=
    ⟨read.1, read.2.2.1, read.2.2.2⟩
  have he : pieces order pc e D U.primitive hρ arc X src rampPiece = w := by
    funext i
    cases i using Fin.cases with
    | zero =>
      simp only [pieces, Fin.cons_zero, w, arcPieces]
      exact congrArg (fun g => (⟨cost, g⟩ : Piece K e (Fin D × Λ)))
        (at_identity pc D (route₀) _ _ _)
    | succ i =>
      simp only [pieces, Fin.cons_succ, w, arcPieces]
      have hx : Schedule.roots arc (⟨_, identityRoots (shape₀) (2 ^ b₀),
          identityRoots (shape₀) (2 ^ b₀)⟩ : Vertex (shape₀) (2 ^ b₀)) =
          identityRoots (shape₀) (2 ^ b₀) := by cases arc <;> rfl
      rw [hx]
      exact Source.piece_at_identity pc e D U.primitive hρ _ _ _ _
  rw [← he]
  refine ⟨rfl, read.2.1, fun _ => rfl, ?_⟩
  intro raw marked
  have hx : Schedule.roots arc X = (route₀).left := by cases arc <;> rfl
  have hy : Schedule.roots arc Z = (route₀).right := by cases arc <;> rfl
  refine pieces_read order pc e D U.primitive hρ arc X Z μ src rampPiece
    φ port (Or.inl hμ) ?_ hz pay ?_ (c := A.physical.commonCode) (route₀) ?_ raw marked
  · rw [hx]
    rfl
  · rw [hx]
    exact reach
  · rw [hx, hy]
    exact hramp

/-- Obtain all physical steps in register order. The ramp uses the
same time slot as the pure prefix on the arc. The other marking at
each end can be specified independently. -/
theorem ordinary_pieces (φ : K →+* qbar) {μ : AbsoluteValue ℂ ℝ} (hμ : ∀ z, μ z = ‖z‖)
    (hd : l ≠ r) (hle : 2 ^ b₀ * j = (e l : ℕ)) (hre : 2 ^ b₀ * j = (e r : ℕ))
    (hf : ∀ i, Based (f i)) (hfl : ∀ i, f i ∈ freeOf l) (hfr : ∀ i, f i ∈ freeOf r)
    (H : ∀ v (σ : K →+* completedAt v) i, Bill e v σ (ρ v σ) 0 (-10 * wild v (2 ^ b₀)) (f i))
    (hY : ∀ i, port.σ (P i) *
      Complex.exp (Complex.log (1 + eval port.σ port.z (f i)) / (2 ^ b₀ : ℕ)) = Y i)
    (arc : Bool) (t : L) (m₀ : ℕ)
    (ht : if arc then ∃ ht : port.z t ≠ 0, t ≠ l ∧ t ≠ r ∧ time = archSlot port.z t ht m₀
      else port.σ U.time = time)
    {u : L → ℝ} (hh : (A.ordinaryBudget U D P hρ hk arc l r e hj).h none port.σ ≤ u)
    (hz : ∀ i, ‖port.z i‖ < rad e u i)

    (hP : ∀ i, P i ≠ 0) (hθ : ι θ ≠ 0)
    (htime : arc = true → 2 ^ b₀ * m₀ = (e t : ℕ))
    {extra : ℕ} (order : Fin extra ≃ (shape₀).Q)
    (other : TorusActions.Endpoint (2 ^ b₀) (U.values hβ port.σ Y (archSlot port.z l hl j) time))
    (other' : TorusActions.Endpoint (2 ^ b₀) (U.values hβ port.σ Y (archSlot port.z r hr j) time)) :
    let src := A.initial U P f hP hβ hθ arc l t j m₀
    let X := chooseSide (s := shape₀) arc (route₀).left other
    let Z := chooseSide (s := shape₀) arc (route₀).right other'
    let cost := rampPrice D l r j (2 ^ b₀) (A.ordinaryBudget U D P hρ hk arc l r e hj)
    ∃ w : Fin (extra + 1) → Piece K e (Fin D × Λ),
      (w 0).cost = cost ∧ cost.m = axes e l r (1 + 3 * D) ∧
      (∀ i : Fin extra, (w i.succ).cost = (src (order i)).fare e D hρ (2 ^ b₀)) ∧
      ∀ raw : Fin (extra + 1) → Matrix (Fin D × Λ) (Fin D × Λ) ℂ,
        (∀ j, AtStep pc D arc (walk order X Z j.succ) (walk order X Z j.castSucc) μ
          (Fin.cons (α := fun _ => (shape₀).Q) A.physical.rampIndex order j)
          (Fin.cons (α := fun _ => (shape₀).Code) A.physical.commonCode (fun _ => 0) j)
          (raw j)) → ∀ j, (w j).Reads port (raw j) := by
  exact ⟨_, A.fixed_read U pc D P f hρ hk hj port hβ Y hl hr time φ hμ hd hle hre hf hfl hfr
    H hY arc t m₀ ht hh hz hP hθ htime order other other'⟩

end
end SectionConjecture.LogBound.Coding.SmallColumns.Table

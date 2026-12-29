import SectionConjecture.LogBound.EndpointFlags.Routing
import SectionConjecture.LogBound.PriceChange.TerminalRun
import SectionConjecture.LogBound.PriceChange.TransportModes

/-!
# The ordered terminal product in the receiver's label order

Pojunction 126–131, trmean 81–88 and Proof-OrdinaryRun §§1–3.
Each original port acts on a new Taylor slot and the scalar page.
Reassociate the mode coordinates in the order used by the physical
transport. This same numbering carries either marked product and
keeps the induced wire action on the scalar page.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange.TerminalBudget

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison Puiseux PeriodBounds Groups
open Schanuel Presentation Circuit HodgeBounds.DiagramBounds PriceBounds ScalarSteps
open PadicSchanuel FourierFrames Polylogarithm TorusActions TorusCovariance
open Equiv (Perm)
open scoped Kronecker

attribute [local instance] Run.fin Run.dec

variable {s : Shape} {n : ℕ} [NeZero n] {μ : AbsoluteValue ℂ ℝ} {o x : Vertex s n}

/-- A nonempty list of actions of common width. The tag chooses
the physical gate and can be shared across the two calculations. -/
inductive Schedule (E : Type) (D : ℕ) : {x : Vertex s n} → Ordered μ o x → ℕ → Type
  | first {z : Vertex s n} {j : s.Q} {d : s.Code} {A B : Route n j o.y z.y}
      {ho : Small μ d j o.y} {hz : Small μ d j z.y} (u : E) :
      Schedule E D (.add .start j d D A B ho hz) 0
  | next {x z : Vertex s n} {q : Ordered μ o x} {m : ℕ} {j : s.Q} {d : s.Code}
      {A B : Route n j x.y z.y} {hx : Small μ d j x.y} {hz : Small μ d j z.y}
      (l : Schedule E D q m) (u : E) :
      Schedule E D (.add q j d D A B hx hz) (m + 1)

namespace Schedule

variable {E : Type} {D m : ℕ} {q : Ordered μ o x}

/-- The new mode becomes the first factor of the older mode register. -/
def extendOrder {X Q T : Type} (D : ℕ) (ρ : T ≃ Q × X) :
    Fin D × T ≃ (Fin D × Q) × X :=
  ((Equiv.refl (Fin D)).prodCongr ρ).trans (Equiv.prodAssoc _ _ _).symm

/-- Pull the two products in the physical ordering back along
`extendOrder`. Each marking change and the basic port preserve the
passive modes, so the first factor becomes the enlarged additive port. -/
private theorem product_step {X Q T : Type} [Fintype X] [DecidableEq X]
    [Fintype T] [DecidableEq T] [Fintype Q] [DecidableEq Q]
    {pc : GL s.Wire (ZMod n) →* Perm X} {pt : GL s.Wire (ZMod n) →* Perm T}
    {ρ : T ≃ Q × X} (h : ∀ g z, ρ (pt g z) = ((ρ z).1, pc g (ρ z).2))
    {j : s.Q} {y z : s.Q → ℂˣ} (ν : AbsoluteValue ℂ ℝ) (d : s.Code) (D : ℕ)
    (A : Route n j y z) (a : Endpoint n y) (b : Endpoint n z) (M : Matrix T T ℂ) :
    Matrix.reindex (Physical.order (Fin D) Q X).symm (Physical.order (Fin D) Q X).symm
        ((1 : Matrix Q Q ℂ) ⊗ₖ (A.port pc ν d D a b).val) *
      Matrix.reindex (Equiv.prodAssoc (Fin D) Q X).symm (Equiv.prodAssoc (Fin D) Q X).symm
        ((1 : Matrix (Fin D) (Fin D) ℂ) ⊗ₖ M.reindex ρ ρ) =
    Matrix.reindex (extendOrder D ρ) (extendOrder D ρ)
      ((A.port pt ν d D a b).val * ((1 : Matrix (Fin D) (Fin D) ℂ) ⊗ₖ M)) := by
  have hb : FrequencySlots.Blocks (FrequencySlots.Blocks.step ρ D)
      (A.port pt ν d D a b).val (A.port pc ν d D a b).val := by
    simp only [Route.port, Units.val_mul]
    exact ((extra_blocks h D _ _).mul (Route.basic_blocks ν d D A h)).mul
      (extra_inv_blocks h D _ _)
  have he : Matrix.reindex (Physical.order (Fin D) Q X).symm (Physical.order (Fin D) Q X).symm
      ((1 : Matrix Q Q ℂ) ⊗ₖ (A.port pc ν d D a b).val) =
      Matrix.reindex (extendOrder D ρ) (extendOrder D ρ) (A.port pt ν d D a b).val := by
    ext ⟨⟨i, q⟩, x⟩ ⟨⟨k, r⟩, y⟩
    change (1 : Matrix Q Q ℂ) q r * (A.port pc ν d D a b).val (i, x) (k, y) = _
    rw [Matrix.one_apply, ite_mul, one_mul, zero_mul]
    exact (hb q r (i, x) (k, y)).symm
  rw [he]
  let e := (extendOrder D ρ).symm
  exact Matrix.submatrix_mul_equiv (A.port pt ν d D a b).val
    ((1 : Matrix (Fin D) (Fin D) ℂ) ⊗ₖ M) e e e

variable {k : ℝ} (c : GateScale k) {L : ℕ} (orders : SharedOrders k L) (r i : ℕ)
    (Y : ThermalReg c.pod.W.thermalScale)
    (pc : GL s.Wire (ZMod n) →* Perm (Y i))

local notation "width₀" => Calendar.width orders r i
local notation "reg₀" j:max => Safe.post (transportModes c orders r j)
local notation "raw₀" => (reg₀ 0 ◇ Y ⇝ reg₀ 0 ◇ Y)

section Labels

variable {X : Type} [Fintype X] [DecidableEq X] (p : GL s.Wire (ZMod n) →* Perm X)

/-- The order used on the physical page. In particular it depends
on the sequence of mode insertions alone, with no choice of side. -/
def labels {x : Vertex s n} {q : Ordered μ o x} {m : ℕ}
    (l : Schedule E width₀ q m) : (q.products p).labels ≃ (reg₀ m) i × X :=
  match l with
  | .first _ => .refl _
  | .next t _ => extendOrder width₀ (labels t)

/-- Wire changes leave all physical modes fixed. -/
theorem labels_act (l : Schedule E width₀ q m) (u : GL s.Wire (ZMod n))
    (z : (q.products p).labels) :
    labels c orders r i p l ((q.products p).act u z) =
      ((labels c orders r i p l z).1, p u (labels c orders r i p l z).2) := by
  induction l with
  | first => rfl
  | @next x _ q _ _ _ _ _ _ _ l tag ih =>
    let ρ := labels c orders r i p l
    change ((z.1, (ρ ((q.products p).act u z.2)).1), (ρ ((q.products p).act u z.2)).2) =
      ((z.1, (ρ z.2).1), p u (ρ z.2).2)
    exact congrArg (fun v => ((z.1, v.1), v.2)) (ih z.2)

end Labels

/-- The tags in register order, newest first. The tag function can
stay fixed when the calendar width or the scalar endpoints vary. -/
def tags {x : Vertex s n} {q : Ordered μ o x} {m : ℕ}
    (l : Schedule E D q m) : Fin (m + 1) → E :=
  match l with
  | .first u => fun _ => u
  | .next t u => Fin.cons u (tags t)

/-- Assemble the actual gate independently of the day at which
the matrix is evaluated. -/
def gate (g : E → raw₀) : {m : ℕ} → (Fin (m + 1) → E) → (reg₀ m ◇ Y ⇝ reg₀ m ◇ Y)
  | 0, t => g (t 0)
  | _ + 1, t => Physical.follow (gate g (Fin.tail t)) (g (t 0))

/-- One more action adds the fresh mode on the left. -/
theorem gate_cons (g : E → raw₀) (u : E) (t : Fin (m + 1) → E) :
    gate c orders r Y g (Fin.cons u t) = Physical.follow (gate c orders r Y g t) (g u) := by
  rw [gate, Fin.cons_zero, Fin.tail_cons]
  rfl

/-- The one-step equalities supplied by marked scalar transport, in
the original labels. The chosen additive endpoints can vary by step. -/
def Marked (g : E → raw₀) (arc : Bool) {x : Vertex s n} {q : Ordered μ o x} {m : ℕ}
    (l : Schedule E width₀ q m) : Prop :=
  match l with
  | .first (z := z) (d := d) (A := A) (B := B) u =>
    (g u).mat i = if arc then (B.port pc μ d width₀ o.second z.second).val
      else (A.port pc μ d width₀ o.first z.first).val
  | .next (x := x) (z := z) (d := d) (A := A) (B := B) t u =>
    Marked g arc t ∧
      (g u).mat i = if arc then (B.port pc μ d width₀ x.second z.second).val
        else (A.port pc μ d width₀ x.first z.first).val

local notation "index₀" t:max => labels c orders r i pc t

/-- The complete product in the order of the physical terminal page.
Apply the same statement to the common and arc marked gates. -/
theorem gate_mat (g : E → raw₀) {arc : Bool} (l : Schedule E width₀ q m)
    (h : Marked c orders r i Y pc g arc l) :
    (gate c orders r Y g l.tags).mat i =
      Matrix.reindex (index₀ l) (index₀ l)
        (if arc then (q.products pc).arc.val else (q.products pc).common.val) := by
  induction l with
  | @first z j d A B ho hz u =>
    have one (M : GL (Fin width₀ × Y i) ℂ) :
        (M * keep width₀ (1 : GL (Y i) ℂ)).val = M.val := by rw [map_one, mul_one]
    rw [Marked] at h
    cases arc
    · exact h.trans (one (A.port pc μ d width₀ o.first z.first)).symm
    · exact h.trans (one (B.port pc μ d width₀ o.second z.second)).symm
  | @next x z q m j d A B hx hz t u ih =>
    rw [Marked] at h
    rw [tags, gate_cons, Physical.follow_mat, ih h.1, h.2]
    cases arc
    · exact product_step (labels_act c orders r i pc t) μ d width₀ A x.first z.first
        (q.products pc).common.val
    · exact product_step (labels_act c orders r i pc t) μ d width₀ B x.second z.second
        (q.products pc).arc.val

variable {J K : Type} [Fintype J] [Field K] [NumberField K] {e : J → ℕ+}

/-- Reuse the arithmetic product, with no further cost, on the
physical columns. This is the register of the two bank operands. -/
def terminal (l : Schedule E width₀ q m) (a : Path.Parts (Y i) K e q) :
    Piece K e ((reg₀ m ◇ Y) i) :=
  (Path.compile pc q a).relabel (index₀ l)

/-- The arithmetic list and the physical list agree as a single
paid reading on the final page. -/
theorem terminal_reads (g : E → raw₀) {arc : Bool} (l : Schedule E width₀ q m)
    (h : Marked c orders r i Y pc g arc l) {p : Port J K .arch} (a : Path.Parts (Y i) K e q)
    (ha : Path.Steps pc p arc q a) :
    (terminal c orders r i Y pc l a).Reads p ((gate c orders r Y g l.tags).mat i) := by
  rw [gate_mat c orders r i Y pc g l h]
  exact (Path.compile_reads pc q a ha).relabel (index₀ l)

section Receiver

open OAI.AlgebraicGeometry.ZilberPink MarkedWires RegisterMatch EndpointFlags
open scoped Classical

variable {R : Region} {Z : Systems} {S : Polylogarithm.Shape}
    {I : Type} [Fintype I] [DecidableEq I] {d : ℕ}
    (b : RegisterMatch.Layout Z S I d) (T : Type) [Fintype T] [DecidableEq T]
    {o x : Vertex b.shape (2 ^ R.len)} {q : Ordered μ o x}

local notation "receiver₀" q:max => EndpointFlags.Modes.ordered (K := R) b T q

/-- Erase the unused singleton at the end of the receiver's tuple
of modes. All nontrivial mode coordinates stay in place. -/
def receiverModes {x : Vertex b.shape (2 ^ R.len)} {q : Ordered μ o x} {m : ℕ}
    (l : Schedule E width₀ q m) : (receiver₀ q).base ≃ (reg₀ m) i :=
  match l with
  | .first _ => Equiv.prodUnique (Fin width₀) Unit
  | .next t _ => (Equiv.refl (Fin width₀)).prodCongr (receiverModes t)

/-- The literal receiver split induces our physical order on every
step, including the initial one with a single mode register. -/
theorem receiver_labels (l : Schedule E width₀ q m) :
    labels c orders r i (EndpointFlags.act b T R) l =
      (receiver₀ q).split.trans
        ((receiverModes c orders r i b T l).prodCongr (Equiv.refl _)) := by
  induction l with
  | first => rfl
  | @next x z q m j d A B hx hz t u ih =>
    rw [labels, ih]
    rfl

end Receiver

end Schedule

end
end SectionConjecture.LogBound.PriceChange.TerminalBudget

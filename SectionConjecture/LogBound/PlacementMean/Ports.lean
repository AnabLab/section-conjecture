import SectionConjecture.LogBound.PlacementMean.Double
import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.PermutationTrace
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.Width

/-!
# The operators of the template are permutation gates

Lemma 22.1 (`lem:compile5`), Addendum (W3)–(W4), P4 (a) of the plan on #2100. The proof of the
lemma leaves "one common initial product with permutations absorbed in the gates" (trmean.tex
l. 75–76). In the gate system `Safe m` of a valued scale, for instance of a price system, the
slot swaps `gate` are permutation gates, and `extend` and `leaf` take permutation gates to
permutation gates. Hence each gate `operators s n i` of the doubling construction is the
permutation gate of an explicit port permutation `operatorPorts f n i` when `s` is the
permutation gate of `f`, as the shear of `FlagTests` is (`operators_shear`). Composites,
products and inverses of permutation gates are permutation gates by `AdmissibleGate.PermTrace`.
-/

namespace SectionConjecture.LogBound.PlacementMean

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel.Circuit
open AdmissibleGate.PermTrace (perm_idG perm_swapG perm_assocG stepSeq stepPar stepInv)

variable {ι : Type} {m : ValuedScale ι} {A B : Safe m}

/-- The port permutations of the slot swaps `gate B n j`, which move the first slot to the
slot `j`: at depth `n + 1`, within the first half (`inl`), or within the first half followed by
the swap of the two halves (`inr`). -/
def gatePorts (B : Safe m) : (n : ℕ) → Slot n → ∀ k, Equiv.Perm ((ampR B n) k)
  | 0, _ => fun _ => Equiv.refl _
  | n+1, .inl j => fun k => (gatePorts B n j k).prodCongr (Equiv.refl _)
  | n+1, .inr j => fun k =>
      ((gatePorts B n j k).prodCongr (Equiv.refl _)).trans (Equiv.prodComm _ _)

/-- The port permutations of `extend (AdmissibleGate.perm f) n`: `f` on the doubled register
and the identity on every new slot. -/
def extendPorts (f : ∀ k, Equiv.Perm ((A ◇ B) k)) :
    (n : ℕ) → ∀ k, Equiv.Perm ((A ◇ ampR B n) k)
  | 0 => f
  | n+1 => fun k => (Equiv.prodAssoc _ _ _).symm.trans
      (((extendPorts f n k).prodCongr (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _))

/-- The port permutations of the leaves `leaf (fun a => AdmissibleGate.perm (f a)) n i`. -/
def leafPorts {α : Type} (f : α → ∀ k, Equiv.Perm ((A ◇ B) k)) (n : ℕ) (i : Slot n × α) :
    ∀ k, Equiv.Perm ((A ◇ ampR B n) k) :=
  fun k => (extendPorts (f i.2) n k).trans ((Equiv.refl _).prodCongr (gatePorts B n i.1 k))

/-- The port permutations of the endpoints `endpoint (AdmissibleGate.perm f)`. -/
def endpointPorts (f : ∀ k, Equiv.Perm ((A ◇ B) k)) : Bool → ∀ k, Equiv.Perm ((A ◇ B) k)
  | false => fun _ => Equiv.refl _
  | true => f

/-- The port permutations `P i` of the gates `operators (AdmissibleGate.perm f) n i`: the
identity for the clipping letter, and the leaf permutations otherwise. -/
def operatorPorts (f : ∀ k, Equiv.Perm ((A ◇ B) k)) (n : ℕ) :
    Label n → ∀ k, Equiv.Perm ((A ◇ ampR B n) k)
  | none => fun _ => Equiv.refl _
  | some i => leafPorts (endpointPorts f) n i

/-- The slot swaps are permutation gates. -/
theorem gate_eq_perm (B : Safe m) (n : ℕ) (j : Slot n) :
    gate B n j = AdmissibleGate.perm (gatePorts B n j) := by
  induction n with
  | zero => exact perm_idG
  | succ n ih =>
    cases j with
    | inl j => exact stepPar (ih j) perm_idG
    | inr j => exact stepSeq (stepPar (ih j) perm_idG) perm_swapG

/-- Extending a permutation gate by the identity on the new slots gives a permutation gate. -/
theorem extend_perm (f : ∀ k, Equiv.Perm ((A ◇ B) k)) (n : ℕ) :
    extend (A := A) (B := B) (AdmissibleGate.perm f) n =
      AdmissibleGate.perm (extendPorts f n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact stepSeq (stepInv perm_assocG) (stepSeq (stepPar ih perm_idG) perm_assocG)

/-- The leaves of a family of permutation gates are permutation gates. -/
theorem leaf_perm {α : Type} {g : α → (A ◇ B ⇝ A ◇ B)} {f : α → ∀ k, Equiv.Perm ((A ◇ B) k)}
    (h : ∀ a, g a = AdmissibleGate.perm (f a)) (n : ℕ) (i : Slot n × α) :
    leaf g n i = AdmissibleGate.perm (leafPorts f n i) :=
  stepSeq ((congrArg (extend · n) (h i.2)).trans (extend_perm (f i.2) n))
    (stepPar perm_idG (gate_eq_perm B n i.1))

/-- The two endpoints of a permutation gate are permutation gates. -/
theorem endpoint_perm (f : ∀ k, Equiv.Perm ((A ◇ B) k)) (e : Bool) :
    endpoint (A := A) (B := B) (AdmissibleGate.perm f) e =
      AdmissibleGate.perm (endpointPorts f e) := by
  cases e
  · exact perm_idG
  · rfl

/-- **The operators of a permutation gate are permutation gates** (P4 (a) of the plan for
`lem:compile5`): `operators (AdmissibleGate.perm f) n i` is the permutation gate of the port
permutation `operatorPorts f n i`. -/
theorem operators_perm (f : ∀ k, Equiv.Perm ((A ◇ B) k)) (n : ℕ) (i : Label n) :
    operators (A := A) (B := B) (AdmissibleGate.perm f) n i =
      AdmissibleGate.perm (operatorPorts f n i) := by
  cases i with
  | none => exact perm_idG
  | some i => exact leaf_perm (endpoint_perm f) n i

/-- **The operators of the template are permutation gates** (P4 (a) of the plan for
`lem:compile5`): for the shear of `FlagTests`, the gate `operators (FlagTests.shear X c) n i` is
the permutation gate of `P i = operatorPorts (fun k => FlagTests.skew (c k)) n i`. -/
theorem operators_shear (X : Safe m) (c : ∀ k, AddCommGroup (X k)) (n : ℕ) (i : Label n) :
    operators (FlagTests.shear X c) n i =
      AdmissibleGate.perm (operatorPorts (A := X) (B := X) (fun k => FlagTests.skew (c k)) n i) :=
  operators_perm _ n i

end
end SectionConjecture.LogBound.PlacementMean

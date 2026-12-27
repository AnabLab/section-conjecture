import SectionConjecture.LogBound.PriceChange.PhysicalPrep

/-!
# Choose preparation permutations on the arithmetic registers

Trmean 53–88 and Proof-TemplateProducts §§4–6. As in
`FullRows.EvaluatedPerm`, extend a digit shear over each new half
of the amplifier and then move the first slot to the indicated copy.
The register, the slot permutation and the belt order can all be
specified before choosing the temperature scale.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PriceChange.FixedPorts

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds
open Schanuel Presentation Circuit Window PlacementMean

variable {ι : Type} (X : Reg ι)

/-- The register of the amplified slots, in their binary tree order. -/
def pad : ℕ → Reg ι
  | 0 => X
  | n+1 => (pad n).prod (pad n)

/-- Move the first copy into the chosen slot. -/
def swap : (n : ℕ) → Slot n → ∀ i, Equiv.Perm (pad X n i)
  | 0, _ => fun _ => Equiv.refl _
  | n+1, .inl j => fun i => (swap n j i).prodCongr (Equiv.refl _)
  | n+1, .inr j => fun i =>
      ((swap n j i).prodCongr (Equiv.refl _)).trans (Equiv.prodComm _ _)

/-- Act on the original doubled register, leaving newer slots alone. -/
def spread (f : ∀ i, Equiv.Perm (X i × X i)) :
    (n : ℕ) → ∀ i, Equiv.Perm (X i × pad X n i)
  | 0 => f
  | n+1 => fun i => (Equiv.prodAssoc _ _ _).symm.trans
      (((spread f n i).prodCongr (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _))

variable (P : ℕ) [NeZero P] (m : ι → ℕ) [∀ i, NeZero (m i)]

/-- The raw register, including the belt and the unamplified first factor. -/
abbrev row (n : ℕ) : Reg ι := (belt P m).prod (X.prod (pad X n))

section Digits

variable {γ : Type} {g : γ → ℕ} (D : ∀ l, Fin (g l) → Reg ι)
    (cf : ∀ l j i, GHZ.Config (D l j i)) (π : ∀ l i, X i ≃ ∀ j, D l j i)

/-- The letter permutation in register order. -/
def templates (n : ℕ) (a : γ × Option (Slot n × List Bool)) (i : ι) :
    Equiv.Perm (row X P m n i) :=
  match a.2 with
  | none => Equiv.refl _
  | some (j, v) =>
    let f := chordPorts (π a.1) (fun r k => (cf a.1 r k).shear) v
    (Equiv.refl _).prodCongr
      ((spread X f n i).trans ((Equiv.refl _).prodCongr (swap X n j i)))

end Digits

section Letters

variable (B : OperandLetters.Design)
    (D : ∀ l, Fin (B.g l) → Reg ι)
    (cf : ∀ l j i, GHZ.Config (D l j i)) (π : ∀ l i, X i ≃ ∀ j, D l j i)

/-- The preparation of every letter, including the clipping identity. -/
def rows : B.α → ∀ i, Equiv.Perm (row X P m B.q i) :=
  B.copies (fun _ => 1) (templates X P m D cf π B.q)

/-- Relabel a fixed preparation by an arbitrary arithmetic port order. -/
def prep (i : ι) {Z : Type} (rel : row X P m B.q i ≃ Z) (a : B.α) : Equiv.Perm Z :=
  rel.permCongr (rows X P m B D cf π a i)

end Letters

section Thermal

variable (w : ThermalScale ι)

/-- Pass the arithmetic copy order to the actual amplified register. -/
def padOrder (i : ι) : (n : ℕ) → pad X n i ≃ (ampR (X.post w) n) i
  | 0 => Equiv.refl _
  | n+1 => (padOrder i n).prodCongr (padOrder i n)

/-- The identification is the identity on the belt and first register. -/
def thermalOrder (n : ℕ) (i : ι) :
    row X P m n i ≃ (beltP P m ◇ (X.post w ◇ ampR (X.post w) n)) i :=
  (Equiv.refl _).prodCongr ((Equiv.refl _).prodCongr (padOrder X w i n))

private theorem map_swap (i : ι) (n : ℕ) (j : Slot n) (x : pad X n i) :
    padOrder X w i n (swap X n j i x) =
      ArchProducts.gatePorts (X.post w) n j i (padOrder X w i n x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases j with
    | inl j => exact congrArg (fun y => (y, padOrder X w i n x.2)) (ih j x.1)
    | inr j => exact congrArg (fun y => (padOrder X w i n x.2, y)) (ih j x.1)

private theorem map_spread (f : ∀ i, Equiv.Perm (X i × X i))
    (i : ι) (n : ℕ) (x : X i × pad X n i) :
    ((Equiv.refl _).prodCongr (padOrder X w i n)) (spread X f n i x) =
      ArchProducts.extendPorts (A := X.post w) (B := X.post w) f n i
        (((Equiv.refl _).prodCongr (padOrder X w i n)) x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let e := Equiv.prodAssoc (X i) ((ampR (X.post w) n) i) ((ampR (X.post w) n) i)
    exact congrArg (fun z => e (z, padOrder X w i n x.2.2)) (ih (x.1, x.2.1))

end Thermal

section Match

variable {γ : Type} {g : γ → ℕ} (D : ∀ l, Fin (g l) → Reg ι)
    (cf : ∀ l j i, GHZ.Config (D l j i)) (π : ∀ l i, X i ≃ ∀ j, D l j i)
    (W : Env ι)

/-- The preselected permutation is the preparation at infinity in the
same order. This also covers the identity on an absent slot. -/
theorem map_templates (n : ℕ) (a : γ × Option (Slot n × List Bool))
    (i : ι) (x : row X P m n i) :
    thermalOrder X P m W.thermalScale n i (templates X P m D cf π n a i x) =
      ArchProducts.templatesPorts (W := W) (X := X.post W.thermalScale) (P := P) (m := m)
        (D := fun l j => (D l j).post W.thermalScale) π cf n a i
        (thermalOrder X P m W.thermalScale n i x) := by
  rcases a with ⟨l, _ | ⟨j, v⟩⟩
  · rfl
  let f := chordPorts (π l) (fun r k => (cf l r k).shear) v
  have h := map_spread X W.thermalScale f i n x.2
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · have hh := congrArg Prod.fst h
    exact hh
  · exact (map_swap X W.thermalScale i n j (spread X f n i x.2).2).trans
      (congrArg (ArchProducts.gatePorts (X.post W.thermalScale) n j i) (congrArg Prod.snd h))

end Match

section Chart

open Filter OAI.Analysis.Harmonic VolumeComparison
open HodgeBounds.FourierGates Pitch.Stock
open SurfaceEnergy.JetCost Construction JointPlan Flags
open HodgeBounds.DiagramBounds ProductDisks BoundaryCosts HodgeBounds
open FinitePanels PassiveWindows Schanuel.Pairing

local instance fixedSky : InterpolationSystem := recovery.sky

attribute [local instance] WindowErrors.Arch.nonzero

variable {P d : ℕ} [NeZero P] {w : Regime} {k : ℝ} {c : ProductDisks.Chart w k P d}
    (X : Reg c.ι) (B : OperandLetters.Design)
    (D : ∀ l, Fin (B.g l) → Reg c.ι)
    (cf : ∀ l j i, GHZ.Config (D l j i)) (π : ∀ l i, X i ≃ ∀ j, D l j i)
    (i : c.ι)

local notation "ord" => thermalOrder X P c.w.m c.F.W.thermalScale B.q i
local notation "D₀" => (fun l j => Reg.post (D l j) c.F.W.thermalScale)
local notation "X₀" => X.post c.F.W.thermalScale

/-- The fixed order carries the clipping identity, the point letters
and the reference letters to their physical counterparts. -/
theorem map_rows (a : B.α) (x : row X P c.w.m B.q i) :
    ord (rows X P c.w.m B D cf π a i x) =
      physicalRows (c := c) (X := X₀) B D₀ cf π a i (ord x) := by
  rcases a with ⟨l, r⟩ | ⟨l, r⟩ | _
  · exact map_templates X P c.w.m D cf π c.F.W B.q (.inl l, some r) i x
  · exact map_templates X P c.w.m D cf π c.F.W B.q (.inr l, some r) i x
  · rfl

/-- Put an arithmetic port order on the physical row. The preparation
read in those ports is exactly the one selected before sampling. -/
theorem physicalPrep_eq {Z : Type} (rel : row X P c.w.m B.q i ≃ Z) (a : B.α) :
    physicalPrep (c := c) (X := X₀) B D₀ cf π i ((ord).symm.trans rel) a =
      prep X P c.w.m B D cf π i rel a := by
  apply Equiv.ext
  intro z
  simp only [physicalPrep, prep, Equiv.permCongr_apply, Equiv.trans_apply,
    Equiv.symm_trans_apply, Equiv.symm_symm, ← map_rows (c := c) X B D cf π i,
    Equiv.symm_apply_apply]

/-- With an existing physical leg, it suffices to transport the fixed
preparation by the composite port identification. -/
theorem physicalPrep_transport {Z : Type}
    (leg : (beltP P c.w.m ◇ (X.post c.F.W.thermalScale ◇
      ampR (X.post c.F.W.thermalScale) B.q)) i ≃ Z) (a : B.α) :
    physicalPrep (c := c) (X := X₀) B D₀ cf π i leg a =
      prep X P c.w.m B D cf π i ((ord).trans leg) a := by
  rw [← physicalPrep_eq (c := c), ← Equiv.trans_assoc, Equiv.symm_trans_self,
    Equiv.refl_trans]

end Chart

end
end SectionConjecture.LogBound.PriceChange.FixedPorts

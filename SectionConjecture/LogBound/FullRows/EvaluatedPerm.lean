import SectionConjecture.LogBound.FullRows.GateBounds
import SectionConjecture.LogBound.PassiveWindows.TemplateProducts

/-!
# Port permutations before the evaluated units

Lemma 22.1 (`lem:compile5`, trmean.tex 37–109) at infinity, P4 of the plan on #2100: the
archimedean analogue of `FullRows/FrozenPerm.lean`. At infinity a gate is given on eventually all
windows by the evaluation, at an archimedean port and relabelled along the rows of the wire, of a
unit (the gates of `FullRows.evaluated_within`); the letter gates are those of the atoms
`U₀ ℓ * glPerm P`. The proof of the lemma leaves "one common initial product with permutations
absorbed in the gates" (trmean.tex 75–76), and "a separate clipping letter acts as the literal
identity" (`blueprint/Proof-TemplateProducts.md` §5, "Uniform choices").

* `evalM_mul_perm`, `evalM_one_submatrix`: the relabelled evaluation of `G * glPerm Q` is that of
  `G` times the permutation matrix of the conjugate of `Q` along the rows, and the relabelled
  evaluation of the identity is the identity (as `frozenUnit_mul_perm`, `frozenUnit_one`).
* `enter_congr`: gates whose matrices agree on eventually all windows act alike on cells.
* `evaluated_mul_perm`: a gate evaluated from `G * glPerm Q` acts as the permutation gate of the
  conjugate of `Q`, followed by a gate evaluated from `G` (as `frozenGate_mul_perm`).
* `evaluated_one`: the identity gate is evaluated from the identity unit at every window, so the
  clipping letter can be the literal identity (as `frozenGate_one`); `evaluated_one_enter`: a gate
  evaluated from the identity acts as the identity.
* `evaluated_extend`: a gate evaluated from `A` and extended by the identity on new slots is
  evaluated from `glTens (A, 1)`.
* `evaluated_within_mul_perm`: the common bound of a gate evaluated from `G * glPerm Q` is that of
  `G` (`evaluated_within`; the gate estimate is unchanged by a permutation).
* `ArchProducts.expansionPorts`, `ArchProducts.expansionGate_perm`: the port permutations of the
  expansion gates of permutation gates at infinity (as `PlacementMean.expansionPorts`), and
  `ArchProducts.templatesGate_shear`: the letter gate `templatesGate` of the digit shears is the
  permutation gate of `templatesPorts` followed by the extended leaf gate.
* `ArchProducts.templatesGate_evaluated`: if the extended leaf gates are evaluated from `U₀ ℓ`, the
  letter gate of `(ℓ, i)` is evaluated from `U₀ ℓ * glPerm P`, with `P` the conjugate of
  `templatesPorts` along the rows. Hence `ArchProducts.templates_evaluated`, the hypothesis `hV`
  of `ArchProducts.templates_pair` for letter gates evaluated from these atoms, and
  `ArchProducts.templates_within`, the common bound of the letter gates.
* `ArchProducts.templates_reserved`: for a reserved leaf with `U₀ γ₀ = 1`, the literal identity is
  evaluated from the atom of the clipping letter `(γ₀, none)`, so it may be the letter gate there.
-/

namespace SectionConjecture.LogBound.FullRows

noncomputable section

open Matrix Filter
open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Puiseux
open Schanuel Schanuel.Presentation Schanuel.Circuit

section Unit

variable {J K : Type} [Field K] [Fintype J] {f : ValuationType}
  {X' P' : Type} [Fintype X'] [DecidableEq X'] [Fintype P'] [DecidableEq P']

/-- **A port permutation before an evaluated unit**, on matrices (the evaluated analogue of
`frozenUnit_mul_perm`). The relabelled evaluation of `G * glPerm Q` is the relabelled evaluation
of `G` times the permutation matrix of the conjugate of `Q` along the rows `rel`. -/
theorem evalM_mul_perm [CompleteSpace f.Top] (p : Port J K f) (rel : X' ≃ P')
    (G : (Matrix P' P' (Puiseux J K))ˣ) (Q : Equiv.Perm P') (h : p.Absolute G.val) :
    (p.evalM (G * glPerm (Puiseux J K) Q).val).submatrix rel rel =
      (p.evalM G.val).submatrix rel rel * (rel.trans (Q.trans rel.symm)).pmat ℂ := by
  rw [Units.val_mul, glPerm_val, Port.evalM_mul h (Port.Clear.pmat Q).abs, Port.evalM_pmat,
    Equiv.mul_pmat, Equiv.mul_pmat]
  ext a b
  simp

omit [Fintype X'] in
/-- The relabelled evaluation of the identity unit is the identity (the evaluated analogue of
`frozenUnit_one`). -/
theorem evalM_one_submatrix (p : Port J K f) (rel : X' ≃ P') :
    (p.evalM (1 : (Matrix P' P' (Puiseux J K))ˣ).val).submatrix rel rel = 1 := by
  rw [Units.val_one, Port.evalM_one, submatrix_one_equiv]

end Unit

section Gate

variable {ι : Type} {W : Env ι} [Sound]

/-- **Gates with eventually equal matrices act alike.** The action of a gate on cells is the
literal push of its matrices (`MatrixIso.act`), which only sees them on eventually all windows
(`Lat.push_congr`). -/
theorem enter_congr {A B : ThermalReg W.thermalScale} {V V' : A ⇝ B}
    (h : ∀ᶠ k in W.U, V.mat k = V'.mat k) (z : Cell W A) : V.enter z = V'.enter z :=
  Cell.ext (Lat.push_congr _ h)

variable {J K : Type} [Field K] [Fintype J] {X : ThermalReg W.thermalScale}
  {P' : ι → Type} [∀ k, Fintype (P' k)] [∀ k, DecidableEq (P' k)]

/-- **A port permutation before an evaluated unit** (P4 (b) of the plan for `lem:compile5` at
infinity; the analogue of `frozenGate_mul_perm`). Let `V` be evaluated from the units `G k * Q k`
at the archimedean ports `p k`, relabelled along the rows `rel k`, and `V'` from the units `G k`,
on eventually all windows (the gates of `evaluated_within`), with `G k` converging absolutely
there. Then `V` acts as the permutation gate of the conjugates of `Q k` along the rows, followed
by `V'`. -/
theorem evaluated_mul_perm (p : ι → Port J K .arch) (rel : ∀ k, X k ≃ P' k)
    (G : ∀ k, (Matrix (P' k) (P' k) (Puiseux J K))ˣ) (Q : ∀ k, Equiv.Perm (P' k))
    {V V' : X ⇝ X} (hG : ∀ᶠ k in W.U, (p k).Absolute (G k).val)
    (hV : ∀ᶠ k in W.U,
      V.mat k = ((p k).evalM (G k * glPerm (Puiseux J K) (Q k)).val).submatrix (rel k) (rel k))
    (hV' : ∀ᶠ k in W.U, V'.mat k = ((p k).evalM (G k).val).submatrix (rel k) (rel k))
    (z : Cell W X) :
    V.enter z =
      V'.enter ((MatrixIso.perm fun k => (rel k).trans ((Q k).trans (rel k).symm)).enter z) := by
  have e : V.enter z =
      (MatrixIso.perm (fun k => (rel k).trans ((Q k).trans (rel k).symm)) ⨟ V').enter z := by
    refine enter_congr ?_ z
    filter_upwards [hG, hV, hV'] with k hk hk' hk''
    rw [hk', evalM_mul_perm _ _ _ _ hk, hk'']
  rw [e]
  exact Cell.ext (MatrixIso.act_seq _ _ _)

omit [Sound] in
/-- **The identity gate is evaluated from the identity unit** (P4 (c) at infinity; the analogue
of `frozenGate_one`). At every window the matrix of the literal identity gate is the relabelled
evaluation of the identity, so the clipping letter can be the identity gate (`ho`) while it
satisfies the hypothesis of `evaluated_within`. -/
theorem evaluated_one (p : ι → Port J K .arch) (rel : ∀ k, X k ≃ P' k) (k : ι) :
    (idG : X ⇝ X).mat k =
      ((p k).evalM (1 : (Matrix (P' k) (P' k) (Puiseux J K))ˣ).val).submatrix (rel k) (rel k) :=
  (evalM_one_submatrix (p k) (rel k)).symm

/-- A gate evaluated from the identity unit on eventually all windows acts as the identity. -/
theorem evaluated_one_enter (p : ι → Port J K .arch) (rel : ∀ k, X k ≃ P' k) {V : X ⇝ X}
    (hV : ∀ᶠ k in W.U,
      V.mat k = ((p k).evalM (1 : (Matrix (P' k) (P' k) (Puiseux J K))ˣ).val).submatrix
        (rel k) (rel k))
    (z : Cell W X) : V.enter z = z :=
  (enter_congr (hV.mono fun k hk => hk.trans (evaluated_one p rel k).symm) z).trans
    (Cell.ext (MatrixIso.act_id _))

omit [Sound] in
/-- **An evaluated gate extended by the identity** (Proof-TemplateProducts §5: "Use `U_{rl}` after
the permutation at each endpoint, extended by identity on the extra slots"). If `U` is evaluated
from the units `A k` at the archimedean ports `p k`, relabelled along the rows `rel k`, on
eventually all windows, with `A k` converging absolutely there, then `U` extended by the identity
on `Y` is evaluated from the units `glTens (A k, 1)`, relabelled along `rel k` and the identity
of `Y`. -/
theorem evaluated_extend {Z Y : ThermalReg W.thermalScale} (p : ι → Port J K .arch)
    (rel : ∀ k, (Z ◇ X) k ≃ P' k) (A : ∀ k, (Matrix (P' k) (P' k) (Puiseux J K))ˣ)
    {U : Z ◇ X ⇝ Z ◇ X} (hA : ∀ᶠ k in W.U, (p k).Absolute (A k).val)
    (hU : ∀ᶠ k in W.U, U.mat k = ((p k).evalM (A k).val).submatrix (rel k) (rel k)) :
    ∀ᶠ k in W.U, (invG assocG ⨟ (U ⨷ idG) ⨟ assocG : Z ◇ (X ◇ Y) ⇝ _).mat k =
      ((p k).evalM (Groups.glTens (A k, 1)).val).submatrix
        ((Equiv.prodAssoc _ _ _).symm.trans ((rel k).prodCongr (Equiv.refl _)))
        ((Equiv.prodAssoc _ _ _).symm.trans ((rel k).prodCongr (Equiv.refl _))) := by
  filter_upwards [hA, hU] with k hk hk'
  rw [Groups.glTens_val, Units.val_one, Port.evalM_kron hk Puiseux.absoluteM_one,
    Port.evalM_one]
  simp only [hk']
  ext ⟨a, b, c⟩ ⟨a', b', c'⟩
  simp [Equiv.mul_pmat, Equiv.pmat_mul, Matrix.kroneckerMap_apply, Matrix.one_apply]

omit [Sound] in
/-- **The common bound of a gate evaluated after a port permutation** (Lemma 22.1, trmean.tex
l.57–60; the Addendum, (W5) at infinity, l.1215; Proof-TemplateProducts §5: "Each direction of
the gate estimate is unchanged by composition with a permutation"). If a gate is evaluated from
`G k * glPerm (Q k)` on eventually all windows, and the evaluations of `G k` and of its inverse
are eventually metered by `c`, then the gate has the common bound `c` (`evaluated_within`). -/
theorem evaluated_within_mul_perm (V : X ⇝ X) (p : ι → Port J K .arch) (rel : ∀ k, X k ≃ P' k)
    (G : ∀ k, (Matrix (P' k) (P' k) (Puiseux J K))ˣ) (Q : ∀ k, Equiv.Perm (P' k)) {c : ℝ}
    (hV : ∀ᶠ k in W.U,
      V.mat k = ((p k).evalM (G k * glPerm (Puiseux J K) (Q k)).val).submatrix (rel k) (rel k))
    (hm : ∀ᶠ k in W.U,
      (p k).Metered (W.t k) c (G k).val ∧ (p k).Metered (W.t k) c (G k).inv) :
    ArchDecay.Within V c := by
  refine evaluated_within V p rel (fun k => G k * glPerm (Puiseux J K) (Q k)) hV ?_
  filter_upwards [hm] with k hk
  have h := (Port.Rated.mul (A := G k) hk (Port.Rated.perm (Q k)))
  rw [add_zero] at h
  exact h

end Gate

end
end SectionConjecture.LogBound.FullRows

namespace SectionConjecture.LogBound.ArchProducts

noncomputable section

open Matrix Filter
open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Puiseux
open Schanuel Schanuel.Presentation Schanuel.Circuit Schanuel.Window
open PlacementMean
open MatrixIso.PermTrace (stepSeq stepPar stepInv)

section Ports

variable {ι : Type} {w : ThermalScale ι} {A B : ThermalReg w}

/-- The port permutations of the slot swaps `gate B n j` at infinity, which move the first slot
to the slot `j` (`PlacementMean.gatePorts` at the receiver). -/
def gatePorts (B : ThermalReg w) : (n : ℕ) → Slot n → ∀ k, Equiv.Perm ((ampR B n) k)
  | 0, _ => fun _ => Equiv.refl _
  | n+1, .inl j => fun k => (gatePorts B n j k).prodCongr (Equiv.refl _)
  | n+1, .inr j => fun k =>
      ((gatePorts B n j k).prodCongr (Equiv.refl _)).trans (Equiv.prodComm _ _)

/-- The port permutations of `extend (MatrixIso.perm f) n` at infinity: `f` on the doubled
register and the identity on every new slot. -/
def extendPorts (f : ∀ k, Equiv.Perm ((A ◇ B) k)) :
    (n : ℕ) → ∀ k, Equiv.Perm ((A ◇ ampR B n) k)
  | 0 => f
  | n+1 => fun k => (Equiv.prodAssoc _ _ _).symm.trans
      (((extendPorts f n k).prodCongr (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _))

/-- The port permutations of the leaves `leaf (fun a => MatrixIso.perm (f a)) n i` at
infinity. -/
def leafPorts {α : Type} (f : α → ∀ k, Equiv.Perm ((A ◇ B) k)) (n : ℕ) (i : Slot n × α) :
    ∀ k, Equiv.Perm ((A ◇ ampR B n) k) :=
  fun k => (extendPorts (f i.2) n k).trans ((Equiv.refl _).prodCongr (gatePorts B n i.1 k))

/-- The port permutations of the gates `expansionGate (fun v => MatrixIso.perm (f v)) n` at
infinity: the identity at the clipping letter, and the leaf permutations otherwise
(`PlacementMean.expansionPorts` at the receiver). -/
def expansionPorts {β : Type} (f : β → ∀ k, Equiv.Perm ((A ◇ B) k)) (n : ℕ) :
    Option (Slot n × β) → ∀ k, Equiv.Perm ((A ◇ ampR B n) k)
  | none => fun _ => Equiv.refl _
  | some i => leafPorts f n i

/-- The slot swaps are permutation gates at infinity. -/
theorem gate_eq_perm (B : ThermalReg w) (n : ℕ) (j : Slot n) :
    gate B n j = MatrixIso.perm (gatePorts B n j) := by
  induction n with
  | zero => exact MatrixIso.perm_idG
  | succ n ih =>
    cases j with
    | inl j => exact stepPar (ih j) MatrixIso.perm_idG
    | inr j => exact stepSeq (stepPar (ih j) MatrixIso.perm_idG) MatrixIso.perm_swapG

/-- Extending a permutation gate by the identity on the new slots gives a permutation gate. -/
theorem extend_perm (f : ∀ k, Equiv.Perm ((A ◇ B) k)) (n : ℕ) :
    extend (A := A) (B := B) (MatrixIso.perm f) n = MatrixIso.perm (extendPorts f n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact stepSeq (stepInv MatrixIso.perm_assocG)
      (stepSeq (stepPar ih MatrixIso.perm_idG) MatrixIso.perm_assocG)

/-- The leaves of a family of permutation gates are permutation gates at infinity. -/
theorem leaf_perm {α : Type} {g : α → (A ◇ B ⇝ A ◇ B)} {f : α → ∀ k, Equiv.Perm ((A ◇ B) k)}
    (h : ∀ a, g a = MatrixIso.perm (f a)) (n : ℕ) (i : Slot n × α) :
    leaf g n i = MatrixIso.perm (leafPorts f n i) :=
  stepSeq ((congrArg (extend · n) (h i.2)).trans (extend_perm (f i.2) n))
    (stepPar MatrixIso.perm_idG (gate_eq_perm B n i.1))

/-- **The expansion gates of permutation gates are permutation gates at infinity**: the gate
`expansionGate (fun v => MatrixIso.perm (f v)) n i` is the permutation gate of
`expansionPorts f n i` (`PlacementMean.expansionGate_perm` at the receiver). -/
theorem expansionGate_perm {β : Type} (f : β → ∀ k, Equiv.Perm ((A ◇ B) k)) (n : ℕ)
    (i : Option (Slot n × β)) :
    expansionGate (A := A) (B := B) (fun v => MatrixIso.perm (f v)) n i =
      MatrixIso.perm (expansionPorts f n i) := by
  cases i with
  | none => exact MatrixIso.perm_idG
  | some i => exact leaf_perm (fun _ => rfl) n i

end Ports

variable {ι γ : Type} {W : Env ι} {X : ThermalReg W.thermalScale} {P : ℕ} [NeZero P]
    {m : ι → ℕ} [∀ i, NeZero (m i)]

/-- The port permutations of the XOR shears of the leaf `v` of `chords` at infinity, in the digit
coordinates `φ` (`chordPorts`); `shearGate φ c v` is their permutation gate. -/
abbrev shearPorts {g : ℕ} {D : Fin g → ThermalReg W.thermalScale} (φ : ∀ i, X i ≃ ∀ j, D j i)
    (c : ∀ j i, GHZ.Config (D j i)) (v : List Bool) : ∀ i, Equiv.Perm ((X ◇ X) i) :=
  chordPorts φ (fun j i => (c j i).shear) v

/-- The port permutations of the letter `(ℓ, i)` before its leaf gate in `templatesGate` for the
digit shears: the identity on the belt, and the expansion ports of the shears of the leaf `ℓ` on
the padded register. -/
def templatesPorts {g : γ → ℕ} {D : ∀ ℓ, Fin (g ℓ) → ThermalReg W.thermalScale}
    (φ : ∀ ℓ i, X i ≃ ∀ j, D ℓ j i) (c : ∀ ℓ j i, GHZ.Config (D ℓ j i)) (n : ℕ)
    (ci : γ × Option (Slot n × List Bool)) :
    ∀ k, Equiv.Perm ((beltP P m ◇ (X ◇ ampR X n)) k) :=
  fun k => (Equiv.refl _).prodCongr (expansionPorts (shearPorts (φ ci.1) (c ci.1)) n ci.2 k)

/-- **The letter gates of the digit shears are a port permutation followed by the extended leaf
gate** (P4 (a) at infinity, for `templatesGate`; trmean.tex 75–76: "permutations absorbed in the
gates"). -/
theorem templatesGate_shear (U : γ → (beltP P m ◇ X ⇝ beltP P m ◇ X)) {g : γ → ℕ}
    {D : ∀ ℓ, Fin (g ℓ) → ThermalReg W.thermalScale} (φ : ∀ ℓ i, X i ≃ ∀ j, D ℓ j i)
    (c : ∀ ℓ j i, GHZ.Config (D ℓ j i)) (n : ℕ) (ci : γ × Option (Slot n × List Bool)) :
    templatesGate U (fun ℓ => shearGate (φ ℓ) (c ℓ)) n ci =
      MatrixIso.perm (templatesPorts φ c n ci) ⨟ (invG assocG ⨟ (U ci.1 ⨷ idG) ⨟ assocG) :=
  congrArg (· ⨟ _) (stepPar MatrixIso.perm_idG (expansionGate_perm _ n ci.2))

variable [Sound] {J K : Type} [Field K] [Fintype J]
  {P' : ι → Type} [∀ k, Fintype (P' k)] [∀ k, DecidableEq (P' k)]

omit [Sound] in
/-- **The letter gates of the template bridge at infinity are evaluated atom gates** (P4 of the
plan for `lem:compile5` at infinity; Proof-TemplateProducts §5: "Use `U_{rl}` after the
permutation at each endpoint, extended by identity on the extra slots"; trmean.tex 75–76). Let the
extended leaf gate of each leaf `ℓ` be evaluated from the units `U₀ ℓ k`, at the archimedean
ports `p k` and relabelled along the rows `rel k`, on eventually all windows, with `U₀ ℓ k`
converging absolutely there (for instance by `FullRows.evaluated_extend`). Then the letter gate
`templatesGate` of `(ℓ, i)` with the digit shears is evaluated from `U₀ ℓ k * glPerm (P k)`, where
`P k` is the conjugate along the rows of the port permutation `templatesPorts φ c n (ℓ, i) k`.

Proof: from `templatesGate_shear` and `FullRows.evalM_mul_perm`. -/
theorem templatesGate_evaluated (U : γ → (beltP P m ◇ X ⇝ beltP P m ◇ X)) {g : γ → ℕ}
    {D : ∀ ℓ, Fin (g ℓ) → ThermalReg W.thermalScale} (φ : ∀ ℓ i, X i ≃ ∀ j, D ℓ j i)
    (c : ∀ ℓ j i, GHZ.Config (D ℓ j i)) (n : ℕ) (p : ι → Port J K .arch)
    (rel : ∀ k, (beltP P m ◇ (X ◇ ampR X n)) k ≃ P' k)
    (U₀ : γ → ∀ k, (Matrix (P' k) (P' k) (Puiseux J K))ˣ)
    (h : ∀ ℓ, ∀ᶠ k in W.U, (p k).Absolute (U₀ ℓ k).val)
    (hU : ∀ ℓ, ∀ᶠ k in W.U, (invG assocG ⨟ (U ℓ ⨷ idG) ⨟ assocG).mat k =
      ((p k).evalM (U₀ ℓ k).val).submatrix (rel k) (rel k))
    (ci : γ × Option (Slot n × List Bool)) :
    ∀ᶠ k in W.U, (templatesGate U (fun ℓ => shearGate (φ ℓ) (c ℓ)) n ci).mat k =
      ((p k).evalM (U₀ ci.1 k *
        glPerm (Puiseux J K) ((rel k).permCongr (templatesPorts φ c n ci k))).val).submatrix
          (rel k) (rel k) := by
  rw [templatesGate_shear]
  filter_upwards [h ci.1, hU ci.1] with k hk hk'
  refine Eq.trans ?_ (FullRows.evalM_mul_perm _ _ _ _ hk).symm
  have e : (rel k).trans (((rel k).permCongr (templatesPorts φ c n ci k)).trans (rel k).symm) =
      templatesPorts φ c n ci k :=
    Equiv.ext fun x => by simp [Equiv.permCongr_apply]
  rw [← hk', e]

/-- **The hypothesis `hV` of `ArchProducts.templates_pair` for evaluated letter gates.** Under
the hypotheses of `templatesGate_evaluated`, letter gates evaluated from `U₀ ℓ k * glPerm (P k)`
on eventually all windows act as `templatesGate` with the digit shears. At the clipping letter of
a reserved leaf, `templates_reserved` gives this hypothesis for the identity gate. -/
theorem templates_evaluated (U : γ → (beltP P m ◇ X ⇝ beltP P m ◇ X)) {g : γ → ℕ}
    {D : ∀ ℓ, Fin (g ℓ) → ThermalReg W.thermalScale} (φ : ∀ ℓ i, X i ≃ ∀ j, D ℓ j i)
    (c : ∀ ℓ j i, GHZ.Config (D ℓ j i)) (n : ℕ) (p : ι → Port J K .arch)
    (rel : ∀ k, (beltP P m ◇ (X ◇ ampR X n)) k ≃ P' k)
    (U₀ : γ → ∀ k, (Matrix (P' k) (P' k) (Puiseux J K))ˣ)
    (h : ∀ ℓ, ∀ᶠ k in W.U, (p k).Absolute (U₀ ℓ k).val)
    (hU : ∀ ℓ, ∀ᶠ k in W.U, (invG assocG ⨟ (U ℓ ⨷ idG) ⨟ assocG).mat k =
      ((p k).evalM (U₀ ℓ k).val).submatrix (rel k) (rel k))
    (V : γ × Option (Slot n × List Bool) →
      (beltP P m ◇ (X ◇ ampR X n) ⇝ beltP P m ◇ (X ◇ ampR X n)))
    (hV : ∀ ci, ∀ᶠ k in W.U, (V ci).mat k =
      ((p k).evalM (U₀ ci.1 k *
        glPerm (Puiseux J K) ((rel k).permCongr (templatesPorts φ c n ci k))).val).submatrix
          (rel k) (rel k))
    (ci : γ × Option (Slot n × List Bool)) (z : Cell W (beltP P m ◇ (X ◇ ampR X n))) :
    (V ci).enter z = (templatesGate U (fun ℓ => shearGate (φ ℓ) (c ℓ)) n ci).enter z :=
  FullRows.enter_congr (((hV ci).and (templatesGate_evaluated U φ c n p rel U₀ h hU ci)).mono
    fun _ hk => hk.1.trans hk.2.symm) z

omit [Sound] in
/-- **The common bound of the letter gates of the template bridge at infinity** (Lemma 22.1,
trmean.tex l.57–60; Proof-TemplateProducts §5: "Each direction of the gate estimate is unchanged
by composition with a permutation"). Under the hypotheses of `templatesGate_evaluated`, if the
evaluations of `U₀ ℓ k` and of its inverse are eventually metered by `a`, then every letter gate
`templatesGate` with the digit shears has the common bound `a`. -/
theorem templates_within (U : γ → (beltP P m ◇ X ⇝ beltP P m ◇ X)) {g : γ → ℕ}
    {D : ∀ ℓ, Fin (g ℓ) → ThermalReg W.thermalScale} (φ : ∀ ℓ i, X i ≃ ∀ j, D ℓ j i)
    (c : ∀ ℓ j i, GHZ.Config (D ℓ j i)) (n : ℕ) (p : ι → Port J K .arch)
    (rel : ∀ k, (beltP P m ◇ (X ◇ ampR X n)) k ≃ P' k)
    (U₀ : γ → ∀ k, (Matrix (P' k) (P' k) (Puiseux J K))ˣ) {a : ℝ}
    (hm : ∀ ℓ, ∀ᶠ k in W.U,
      (p k).Metered (W.t k) a (U₀ ℓ k).val ∧ (p k).Metered (W.t k) a (U₀ ℓ k).inv)
    (hU : ∀ ℓ, ∀ᶠ k in W.U, (invG assocG ⨟ (U ℓ ⨷ idG) ⨟ assocG).mat k =
      ((p k).evalM (U₀ ℓ k).val).submatrix (rel k) (rel k))
    (ci : γ × Option (Slot n × List Bool)) :
    ArchDecay.Within (templatesGate U (fun ℓ => shearGate (φ ℓ) (c ℓ)) n ci) a :=
  FullRows.evaluated_within_mul_perm _ p rel (U₀ ci.1) _
    (templatesGate_evaluated U φ c n p rel U₀ (fun ℓ => (hm ℓ).mono fun _ hk => hk.1.abs) hU ci)
    (hm ci.1)

omit [Sound] in
/-- **The clipping letter of a reserved leaf is the literal identity** (#2100, adamtopaz's point
3 of 19:30 on 25 Dec; Proof-TemplateProducts §5: "A separate clipping letter acts as the literal
identity"). If the atom of the reserved leaf `γ₀` is the identity, `U₀ γ₀ k = 1`, then at every
window the matrix of the identity gate is the evaluation required by `templates_evaluated` at the
clipping letter `(γ₀, none)`. So the letter gate there may be `idG`, which gives `ho`. -/
theorem templates_reserved {g : γ → ℕ} {D : ∀ ℓ, Fin (g ℓ) → ThermalReg W.thermalScale}
    (φ : ∀ ℓ i, X i ≃ ∀ j, D ℓ j i) (c : ∀ ℓ j i, GHZ.Config (D ℓ j i)) (n : ℕ)
    (p : ι → Port J K .arch) (rel : ∀ k, (beltP P m ◇ (X ◇ ampR X n)) k ≃ P' k)
    (U₀ : γ → ∀ k, (Matrix (P' k) (P' k) (Puiseux J K))ˣ) (γ₀ : γ) (k : ι)
    (h₀ : U₀ γ₀ k = 1) :
    (idG : beltP P m ◇ (X ◇ ampR X n) ⇝ _).mat k =
      ((p k).evalM (U₀ γ₀ k * glPerm (Puiseux J K)
        ((rel k).permCongr (templatesPorts φ c n (γ₀, none) k))).val).submatrix
          (rel k) (rel k) := by
  have e : (rel k).permCongr (templatesPorts (P := P) (m := m) φ c n (γ₀, none) k) = 1 := by
    ext x
    simp [templatesPorts, expansionPorts]
  rw [e, map_one, h₀, mul_one]
  exact FullRows.evaluated_one p rel k

end
end SectionConjecture.LogBound.ArchProducts

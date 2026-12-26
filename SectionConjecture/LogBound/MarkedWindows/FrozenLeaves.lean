import SectionConjecture.LogBound.MarkedWindows.TemplateAssembly
import SectionConjecture.LogBound.FullRows.FrozenPerm

/-!
# The frozen leaves of the marked rows at the receiver

Lemma 22.1 (`lem:compile5`, trmean.tex 53–58 and 74–88), trwindow.tex 209–221, addendum W1 and W5
(lines 1198, 1202, 1213, 1215), Proof-TemplateProducts §§2 and 5–6. This is the receiver side of
the O5 leaf identification of #2100. It ties the leaf rows of the receiver to the template products
of `MarkedWindows.paid_of_templates` and to the stored full-array units, which the receiver shares
with the operand at infinity (`PassiveWindows.ArchLeaves`).

* `MarkedWindows.FrozenLeaves`: the points of the moving leaves as relabelled template products;
  the leaf gates as frozen units of the stored entries; identity gates at the references; the
  placed letter gates as frozen atoms with the actual preparations, and the preparations as the
  transported digit shears.
* `FrozenLeaves.gates_frozen`: every leaf gate is the frozen unit of its leaf unit.
* `FrozenLeaves.hV`: the hypothesis `hV` of `paid_of_templates`, from the atoms and preparations
  (`FullRows.frozenUnit_mul_perm`).
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.MarkedWindows

noncomputable section
open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds
open Nonstandard Grid ValuedLattice DigitWindows Groups
open scoped Alphabet
open Filter Topology
open Flags DigitBlocks ScalarCopy Ranks Realization

variable {h d : ℕ}

open MarkedWires ShortTranslations
open FlagChanges
open OAI.NumberTheory.Transcendence.PadicSchanuel
variable {K : Region} {Z : Systems} {S : Polylogarithm.Shape}

open PolyAction PolynomialFrames
variable {I : Type} [Fintype I] [DecidableEq I] {d₀ : ℕ}

open Matrix RegisterMatch JointFlags NominatedFrames TorusCovariance
open scoped Classical
attribute [local instance] TorusCovariance.Run.fin TorusCovariance.Run.dec Lifts.finite

open TerminalFrames LocalWeights
variable [HasFullValueGroup]
    {b : RegisterMatch.Layout Z S I d₀} {i : S.Q} {C : b.shape.Code}

open EndpointFlags
open TorusActions FourierFrames OrderedBounds
open scoped Kronecker

open Tensor Schanuel Schanuel.Presentation Schanuel.ShiftedLattice
open PadicSchanuel.LatticeGeometry
open OAI.Analysis
open scoped ValuedScan
open Schanuel.Window (belt rack)
open FrequencySlots

open Schanuel.Circuit ValuedAction
open ValuedScan (scan)
open PhysicalWindows
open Schanuel.Pairing
open FlagTests PlacementMean ValuedProducts
open TapTemplates (row)
open VolumeComparison

attribute [local instance] Row.ne EndpointFlags.Paths.group

variable [OperatorBounds]

local instance : ValuedLatticeLaws := PadicSchanuel.ValuedLatticeTheory.holds.sound

variable {Lf : Lifts h d} {i₀ : ℕ} {P : ℕ} [NeZero P] {β : ChargeScale ℕ} {s : ℕ → Side}
    {p : ∀ j, NonarchimedeanPrice ℂ (β.t j)} {Xc : Type} [PseudoMetricSpace Xc]
    {Rg : Ingress Z K h d} {nr lp : ℕ} {τp : ℕ → ℕ} {kd : DenseValueField}
    {Ip Jr : Type}

local notation "C₀" => PriceSystem.frost β kd s p

/-- **The frozen leaves of the marked rows at the receiver** (the receiver side of the O5 leaf
identification of #2100; trmean.tex 53–58, 74–88; trwindow.tex 209–221; addendum W1, W5, lines
1198, 1202, 1213, 1215; Proof-TemplateProducts §§2, 5–6). The leaf rows `F` have the leaves
`Ip ⊕ Jr`: the moving leaves `.inl l`, then the references `.inr j`. The inputs are the depth `n`,
the fractions `θ`, the width `τ`, the registers `X z` and digit registers `D z ℓ` of each marking
`z`, the digit charts `c`, `φ`, the port bijections `π z` of the padded template register onto the
register of the row (one per marking, as in `paid_of_templates`), the local fields `E`, the
embeddings `σ`, the embedded tuples `y z k`, the stored entries `entry q l` of the moving leaves at
the raw rows `q : R` on the ports `Pr q`, with the preparations `prep q` of their letters, the
enumeration `enum z` of the windows of the marking in the raw rows, the port equivalences `rel z k`
of the row register with these ports, and the placed letter gates `V`. The reference leaves carry
the identity unit (`Sum.elim (entry q) 1`). Required:
* `hpoint`: the point of each moving leaf is its template product relabelled along `π z` (the
  `hpoint` of `paid_of_templates` on the moving leaves). The points of the references come per
  test from `Row.digits` and `Row.target_eq_templates`, and `paid_reference` (#2812) pays for them
  together with these gated moving leaves.
* `frozen`, `ref_gate`: on eventually all windows the leaf gate of each moving leaf is the frozen
  unit of its entry at the embedded tuple, relabelled along `rel z k` (value and inverse together);
  the reference leaves carry the identity gate. A reference atom is just its preparation.
* `atoms`, `prep_eq`, `clip`: every placed letter `(ℓ, some r)` is the frozen unit of the leaf unit
  followed by the actual preparation, read along the same `rel z k`; the actual preparation, carried
  back along `rel z k`, is the identity on the belt and the transported shear
  `(π z k).permCongr (expansionPorts (shearPorts (φ z ℓ) (c z ℓ)) n (some r) k)` on the active
  register; the clipping letters carry the leaf gate. Hence `FrozenLeaves.hV`.

Sharing (answers 1, 4–6 of adamtopaz on #2098, 26 Dec). The moving part (the seed realization, the
left tree, the moving digit charts `D z (.inl l)`, `c z (.inl l)`, `φ z (.inl l)` and the bijections
`π`) is the same for the four ordinary readings; the arithmetic source of the moving digit charts is
the moving preparation. The charts of the references come from the reference of each test and are
transported along explicit identifications. H has its own design.

Plug-in of #2924 (`OperandSheets`). The entries and preparations are those of the rows at infinity,
`entry q := (A.row q).placement.motion` and `prep q := (A.row q).placement.prep` with `R := Fin h`,
`Pr q := (A.B q).W.gen.portLayout.port`, `Jv := A.L`, `Kv := A.K`; the leaf unit is then
`(A.row q).placement.leaf`, and `atoms` is `(A.row q).placement.placed` read at the receiver
(`Banks.Fits.registered_placed`, `receiver_gate`). The receiver of #2924 takes one placement
`u l` on the ports of its own bank at each receiver window `l`. For the join, `u l` is the
placement of the raw row `enum z k` of that window, carried to those ports by a port equivalence
if they differ, and `rel z k` includes that equivalence; both port maps then land on the ports
`Pr (enum z k)`. If the raw bank changes along the windows, normalize the units to one field and
variable set first (as `placed_unit` does with `upU`). -/
structure FrozenLeaves (F : LeafRows Lf i₀ b K C i P β s p Xc Rg nr lp τp (Ip ⊕ Jr))
    (n : ℕ) {g : Ip ⊕ Jr → ℕ} (θ : ∀ ℓ, Fin (g ℓ) → unitInterval) (τ : ℝ)
    (X : Fin F.M → Safe (β.frost kd))
    (D : Fin F.M → ∀ ℓ, Fin (g ℓ) → Safe (β.frost kd))
    (c : ∀ z ℓ j i, AddCommGroup (D z ℓ j i)) (φ : ∀ z ℓ i, X z i ≃ ∀ j, D z ℓ j i)
    (π : ∀ z i, (X z ◇ ampR (X z) n).toReg i ≃ active (F.rows z).run i)
    {Jv Kv : Type} [Field Kv] [Fintype Jv] {pr : ℕ} [Fact pr.Prime]
    (E : ℕ → LocalPriceExtension pr) (σ : ℕ → Kv →+* ℂ_[pr]) (y : Fin F.M → ℕ → Jv → ℂ_[pr])
    {R : Type} (Pr : R → Type) [∀ q, Fintype (Pr q)] [∀ q, DecidableEq (Pr q)]
    (entry : ∀ q, Ip → (Matrix (Pr q) (Pr q) (Puiseux Jv Kv))ˣ)
    (prep : ∀ q, Ip ⊕ Jr → Slot n × List Bool → Equiv.Perm (Pr q))
    (enum : Fin F.M → ℕ → R)
    (rel : ∀ z k, ((belt P (F.rows z).m).prod (active (F.rows z).run)) k ≃ Pr (enum z k))
    (V : ∀ z : Fin F.M, (Ip ⊕ Jr) × Option (Slot n × List Bool) →
      Gate (β.envₚ s p) ((belt P (F.rows z).m).prod (active (F.rows z).run))) : Prop where
  /-- The point of each moving leaf is its relabelled template product. -/
  hpoint : ∀ z (l : Ip), F.points z (.inl l) = SmallSpaces.reindex s p
    ((belt P (F.rows z).m).prod (X z ◇ ampR (X z) n).toReg)
    ((belt P (F.rows z).m).prod (active (F.rows z).run))
    (fun i => (Equiv.refl _).prodCongr (π z i))
    (hallO C₀ ((belt P (F.rows z).m).safe (β.frost kd)) ⊠
      (run (AdmissibleGate.perm (X := row (D z (.inl l))) (Y := X z) fun i => (φ z (.inl l) i).symm)
        (templates C₀ (D z (.inl l)) fun j => (θ (.inl l) j : ℝ) * τ) ⊠
          amp (hallO C₀ (X z)) n)).point
  /-- The leaf gate of each moving leaf is the frozen unit of its entry. -/
  frozen : ∀ z (l : Ip), ∀ᶠ k in (β.envₚ s p).U, ∃ hk hk',
    (F.gates z (.inl l)).matrix k =
      FullRows.frozenUnit (E k) (σ k) (y z k) (rel z k) (entry (enum z k) l) hk hk'
  /-- The reference leaves carry no leaf gate. -/
  ref_gate : ∀ z (j : Jr), F.gates z (.inr j) = Gate.identity _ _
  /-- **The atoms**: each placed letter is the frozen unit of the leaf unit followed by the actual
  preparation of the letter. -/
  atoms : ∀ z ℓ r, ∀ᶠ k in (β.envₚ s p).U, ∃ hk hk',
    (V z (ℓ, some r)).matrix k = FullRows.frozenUnit (E k) (σ k) (y z k) (rel z k)
      (Sum.elim (entry (enum z k)) (fun _ => 1) ℓ *
        glPerm (Puiseux Jv Kv) (prep (enum z k) ℓ r)) hk hk'
  /-- **The actual preparations are the transported shears**: carried back along `rel z k`, the
  preparation of a letter is the identity on the belt and the shear ports of its address, carried
  by `π z`, on the active register. -/
  prep_eq : ∀ z ℓ r, ∀ᶠ k in (β.envₚ s p).U,
    (rel z k).symm.permCongr (prep (enum z k) ℓ r) = (Equiv.refl _).prodCongr
      ((π z k).permCongr (expansionPorts (shearPorts (φ z ℓ) (c z ℓ)) n (some r) k))
  /-- The clipping letters carry the leaf gate. -/
  clip : ∀ z ℓ, ∀ᶠ k in (β.envₚ s p).U, (V z (ℓ, none)).matrix k = (F.gates z ℓ).matrix k

namespace FrozenLeaves

variable {F : LeafRows Lf i₀ b K C i P β s p Xc Rg nr lp τp (Ip ⊕ Jr)} {n : ℕ}
    {g : Ip ⊕ Jr → ℕ} {θ : ∀ ℓ, Fin (g ℓ) → unitInterval} {τ : ℝ}
    {X : Fin F.M → Safe (β.frost kd)} {D : Fin F.M → ∀ ℓ, Fin (g ℓ) → Safe (β.frost kd)}
    {c : ∀ z ℓ j i, AddCommGroup (D z ℓ j i)} {φ : ∀ z ℓ i, X z i ≃ ∀ j, D z ℓ j i}
    {π : ∀ z i, (X z ◇ ampR (X z) n).toReg i ≃ active (F.rows z).run i}
    {Jv Kv : Type} [Field Kv] [Fintype Jv] {pr : ℕ} [Fact pr.Prime]
    {E : ℕ → LocalPriceExtension pr} {σ : ℕ → Kv →+* ℂ_[pr]} {y : Fin F.M → ℕ → Jv → ℂ_[pr]}
    {R : Type} {Pr : R → Type} [∀ q, Fintype (Pr q)] [∀ q, DecidableEq (Pr q)]
    {entry : ∀ q, Ip → (Matrix (Pr q) (Pr q) (Puiseux Jv Kv))ˣ}
    {prep : ∀ q, Ip ⊕ Jr → Slot n × List Bool → Equiv.Perm (Pr q)} {enum : Fin F.M → ℕ → R}
    {rel : ∀ z k, ((belt P (F.rows z).m).prod (active (F.rows z).run)) k ≃ Pr (enum z k)}
    {V : ∀ z : Fin F.M, (Ip ⊕ Jr) × Option (Slot n × List Bool) →
      Gate (β.envₚ s p) ((belt P (F.rows z).m).prod (active (F.rows z).run))}
    (L : FrozenLeaves F n θ τ X D c φ π E σ y Pr entry prep enum rel V)
include L

/-- **Every leaf gate is the frozen unit of its leaf unit**: for the moving leaves by `frozen`,
for the references, whose unit is the identity, by `ref_gate` and `FullRows.frozenUnit_one`. -/
theorem gates_frozen (z : Fin F.M) (ℓ : Ip ⊕ Jr) : ∀ᶠ k in (β.envₚ s p).U, ∃ hk hk',
    (F.gates z ℓ).matrix k = FullRows.frozenUnit (E k) (σ k) (y z k) (rel z k)
      (Sum.elim (entry (enum z k)) (fun _ => 1) ℓ) hk hk' := by
  cases ℓ with
  | inl l => exact L.frozen z l
  | inr j =>
    refine .of_forall fun k => ⟨Puiseux.absoluteM_one, Puiseux.absoluteM_one, ?_⟩
    rw [L.ref_gate z j]
    exact (FullRows.frozenUnit_one _ _ _ _ _ _).symm

/-- **The hypothesis `hV` of `paid_of_templates`** for the placed letter gates: each acts as its
leaf gate after the transported shear ports of its address. At a placed letter this is
`FullRows.frozenUnit_mul_perm` with `atoms` and `prep_eq`; at a clipping letter the ports are the
identity. -/
theorem hV (z : Fin F.M) (ci : (Ip ⊕ Jr) × Option (Slot n × List Bool))
    (w : ValuedOriginComponent (β.envₚ s p)
      ((belt P (F.rows z).m).prod (active (F.rows z).run))) :
    (V z ci).act w = (F.gates z ci.1).act
      (((ValuedAction.Gate.perm (β.envₚ s p) (active (F.rows z).run) fun i =>
        (π z i).permCongr (expansionPorts (shearPorts (φ z ci.1) (c z ci.1)) n ci.2 i)).passive
          (belt P (F.rows z).m)).act w) := by
  apply Component.ext
  simp only [ValuedAction.Gate.value]
  rw [ValuedLattice.push_push]
  apply ValuedLattice.push_congr
  obtain ⟨ℓ, _ | r⟩ := ci
  · filter_upwards [L.clip z ℓ] with k hk
    change ((V z (ℓ, none)).matrix k).val =
      ((F.gates z ℓ).matrix k).val * (1 ⊗ₖ ((π z k).permCongr (Equiv.refl _)).pmat ℂ)
    rw [hk, Equiv.permCongr_refl, Equiv.pmat_refl, one_kronecker_one, Matrix.mul_one]
  · filter_upwards [L.atoms z ℓ r, L.prep_eq z ℓ r, L.gates_frozen z ℓ] with k
      ⟨hk, hk', ha⟩ he ⟨hl, hl', hg⟩
    change ((V z (ℓ, some r)).matrix k).val = ((F.gates z ℓ).matrix k).val *
      (1 ⊗ₖ ((π z k).permCongr (expansionPorts (shearPorts (φ z ℓ) (c z ℓ)) n (some r) k)).pmat ℂ)
    rw [ha, hg, FullRows.frozenUnit_mul_perm _ _ _ _ _ _ hl hl' hk hk']
    congr 1
    have e : (rel z k).trans ((prep (enum z k) ℓ r).trans (rel z k).symm) =
        (rel z k).symm.permCongr (prep (enum z k) ℓ r) :=
      Equiv.ext fun _ => rfl
    rw [e, he, Equiv.pmat_prodCongr, Equiv.pmat_refl]

end FrozenLeaves

end
end SectionConjecture.LogBound.MarkedWindows

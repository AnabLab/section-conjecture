import SectionConjecture.LogBound.ArchOutput.Samples
import SectionConjecture.LogBound.InternalSheets.GateEndpoints
import SectionConjecture.LogBound.MarkedCatalogue.DirectedBlocks
import SectionConjecture.LogBound.ScanReading.Clipping

/-!
# Both signed windows of one issued operand

Trmean 190–222 and Proof-PrescribedRows §§3–4. Read the entries of
the issued block at its own angles and thermal price. A single port
numbering and one evaluation of all letters serve both signs.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.ArchOutput

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Puiseux
open Tensor Schanuel Schanuel.Presentation Schanuel.ThermalPrice Schanuel.Window Schanuel.Pairing
open Schanuel.Circuit Pivot
open FullRows PriceRows SignedSamples RowLaws InternalSheets
open scoped Classical

attribute [local instance] MarkedRows.fintype MarkedRows.field MarkedRows.number

variable {κ : ℝ} {hk : 2 ≤ κ} {b j n : ℕ} {q : ℝ} {c : Parameters}
    {ι ρ : Type} (B : MarkedRows hk b j n q (c.ordinary + c.privateDim)) (x : Arch c b ρ)
    {I J : Type} {u v : Term (Atom I J)}
    {W : Env ι} {P : ℕ} [NeZero P] {m : ι → ℕ} [∀ i, NeZero (m i)]
    {X : ThermalReg W.thermalScale} [Presentation.Sound]
    (A : ScanReading.Compiled W (beltP P m ◇ X) u v) (pp : Fin P) (k : ι)
    (T : Bool → X ⇝ X) (l : Fin n)
    (r : (belt P m) k × X.toReg k ≃ (A.bank k).Leg)
    (point : I → (Block (A.bank k).W.gen.portLayout B.L B.K)ˣ)
    (τ : J → Equiv.Perm (A.bank k).Leg)
    (L : Bool → (Block (A.bank k).W.gen.portLayout B.L B.K)ˣ)

local notation "z₀" => palette B x

/-- The common archimedean port of both signs, at the actual colour of the block. -/
abbrev issuedPort : Port B.L B.K .arch :=
  Port.tinted ((z₀).1.1.comp B.ι) B.e B.S (z₀).2

local notation "G₀" => atomGate point (fun a => glPerm (Puiseux B.L B.K) (τ a))

/-- The unmarked bank row with the clipping floors of the compiled operands. -/
def issuedRow : RowData B.L B.K :=
  ⟨(A.bank k).W.gen.portLayout, I, J, u, v, point, τ, L false, L true,
    r.symm ⁻¹' presentSet pp m X.toReg k, r.symm ⁻¹' futureSet pp m X.toReg k,
    (A.bank k).sites, ⟨(A.bank k).anchor, (A.bank k).anchor.property⟩, A.r false, A.r true⟩

local notation "d₀" => issuedRow B A pp k r point τ L

/-- One comparison in either order. Identify the unsigned row and
use the same event for the two signs. The final evaluations only
enter the positive test. The scores and both projected fills are
those of the block itself. -/
theorem marked_windows {p₀ : Port B.L B.K .arch} (hport : p₀ = issuedPort B x)
    (hrow : B.rows l = d₀)
    (hbell : W.bell k = ⟨(units hk b j).lam, (z₀).1.2, .east⟩)
    (hW : (A.bank k).W.Plain r)
    (hletters : (∀ a, (p₀).Absolute ((G₀) a).val) ∧
      (∀ a, (p₀).Absolute ((G₀) a).inv) ∧
      (∀ a, (A.V a).mat k = ((p₀).evalM ((G₀) a).val).submatrix r r))
    (hlast : ∀ a, (p₀).Absolute (L a).val ∧ (p₀).Absolute (L a).inv ∧
      (ScanReading.replicate (P * m k) (ScanReading.unit (T a) k)).val =
        ((p₀).evalM (L a).val).submatrix r r) :
    Nonempty (MinusWindow A pp q k ((B.source c false).values x l)) ∧
      Nonempty (PlusWindow A pp T q k ((B.source c true).values x l)) := by
  subst p₀
  have source (ε : Bool) :
      (B.source c ε).values x l =
        ((d₀).mark ε q).test.picture B.ι B.e B.S
          (archScalars ((d₀).mark ε q).test.score (units hk b j).lam) (z₀) := by
    change ((B.rows l).mark ε q).test.picture B.ι B.e B.S
      (archScalars ((B.rows l).mark ε q).test.score (units hk b j).lam) (z₀) = _
    rw [hrow]
  have scored (ε : Bool) :=
    scored_archScalars ((d₀).mark ε q).test (tick_pos b).ne' (le_refl (0 : ℝ))
  obtain ⟨hg, hg', hv⟩ := hletters
  obtain ⟨h₁, h₁', ht₁⟩ := hlast false
  obtain ⟨h₂, h₂', ht₂⟩ := hlast true
  rw [source, source]
  exact ⟨⟨⟨B.L, B.K, qbar, (d₀).hY, B.ι, B.e, B.S, _, z₀, hbell, G₀, hg, hg',
      r, hW, hv, L false, L true, proj (Puiseux B.L B.K) (d₀).present, _, scored false, rfl⟩⟩,
    ⟨⟨B.L, B.K, qbar, (d₀).hY, B.ι, B.e, B.S, _, z₀, hbell, G₀, L false, L true, hg, hg',
      h₁, h₁', h₂, h₂', r, hW, hv, ht₁, ht₂, _, scored true, rfl⟩⟩⟩

section Grid

open CostedLists

attribute [local instance] GateBlock.fintype GateBlock.field GateBlock.number

/-- Round the two sealed terms and their clipping radii while
retaining the original cell, layout and letter actions. -/
def roundedCode {o : Atom I J} (hu : u.Sealed o (A.r false))
    (hv : v.Sealed o (A.r true)) (ho : A.V o = idG) (p : ℕ) (δ : ℝ) :
    ScanReading.Compiled W (beltP P m ◇ X) (alignTerm p δ u) (alignTerm p δ v) :=
  ScanReading.ofSealed (r := fun a => align p δ (A.r a)) (alignTerm_sealed p δ hu)
    (alignTerm_sealed p δ hv) A.bank A.mild ho A.g A.hg

variable {M δ y : ℝ} {E : Envelope} {R : ℕ}
    (g : GateBlock.AtPrice hk b j n (c.ordinary + c.privateDim)
      (M + δ / (units hk b j).R) E R)
    (p : ℕ) [Fact p.Prime] (hδ : 0 < δ) (C D : ℝ) (hy : |y| ≤ M)
    (f : I → (Block (A.bank k).W.gen.portLayout g.block.L g.block.K)ˣ)
    (H : Bool → (Block (A.bank k).W.gen.portLayout g.block.L g.block.K)ˣ)
    {o : Atom I J} (hu : u.Sealed o (A.r false))
    (hv : v.Sealed o (A.r true)) (ho : A.V o = idG)

/-- The two actual catalogue rows at the same raw mesh strike. -/
abbrev gridRows (dir : Bool) :
    MarkedRows hk b j n ((units hk b j).R * y) (c.ordinary + c.privateDim) :=
  (GateBlock.AtPrice.compile (M := M) p hδ g dir).gates.marked C D hy

local notation "F₀" => gridRows g p hδ C D hy true
local notation "R₀" => gridRows g p hδ C D hy false
local notation "port₀" => issuedPort (F₀) x
local notation "letters₀" => atomGate f (fun a => glPerm (Puiseux g.block.L g.block.K) (τ a))
local notation "A₀" => roundedCode A hu hv ho p δ

set_option maxHeartbeats 400000 in
/-- Both orders and signs of the rounded comparison from a single
identification of the unrounded forward row. In the catalogue
`true` keeps that order, and `false` exchanges both final gates and
both clipping radii. The colour and the leaf readings stay fixed. -/
theorem directed_windows
    (hrow : g.block.rows l = issuedRow (F₀) A pp k r f τ H)
    (hbell : W.bell k = ⟨(units hk b j).lam, (palette (F₀) x).1.2, .east⟩)
    (hW : (A.bank k).W.Plain r)
    (hletters : (∀ a, (port₀).Absolute ((letters₀) a).val) ∧
      (∀ a, (port₀).Absolute ((letters₀) a).inv) ∧
      (∀ a, (A.V a).mat k = ((port₀).evalM ((letters₀) a).val).submatrix r r))
    (hlast : ∀ a, (port₀).Absolute (H a).val ∧ (port₀).Absolute (H a).inv ∧
      (ScanReading.replicate (P * m k) (ScanReading.unit (T a) k)).val =
        ((port₀).evalM (H a).val).submatrix r r) :
    (Nonempty (MinusWindow (A₀) pp ((units hk b j).R * y) k (((F₀).source c false).values x l)) ∧
      Nonempty (PlusWindow (A₀) pp T ((units hk b j).R * y) k (((F₀).source c true).values x l))) ∧
    (Nonempty (MinusWindow (Reverse.flipComplex (A₀)) pp ((units hk b j).R * y) k
        (((R₀).source c false).values x l)) ∧
      Nonempty (PlusWindow (Reverse.flipComplex (A₀)) pp (fun a => T (!a)) ((units hk b j).R * y) k
        (((R₀).source c true).values x l))) := by
  constructor
  · exact marked_windows (p₀ := port₀) (F₀) x (A₀) pp k T l r f τ H rfl
      (congrArg (fun d => d.rounded p δ) hrow) hbell hW hletters hlast
  · have hp : port₀ = issuedPort (R₀) x := rfl
    refine marked_windows (p₀ := port₀) (R₀) x (Reverse.flipComplex (A₀)) pp k (fun a => T (!a)) l r f τ
      (fun a => H (!a)) hp (congrArg (fun d => d.reverse.rounded p δ) hrow)
      hbell hW ?_ ?_
    · exact hletters
    · exact fun a => hlast (!a)

end Grid

end
end SectionConjecture.LogBound.ArchOutput

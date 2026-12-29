import SectionConjecture.LogBound.TraceCharts.ReferenceCoordinate
import SectionConjecture.LogBound.TraceCharts.DisplayWord
import SectionConjecture.LogBound.PriceChange.OriginalTable

/-! # The cusp and auxiliary coordinates of an issued table -/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors AlgebraicGeometry
open OAI.NumberTheory.Transcendence.OverPoint

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {σ : k →+* ℂ} {O : OriginChart G}
  {s : V.family.Normalized O} {ι : Type} {z : ι → O.R}

namespace SeedLines

variable {S : Type} {J I H : S → Type} {D : ∀ t, B.Paths (J t) (I t) (H t)}
  {C : (Centre.Paths.jointPaths D).OnCover s z σ} {a : SeedLines C}
  {F : ∀ t, SeedFrames (a.line t).cage.W}
  [Fintype S] {levels : S → ℕ}
  {e₀ : ℕ+} {he₀ : ∀ i, Nat.card (GL (F i).I (ZMod (2 ^ levels i))) ∣ e₀.val}
  [DecidableEq S] [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
  [Nontrivial (C.P.Cover B.ring)]

open Matrix OAI.AlgebraicGeometry.ZilberPink Transport
open PeriodCalibration HodgeBounds.DiagramBounds VolumeComparison Puiseux MovingGates
open Schanuel Presentation CAT Circuit Seating Arena SeedCompilation HodgeState
open SeedEstimates SeedEstimates.ArchSlice
open RootedSweep HodgeBounds.FourierGates
open scoped Grid Alphabet

namespace RegisteredFrames

variable (p : a.RegisteredFrames F levels e₀ he₀)

/-- The root room is the room of this same source at the starting
vertex and at the joint order. A loop orbit records the determination
of the root. The original frame is retained separately by the table. -/
def RootAt (v : Σ t, J t) : Prop :=
  ∃ b c, p.HasReading (SpreadIncidence.ofCuspRoot a F levels e₀ he₀ v b).inc c

/-- The actual reduced column in a translated tip frame. Apply the
fixed source change after the instruction and reduce only at the end. -/
def ColumnAt (v : Σ t, J t) (g : GL (F v.1).I (ZMod (2 ^ levels v.1)))
    {I₁ : Type} {K₁ : Region} (col : I₁ → Word K₁) : Prop :=
  let desk := a.actualDesk F levels e₀ he₀ v v
  ∃ (hc : (a.line v.1).M.centre v.2 ∉ (a.line v.1).M.line.holes)
    (u : desk.R₀ →+* ℂ) (m : (a.line v.1).cage.W.Mark)
    (hs : u.comp (desk.tipBase hc) = ((a.line v.1).cage.W.loc m).toRingHom)
    (w : (F v.1).I → ZMod (2 ^ levels v.1))
    (hw : ∀ γ, (desk.tipMonodromy hc hs γ).val *ᵥ w = w)
    (c : (F v.1).I → ZMod (2 ^ levels v.1)) (size : K₁.len ≤ levels v.1),
    p.HasReading (SpreadIncidence.ofTipColumn a F levels e₀ he₀ v hc hs w hw).inc c ∧
    HEq col (fun j => ZMod.castHom (pow_dvd_pow 2 size) (Word K₁) ((g.val *ᵥ c) j))

variable {B₀ : Type} [Fintype B₀] {ι₀ : B₀ → Type} [∀ b, Finite (ι₀ b)]
    {κ J₀ ε : ℝ} {v : Moving ι₀ κ J₀ ε} {Y : Type} [Fintype Y]
    (src : ∀ z, a.BeltSource F levels 1 (SeedEstimates.band ι₀ v.p z))
    {row : Σ r : HRead v, r.moving.Chart Y}

/-- At each original occurrence use its chosen bin. In particular a
repeat compares against the same table point. The position used to
select the tip is the position written in that table. -/
def TableAt (reg : HRead.Registered F levels row) : Prop :=
  let _ := reg.decEq
  let _ := reg.fintype
  ∀ z : B₀ × Fin v.N,
    let x := src z
    let g := v.p.bin z
    let point := reg.table.point z.1 g ⟨z.2, rfl⟩
    reg.line z.1 = x.i ∧
    p.RootAt ⟨x.i, x.pr 0⟩ ∧
    ∃ order : ι₀ z.1 ↪ Fin x.l, HEq point.pos order ∧
      ∀ k, let tip := x.pr (order k).succ
      p.ColumnAt ⟨x.i, tip⟩ (x.g tip) (K₁ := g.r) (point.rows.col k)

end RegisteredFrames
end SeedLines
end SectionConjecture.LogBound.TraceCharts
end

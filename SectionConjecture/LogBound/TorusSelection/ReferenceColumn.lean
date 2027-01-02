import SectionConjecture.LogBound.TorusSelection.ReferenceArms
import SectionConjecture.LogBound.TorusSelection.FrameOrigin
import SectionConjecture.LogBound.TraceCharts.TableAt

/-!
# Auxiliary columns on the marked ticket

Trmark 194–211, 299–318. On the ordinary sheet the comparison taking
the room point to the chosen frame is the reduced dock. The recorded
column is therefore the inverse comparison applied to the invariant
vector. The change of source in the issued table comes afterwards.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors AlgebraicGeometry
open OAI.NumberTheory.Transcendence.OverPoint EtalePathAction

noncomputable section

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

local notation "spread" => AtSpread.jointSpread a F levels e₀ he₀

open Matrix OAI.AlgebraicGeometry.ZilberPink Transport

namespace FrameOrigin
variable (p : a.FrameOrigin F levels e₀ he₀) {v : Σ t, J t}
    (c : a.TipColumn F levels e₀ he₀ v)

local notation "desk₀" => a.actualDesk F levels e₀ he₀ v v
local notation "atF" => markAtFibre a F levels p.origin


/-- Install a shifted notes column at the actual reference point.
The equations in the desk ring are required only on the auxiliary
section. In particular no invariance under other line loops is used. -/
def notesColumn (hc : (a.line v.1).M.centre v.2 ∉ (a.line v.1).M.line.holes)
    {W : VariationTuple} (f : ∀ j, Pass (a.line v.1).cage.W (W.U j))
    (P : TensorPresentation W (F v.1).I)
    (proj : ∀ s t r, (F v.1).integral.trZ s t r =
      P.tr (x := fun j => (f j).lift s) (y := fun j => (f j).lift t)
        (fun j => (f j).sendLift s t r))
    {D₀ : Hall} (b : D₀.A →+* (desk₀).R₀) {m : D₀.Mark}
    (hb : ((atF).comp (AtSpread.deskToW a v v)).comp b = (D₀.loc m).toRingHom)
    (gen : Function.Injective (D₀.loc m))
    (g : ∀ j, Hom D₀ (W.U j)) (factor : ∀ j, ((desk₀).tipBase hc).comp (f j).ψ = b.comp (g j).ψ)
    (ds : W.Same W.cp (fun j => (f j).lift (a.referenceMark F levels e₀ he₀ p.origin v hc)))
    {w : (F v.1).I → ℤ} (hw : P.InvariantVector w) :
    a.TipColumn F levels e₀ he₀ v :=
  let q := a.referenceSeat F levels e₀ he₀ p.origin (v₁ := v) (v₂ := v) hc hc
  { hc := hc
    u := q.u
    s₀ := q.s₁
    hs₀ := q.hs₁
    w := fun i => (((P.shift ds).val *ᵥ w) i : ZMod (2 ^ levels v.1))
    hw := SeedEstimates.RootedSweep.desk_invariant ((desk₀).tipBase hc) q.hs₁
      f b hb gen g factor P (F v.1).integral proj ds hw (levels v.1) }

/-- Evaluate the column in the very frame used for the registered edges. -/
theorem column (hu : c.u = (atF).comp (AtSpread.deskToW a v v))
    (hs : c.s₀ = a.referenceMark F levels e₀ he₀ p.origin v c.hc) :
    c.slot.1.inc.read p.ticket = (p.change v)⁻¹.val *ᵥ c.w := by
  apply (readsAtMark_iff_ticket p.origin p.vertex p.embedding p.σ₀ p.hσ
    p.tuple p.frame c.slot.1 _).mp
  intro t ht
  let ζ : (desk₀).Alg →+* ℂ := t.toRingHom.comp c.slot.1.θ
  have hζ : ζ.comp (algebraMap (desk₀).R₀ (desk₀).Alg) = c.u :=
    RingHom.ext fun r => (congrArg t (c.slot.1.θ_base r)).trans
      ((t.commutes _).trans (RingHom.congr_fun hu.symm r))
  obtain ⟨g, hg⟩ := RoomPoints.exists_seat_path (R := (desk₀).R₀)
    (A := (desk₀).Alg) ζ hζ
  let y := (EtalePathAction.read c.u).symm ⟨ζ, fun r => RingHom.congr_fun hζ r⟩
  have hl : y.toRingHom.comp (desk₀).inl₁ = t.toRingHom.comp ((spread).frame v) :=
    RingHom.ext fun x => congrArg t.toRingHom (DeskPairs.pairMap_inl
      (alg₁ := (desk₀).σ₁.toAlgebra) (alg₂ := (desk₀).σ₂.toAlgebra) _ _ x)
  refine ⟨y, ⟨g, hg⟩, ?_⟩
  have hf : RoomFramed a F levels e₀ he₀ v c.hc
      (y.toRingHom.comp (desk₀).inl₁) c.s₀ (p.change v) := by
    rw [hl, ht, hs]
    exact p.framed v c.hc
  change (((desk₀).tipComparison c.hc c.hs₀).cmp y)⁻¹.val *ᵥ c.w = _
  rw [(desk₀).tipComparison_cmp_of_framed c.hc c.hs₀ y hf]

open PeriodCalibration HodgeBounds.DiagramBounds VolumeComparison Puiseux MovingGates
open Schanuel Presentation CAT Circuit Seating Arena SeedCompilation
open SeedEstimates SeedEstimates.ArchSlice
open RootedSweep HodgeBounds.FourierGates
open scoped Grid Alphabet

variable (G₀ : a.HDiagram F levels e₀ he₀) (M : G₀.Matrices)
  (arrows : ∀ f, ReadsAtMark a F levels e₀ he₀ p.origin p.vertex
    (SpreadIncidence.ofCentralArrow a F levels e₀ he₀ (G₀.arrow f)) (M f))

/-- An indexed column of the diagram satisfies the table test after
the specified change and reduction, with its original value. -/
theorem registered_column (i : G₀.Index) (hi : (G₀.inc i).inc = c.slot.1.inc)
    (hu : c.u = (atF).comp (AtSpread.deskToW a v v))
    (hs : c.s₀ = a.referenceMark F levels e₀ he₀ p.origin v c.hc)
    (g : GL (F v.1).I (ZMod (2 ^ levels v.1))) {r : Region} (size : r.len ≤ levels v.1) :
    (p.register G₀ M arrows).ColumnAt v g (K₁ := r)
      (fun j => ZMod.castHom (pow_dvd_pow 2 size) (Word r)
        ((g.val *ᵥ ((p.change v)⁻¹.val *ᵥ c.w)) j)) := by
  refine ⟨c.hc, c.u, c.s₀, c.hs₀, c.w, c.hw, (p.change v)⁻¹.val *ᵥ c.w, size,
    ?_, HEq.rfl⟩
  have h := p.register_reading G₀ M arrows i
  rw [hi, p.column c hu hs] at h
  exact h

/-- A listed cusp records the orbit of this ticket on its actual desk. -/
theorem registered_root (i : G₀.Index) (base : (EtSite (Sp (desk₀).R₀)).pt)
    (hi : (G₀.inc i).inc = (SpreadIncidence.ofCuspRoot a F levels e₀ he₀ v base).inc) :
    (p.register G₀ M arrows).RootAt v := by
  have h := p.register_reading G₀ M arrows i
  rw [hi] at h
  exact ⟨base, _, h⟩

/-- Test the formula for a column of the issued table directly on its
listed data. No equality of incidence readings is required as an input. -/
def ListedColumn (g : GL (F v.1).I (ZMod (2 ^ levels v.1)))
    {I₁ : Type} {K₁ : Region} (col : I₁ → Word K₁) : Prop :=
  ∃ (d : a.TipColumn F levels e₀ he₀ v) (i : G₀.Index) (size : K₁.len ≤ levels v.1),
    (G₀.inc i).inc = d.slot.1.inc ∧
    d.u = (atF).comp (AtSpread.deskToW a v v) ∧
    d.s₀ = a.referenceMark F levels e₀ he₀ p.origin v d.hc ∧
    HEq col (fun j => ZMod.castHom (pow_dvd_pow 2 size) (Word K₁)
      ((g.val *ᵥ ((p.change v)⁻¹.val *ᵥ d.w)) j))

variable {B₀ : Type} [Fintype B₀] {ι₀ : B₀ → Type} [∀ b, Finite (ι₀ b)]
    {κ J₀ ε : ℝ} {m : Moving ι₀ κ J₀ ε} {Y : Type}
    (src : ∀ z, a.BeltSource F levels 1 (SeedEstimates.band ι₀ m.p z))
    {row : Σ r : HRead m, r.moving.Chart Y}

/-- Keep the actual bin and its position map. It suffices to list its
root and the columns after the original source changes. This check
still applies when two occurrences use the same position. -/
theorem registered_table (reg : HRead.Registered F levels row)
    (listed :
      let _ := reg.decEq
      let _ := reg.fintype
      ∀ z : B₀ × Fin m.N,
        let x := src z
        let g := m.p.bin z
        let point := reg.table.point z.1 g ⟨z.2, rfl⟩
        let root := (⟨x.i, x.pr 0⟩ : Σ t, J t)
        reg.line z.1 = x.i ∧
        (∃ (i : G₀.Index) (b : (EtSite (Sp (a.actualDesk F levels e₀ he₀ root root).R₀)).pt),
          (G₀.inc i).inc = (SpreadIncidence.ofCuspRoot a F levels e₀ he₀ root b).inc) ∧
        ∃ order : ι₀ z.1 ↪ Fin x.l, HEq point.pos order ∧
          ∀ k, let tip := x.pr (order k).succ
          p.ListedColumn G₀ (v := ⟨x.i, tip⟩) (x.g tip) (K₁ := g.r) (point.rows.col k)) :
    (p.register G₀ M arrows).TableAt src reg := by
  let _ := reg.decEq
  let _ := reg.fintype
  intro z
  obtain ⟨eqn, ⟨i, b, hb⟩, order, pos, cols⟩ := listed z
  let x := src z
  refine ⟨eqn, p.registered_root (v := ⟨x.i, x.pr 0⟩) G₀ M arrows i b hb, order, pos, fun k => ?_⟩
  obtain ⟨d, j, size, hj, hu, hs, h⟩ := cols k
  let t : Σ i, J i := ⟨x.i, x.pr (order k).succ⟩
  refine ⟨d.hc, d.u, d.s₀, d.hs₀, d.w, d.hw, (p.change t)⁻¹.val *ᵥ d.w, size, ?_, h⟩
  have read := p.register_reading G₀ M arrows j
  rw [hj, p.column d hu hs] at read
  exact read

end FrameOrigin
end SeedLines
end
end SectionConjecture.LogBound.TraceCharts

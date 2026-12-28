import SectionConjecture.LogBound.TraceCharts.SeedAtoms
import SectionConjecture.LogBound.TraceCharts.SampledTable

/-!
# The moving table of an issued letter on the joint graph of the seeds

Trmean 190–205 and 217–250. This is the per-seed form of
`BlockModel.sampledTable`. The moving table of a seed is formed directly
from the marked lift on the line of that seed. Each row is a named vertex
of the seed together with a change of frame at the level of the seed. Its
series is the homomorphism in the actual sampled route. The root order
`e₀` and its divisibility `he₀` are explicit.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open Filter Topology Metric Polynomial InternalSheets MovingGates
open PriceRows RowLaws FullRows SignedSamples
open Schanuel.ThermalPrice Groups FourierGates Arith
open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors LegendreBlock
open SampleDisc VolumeComparison Puiseux
open scoped TensorProduct Classical

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {σ : k →+* ℂ} {O : OriginChart G}
  {s : V.family.Normalized O} {ι : Type} {z : ι → O.R}

namespace SeedLines

open Arith LocalSplitting Specialize EndpointBase Receiver
open OperandSheets HSlots
open CompositeHeights (Airy)

variable {S : Type} {J I H : S → Type} {D : ∀ t, B.Paths (J t) (I t) (H t)}
  {C : (Centre.Paths.jointPaths D).OnCover s z σ} (a : SeedLines C)
  (F : ∀ t, SeedFrames (a.line t).cage.W) (levels : S → ℕ)
  [Fintype S] [DecidableEq S] [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
  (e₀ : ℕ+) (he₀ : ∀ i, Nat.card (GL (F i).I (ZMod (2 ^ levels i))) ∣ e₀.val)
  {b₀ N₀ d₀ : ℕ} {Port : Type}
  (u : AtOrder.joint a F levels e₀ he₀ →+* qbar) (h₀ : 1 ≤ b₀)
  {k₁ A₁ X₁ I₁ : Type} [Field k₁] [CommRing A₁] [Algebra (MvPolynomial X₁ k₁) A₁]
  [Fintype I₁] {p₁ : A₁ →+* qbar}
  {η : X₁ → Option I₁} (L₁ : Receiver.Lift k₁ p₁ η) (π : C.P.Cover B.ring →+* A₁)
  {J₁ : Type} [Fintype J₁] {E₁ : IntermediateField ℚ qbar} {d₁ : Axes J₁}
  (u₁ : Axes.Inputs d₁ E₁ I₁)
  [Algebra.Etale (MvPolynomial X₁ k₁) A₁]
  {e : J₁ → ℕ+} {B₁ : Airy qbar} {n₁ : ℕ} {T₁ : Option Nat.Primes → Finset J₁}

section Seed

variable (i : S) (hi : b₀ ≤ levels i)

set_option quotPrecheck false in
local notation "U₀" => (a.line i).seedCoords (F i) b₀
set_option quotPrecheck false in
local notation "M₀" => (a.line i).seedMarked (he₀ i) h₀ hi
  ((AtOrder.base a F levels e₀ he₀ u).comp (a.coverBase i))
set_option quotPrecheck false in
local notation "X₀" => (a.line i).spread ((F i).level b₀)
set_option quotPrecheck false in
local notation "s₁" => u₁.plug (L₁.increments U₀ (π.comp (a.coverBase i)))
set_option quotPrecheck false in
local notation "single₀" v => a.sampledRoute F levels e₀ he₀ u i h₀ hi
  (l := 0) (fun _ => Prod.fst v) (fun _ => Prod.snd v) (fun _ => Equiv.refl Unit)

/-- Build the whole table of one seed before any path, label type,
position or degree is selected. The field inclusions will only be used
on the visited rows. -/
def sampledTable {w : Ink (U₀).Var}
    (hl : ∀ {l : ℕ} {Y₀ : Type} (j : Fin (l + 1) → J i) (sh : Fin (l + 1) → Equiv.Perm Y₀)
      (γ : ((X₀).route j sh).Markings M₀ U₀), Lit w ((X₀).route j sh) γ)
    (fit : (s₁).Fits (rootOrders M₀ U₀) e none w
      ((s₁).after I₁ w (L₁.feasible U₀ (π.comp (a.coverBase i))).lowest B₁ n₁ T₁))
    (hT : ∀ p, T₁ p ⊆ d₁.free) : MovingTable J₁ := by
  have z := u₁.plug_zero (L₁.increments U₀ (π.comp (a.coverBase i))) w
    (L₁.feasible U₀ (π.comp (a.coverBase i))).lowest B₁ n₁ T₁ hT
  exact {
    S := (a.line i).M.D.bottom (a.line i).M.line (a.line i).M.cusp ((F i).level b₀)
    M := M₀
    W := U₀
    V := J i × GL (F i).I (ZMod (2 ^ levels i))
    γ := fun v => ((single₀ v) 0).1
    w := w
    lit := fun v _ => hl (l := 0) (fun _ => v.1) (fun _ => Equiv.refl Unit) (single₀ v) 0
    s := s₁
    e := e
    w' := (s₁).after I₁ w (L₁.feasible U₀ (π.comp (a.coverBase i))).lowest B₁ n₁ T₁
    fits := fit
    T := T₁
    zero := z.1
    kept := z.2 }

end Seed

namespace SheetLeaf

variable {a F levels e₀ he₀} (x : a.SheetLeaf F levels b₀ N₀ d₀ Port)

set_option quotPrecheck false in
local notation "U₀" => (a.line x.moving.i).seedCoords (F x.moving.i) b₀
set_option quotPrecheck false in
local notation "s₁" => u₁.plug (L₁.increments U₀ (π.comp (a.coverBase x.moving.i)))

variable {w : Ink ((a.line x.moving.i).seedCoords (F x.moving.i) b₀).Var}
  (hl : x.LitAt e₀ he₀ u h₀ w)
  (fit : x.Fitted e₀ he₀ u h₀ L₁ π u₁ w e B₁ n₁ T₁)
  (hT : ∀ p, T₁ p ⊆ d₁.free)

set_option quotPrecheck false in
local notation "tbl" =>
  a.sampledTable F levels e₀ he₀ u h₀ L₁ π u₁ x.moving.i x.moving.hi hl fit hT

omit [Fintype S] [DecidableEq S] [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)] in
/-- Read a walk in the precomputed alphabet. -/
def walk : Fin (x.moving.l + 1) → J x.moving.i × GL (F x.moving.i).I
    (ZMod (2 ^ levels x.moving.i)) :=
  fun j => (x.moving.pr j, x.moving.g (x.moving.pr j))

/-- Store this issued letter at the price already selected for its walk. -/
theorem table_stored (r : ℕ) (hm : x.moving.m = r * x.moving.d)
    {F' : Type} [Field F'] [NumberField F'] (φ : F' →+* qbar)
    (hc : x.InField e₀ he₀ u h₀ L₁ π u₁ (Set.range φ)) :
    Stored φ (((tbl).price x.walk r).budget φ e d₁.cusp x.moving.l r x.moving.d)
      (x.formal e₀ he₀ u h₀ L₁ π u₁ hl) := by
  unfold formal
  rw [hm]
  exact (tbl).stored x.walk r x.moving.act x.moving.shear x.moving.d φ hc.1 hc.2

/-- The exact substituted slope and the designated zero coordinates are retained. -/
theorem table_ink (r : ℕ) :
    ((tbl).price x.walk r).zeros = T₁ ∧
    ((tbl).price x.walk r).ink = (s₁).after I₁ w
      (L₁.feasible U₀ (π.comp (a.coverBase x.moving.i))).lowest B₁ n₁ T₁ :=
  ⟨(tbl).zeros x.walk r, (tbl).ink x.walk r⟩

end SheetLeaf

end SeedLines
end SectionConjecture.LogBound.TraceCharts

import SectionConjecture.LogBound.TraceCharts.SeedRoute
import SectionConjecture.LogBound.TraceCharts.SeedLists
import SectionConjecture.LogBound.TraceCharts.LetterFares

/-!
# Moving atoms and sheet leaves on the joint graph of the seeds

Trmean 217–250 and trmark 189–219. This is the per-seed form of
`MovingAtom` and `SheetLeaf`. An atom uses one seed. It walks only
through the named vertices of that seed, at the level of that seed,
and it is read on the seed's own punctured line. The representation,
the shears, the jet orders and the port set may vary from one atom
to the next. The seed, its level and the joint root order `e₀` are
named explicitly in every statement; `he₀` is the divisibility of
`e₀` by the group order at each seed level.

Here are also the algebraic parts of `SheetRay`, `LetterPrice`,
`MovingLeaf` and `LetterFares` in this form: the formal moving gate of
a leaf, its field of coefficients, the moving letter of a leaf and
the storage of the moving gate before any observation. The complex
reading of an atom and its ray estimates belong to the gates on the
joint graph and are not restated here.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open Filter Topology Metric Polynomial InternalSheets MovingGates
open PriceRows FullRows Schanuel.Presentation
open Schanuel.ThermalPrice Groups FourierGates Arith
open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors LegendreBlock
open SampleDisc VolumeComparison Puiseux OperandSheets
open scoped TensorProduct Classical

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {σ : k →+* ℂ} {O : OriginChart G}
  {s : V.family.Normalized O} {ι : Type} {z : ι → O.R}

namespace SeedLines

variable {S : Type} {J I H : S → Type} {D : ∀ t, B.Paths (J t) (I t) (H t)}
  {C : (Centre.Paths.jointPaths D).OnCover s z σ} (a : SeedLines C)
  (F : ∀ t, SeedFrames (a.line t).cage.W) (levels : S → ℕ)

/-- The data of one complex moving gate on the joint graph. They
determine its port set before any displacement or choice of Fourier
arguments. -/
structure MovingAtom (b₀ : ℕ) where
  /-- The seed used by this atom. -/
  i : S
  /-- The level of the seed lies above the bottom. -/
  hi : b₀ ≤ levels i
  /-- A reference centre on the line of the seed. -/
  v : (a.line i).M.D.R →+* qbar
  /-- Number of steps in the route. -/
  l : ℕ
  /-- The successive named vertices of the seed, including both endpoints. -/
  pr : Fin (l + 1) → J i
  /-- Change of marking attached to each vertex. -/
  g : J i → GL (F i).I (ZMod (2 ^ levels i))
  /-- Fallback for continuation, unused at the actual samples. -/
  q₀ : (SeedLine.seedLevel (a.line i) (F i) (levels i)).A →+* ℂ
  /-- The finite set of string labels. -/
  Y₀ : Type
  [fintypeLabels : Fintype Y₀]
  [decLabels : DecidableEq Y₀]
  /-- Transport on the string labels. -/
  act : GL (F i).I (ZMod (2 ^ levels i)) → Equiv.Perm Y₀
  /-- Moving order. -/
  d : ℕ
  /-- Auxiliary order for the polynomial expansion. -/
  m : ℕ
  /-- The intermediate permutations of the labels. -/
  shear : Fin (l + 1) → Equiv.Perm Y₀

namespace MovingAtom

attribute [instance] fintypeLabels decLabels

variable {a F levels} {b₀ : ℕ} (x : a.MovingAtom F levels b₀)

/-- Ports of the atom in both the formal and the complex gates. -/
abbrev Port := x.Y₀ × Bool × Fin x.d

end MovingAtom

/-- Fixed data of one atom across the two physical observations. -/
structure SheetLeaf (b₀ N₀ d₀ : ℕ) (Port : Type) where
  /-- The gate on the joint graph. -/
  moving : a.MovingAtom F levels b₀
  /-- The ports of the stationary seed. -/
  XS : Type
  [fintypeXS : Fintype XS]
  [decXS : DecidableEq XS]
  /-- The one-variable Tate seed. -/
  seed : Air Unit qbar XS
  /-- Spectator registers. -/
  rest : Type
  [fintypeRest : Fintype rest]
  [decRest : DecidableEq rest]
  /-- The identification with the physical ports. -/
  eM : Pump.Hub N₀ d₀ (moving.Port × XS) × rest ≃ Port
  /-- The permutation on the physical ports. -/
  perm : Equiv.Perm Port

namespace SheetLeaf

attribute [instance] fintypeXS decXS fintypeRest decRest

variable {a F levels} {b₀ N₀ d₀ : ℕ} {Port : Type}

/-- Supply the formal moving series and the renamings in one row.
The size of the two gates is fixed by the sheet leaf. -/
def point (x : a.SheetLeaf F levels b₀ N₀ d₀ Port) {U₀ V₀ : Type} [Fintype U₀]
    (ψ : U₀ ↪ V₀) (ψ' : Unit ↪ V₀) (g : Air U₀ qbar x.moving.Port) :
    PointLeaf N₀ d₀ V₀ Port where
  I := U₀
  I' := Unit
  XM := x.moving.Port
  XS := x.XS
  A := x.rest
  ψM := ψ
  ψS := ψ'
  gM := g
  gS := x.seed
  eM := x.eM
  τ := x.perm

/-- Changing row variables in a point leaf agrees with constructing
the point leaf directly for that row. -/
theorem point_inVariables (x : a.SheetLeaf F levels b₀ N₀ d₀ Port)
    {U₀ V₀ U₁ V₁ : Type} [Fintype U₀] [Fintype U₁]
    (ψ : U₀ ↪ V₀) (ψ' : Unit ↪ V₀) (g : Air U₀ qbar x.moving.Port)
    (δ : U₁ ↪ V₁) (δ' : Unit ↪ V₁) (h : Air U₁ qbar x.moving.Port) :
    (x.point ψ ψ' g).inVariables δ δ' h x.seed = x.point δ δ' h := rfl

/-- The window template with a fixed Tate seed. The seed sits at the
reference centre of the moving atom and is the same for all lifts of
both expansions. -/
abbrev ofSeed (atom : a.MovingAtom F levels b₀) {S₁ : Bottom} {M : MarkedChart S₁}
    {W : Coords S₁} (v : MovingLeaf.Seed M W) (rest : Type) [Fintype rest] [DecidableEq rest]
    (eM : Pump.Hub N₀ d₀ (atom.Port × v.PortSet) × rest ≃ Port) (perm : Equiv.Perm Port) :
    a.SheetLeaf F levels b₀ N₀ d₀ Port where
  moving := atom
  XS := v.PortSet
  seed := v.series
  rest := rest
  eM := eM
  perm := perm

variable [Fintype S] [DecidableEq S] [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
  (e₀ : ℕ+) (he₀ : ∀ i, Nat.card (GL (F i).I (ZMod (2 ^ levels i))) ∣ e₀.val)
  (x : a.SheetLeaf F levels b₀ N₀ d₀ Port) (u : AtOrder.joint a F levels e₀ he₀ →+* qbar)
  (h₀ : 1 ≤ b₀)

set_option quotPrecheck false in
local notation "U₀" => (a.line x.moving.i).seedCoords (F x.moving.i) b₀
set_option quotPrecheck false in
local notation "M₀" => (a.line x.moving.i).seedMarked (he₀ x.moving.i) h₀ x.moving.hi
  ((AtOrder.base a F levels e₀ he₀ u).comp (a.coverBase x.moving.i))
set_option quotPrecheck false in
local notation "X₀" => (a.line x.moving.i).spread ((F x.moving.i).level b₀)
set_option quotPrecheck false in
local notation "marks" => a.sampledRoute F levels e₀ he₀ u x.moving.i h₀ x.moving.hi
  x.moving.pr x.moving.g x.moving.shear

/-- One ink prices all the markings of routes through the seed of this
leaf over the given joint point. -/
abbrev LitAt (ink : Ink (U₀).Var) : Prop :=
  ∀ {l : ℕ} {Z : Type} (j : Fin (l + 1) → J x.moving.i) (shear : Fin (l + 1) → Equiv.Perm Z)
    (γ : ((X₀).route j shear).Markings M₀ U₀), Lit ink ((X₀).route j shear) γ

open Arith LocalSplitting Specialize EndpointBase Receiver

section Formal

variable {k₁ A₁ X₁ I₁ : Type} [CommRing k₁] [CommRing A₁] [Algebra (MvPolynomial X₁ k₁) A₁]
  [Fintype I₁] {p₁ : A₁ →+* qbar}
  {η : X₁ → Option I₁} (L₁ : Receiver.Lift k₁ p₁ η) (π : C.P.Cover B.ring →+* A₁)
  {J₁ : Type} [Fintype J₁] {E₁ : IntermediateField ℚ qbar} {d₁ : Axes J₁}
  (u₁ : Axes.Inputs d₁ E₁ I₁)

set_option quotPrecheck false in
local notation "s₁" => u₁.plug (L₁.increments U₀ (π.comp (a.coverBase x.moving.i)))

/-- Substitute the receiver increments into the actual marked route of this leaf. -/
def formal {ink : Ink ((a.line x.moving.i).seedCoords (F x.moving.i) b₀).Var}
    (hlit : x.LitAt e₀ he₀ u h₀ ink) : Air J₁ qbar x.moving.Port :=
  let hkeep : none ∉ (s₁).moved := fun h => ((Axes.mem_moved U₀ _).mp h).1 rfl
  gate (M := M₀) HahnSeries.C x.moving.act x.moving.d x.moving.m x.moving.shear fun j =>
    substMarking s₁ ((marks) j).1
      (fun f => (hlit x.moving.pr x.moving.shear marks j).2.rooted s₁ hkeep f)

/-- Coefficients needed to store this letter. Neither the complex embedding
nor a choice of analytic price enters the condition. -/
def InField (V : Set qbar) : Prop :=
  (∀ i y j, (((marks) i).1 y).coeff j ∈ V) ∧
    ∀ j ∈ (s₁).moved, ∀ a, ((s₁).U j).coeff a ∈ V

/-- One number field suffices for the entire marked route and substitution. -/
theorem exists_field [Algebra.Etale (MvPolynomial X₁ k₁) A₁] [FiniteDimensional ℚ E₁] :
    ∃ V : IntermediateField ℚ qbar, FiniteDimensional ℚ V ∧
      x.InField e₀ he₀ u h₀ L₁ π u₁ V := by
  obtain ⟨V, hV, hγ, hU⟩ := L₁.formal_field U₀ (π.comp (a.coverBase x.moving.i)) u₁ M₀
    ((X₀).route x.moving.pr x.moving.shear)
  exact ⟨V, hV, hγ marks, hU⟩

end Formal

omit [Fintype S] [DecidableEq S] [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)] in
/-- Incorporate the preparation on the right, keeping the moving atom,
the seed and the spectator registers. -/
def prepare (σ : Equiv.Perm Port) : a.SheetLeaf F levels b₀ N₀ d₀ Port :=
  { x with eM := x.eM.trans σ.symm, perm := x.perm * σ }

section Fares

open HSlots
open CompositeHeights (Airy)

variable {k₁ A₁ X₁ I₁ : Type} [Field k₁] [CommRing A₁] [Algebra (MvPolynomial X₁ k₁) A₁]
  [Fintype I₁] {p₁ : A₁ →+* qbar}
  {η : X₁ → Option I₁} (L₁ : Receiver.Lift k₁ p₁ η) (π : C.P.Cover B.ring →+* A₁)
  {J₁ : Type} [Fintype J₁] {E₁ : IntermediateField ℚ qbar} {d₁ : Axes J₁}
  (u₁ : Axes.Inputs d₁ E₁ I₁) [Algebra.Etale (MvPolynomial X₁ k₁) A₁]

set_option quotPrecheck false in
local notation "s₁" => u₁.plug (L₁.increments U₀ (π.comp (a.coverBase x.moving.i)))

/-- The algebraic price condition. No condition on a complex embedding. -/
def Fitted (w : Ink (U₀).Var) (e : J₁ → ℕ+) (B₁ : Airy qbar)
    (n₁ : ℕ) (T₁ : Option Nat.Primes → Finset J₁) : Prop :=
  (s₁).Fits (rootOrders M₀ U₀) e none w
    ((s₁).after I₁ w (L₁.feasible U₀ (π.comp (a.coverBase x.moving.i))).lowest B₁ n₁ T₁)

/-- The same substituted chart stores the moving series before any complex
embedding is selected. Keep its exact slope and the reserved zero set. -/
theorem moving_fare {w : Ink (U₀).Var} (hl : x.LitAt e₀ he₀ u h₀ w)
    {e : J₁ → ℕ+} {B₁ : Airy qbar} {n₁ : ℕ} {T₁ : Option Nat.Primes → Finset J₁}
    (fit : x.Fitted e₀ he₀ u h₀ L₁ π u₁ w e B₁ n₁ T₁)
    (hT : ∀ p, T₁ p ⊆ d₁.free) (r : ℕ) (hm : x.moving.m = r * x.moving.d) :
    ∃ m : CuspFare J₁, m.zeros = T₁ ∧
      m.ink = (s₁).after I₁ w
        (L₁.feasible U₀ (π.comp (a.coverBase x.moving.i))).lowest B₁ n₁ T₁ ∧
      ∀ {F' : Type} [Field F'] [NumberField F'] (φ : F' →+* qbar),
        x.InField e₀ he₀ u h₀ L₁ π u₁ (Set.range φ) →
        Stored φ (m.budget φ e d₁.cusp x.moving.l r x.moving.d)
          (x.formal e₀ he₀ u h₀ L₁ π u₁ hl) := by
  let v := (L₁.feasible U₀ (π.comp (a.coverBase x.moving.i))).lowest
  have z := u₁.plug_zero (L₁.increments U₀ (π.comp (a.coverBase x.moving.i))) w v B₁ n₁ T₁ hT
  obtain ⟨f, store⟩ := stored_gate_subst_zero_allLabels
    (hl x.moving.pr x.moving.shear marks) fit r T₁ z.1 z.2
  let m : CuspFare J₁ := ⟨(s₁).after I₁ w v B₁ n₁ T₁, f, T₁⟩
  refine ⟨m, rfl, rfl, fun {F'} _ _ φ hc => ?_⟩
  unfold formal
  rw [hm]
  exact store x.moving.act x.moving.shear x.moving.d φ hc.1 hc.2 _
    f.2.envelope.choose_spec.1 f.2.envelope.choose_spec.2.1 f.2.envelope.choose_spec.2.2

end Fares

end SheetLeaf

section Letter

open Arith LocalSplitting Specialize EndpointBase Receiver

variable [Fintype S] [DecidableEq S] [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
  (e₀ : ℕ+) (he₀ : ∀ i, Nat.card (GL (F i).I (ZMod (2 ^ levels i))) ∣ e₀.val)
  {b₀ N₀ d₀ : ℕ} {Port : Type} (atom : a.MovingAtom F levels b₀) (h₀ : 1 ≤ b₀)
  (v : MovingLeaf.Seed ((a.line atom.i).seedMarked (he₀ atom.i) h₀ atom.hi atom.v)
    ((a.line atom.i).seedCoords (F atom.i) b₀))
  (rest : Type) [Fintype rest] [DecidableEq rest]
  (eM : Pump.Hub N₀ d₀ (atom.Port × v.PortSet) × rest ≃ Port)
  (perm : Equiv.Perm Port) (u : AtOrder.joint a F levels e₀ he₀ →+* qbar)
  {k₁ A₁ X₁ I₁ : Type} [CommRing k₁] [CommRing A₁] [Algebra (MvPolynomial X₁ k₁) A₁]
  [Fintype I₁] {p₁ : A₁ →+* qbar}
  {η : X₁ → Option I₁} (L₁ : Receiver.Lift k₁ p₁ η) (π : C.P.Cover B.ring →+* A₁)
  {J₁ : Type} [Fintype J₁] {E₁ : IntermediateField ℚ qbar} {d₁ : Axes J₁}
  (u₁ : Axes.Inputs d₁ E₁ I₁)
  {ink : Ink ((a.line atom.i).seedCoords (F atom.i) b₀).Var}
  (hlit : (SheetLeaf.ofSeed atom v rest eM perm).LitAt e₀ he₀ u h₀ ink)
  {Vars : Type} (ψ : J₁ ↪ Vars) (ψ' : Unit ↪ Vars)

set_option quotPrecheck false in
local notation "U₀" => (a.line atom.i).seedCoords (F atom.i) b₀
set_option quotPrecheck false in
local notation "s₁" => u₁.plug (L₁.increments U₀ (π.comp (a.coverBase atom.i)))
set_option quotPrecheck false in
local notation "marks" => a.sampledRoute F levels e₀ he₀ u atom.i h₀ atom.hi
  atom.pr atom.g atom.shear

/-- The moving letter of a leaf: use the sampled markings of this lift for
the moving gate. The torsor and frame do not depend on the centre, so the
seed stays fixed. -/
def letter : MovingLeaf N₀ d₀ Vars Port := by
  have hkeep : none ∉ (s₁).moved := fun h => ((Axes.mem_moved U₀ _).mp h).1 rfl
  refine v.attach s₁ atom.act atom.d atom.m atom.shear (fun j => ((marks) j).1) ?_
    ψ ψ' rest eM perm
  intro j y
  exact (hlit atom.pr atom.shear marks j).2.rooted s₁ hkeep y

/-- The same letter works for every admissible price witness at the observation. -/
theorem letter_leaf {ink' : Ink ((a.line atom.i).seedCoords (F atom.i) b₀).Var}
    (hlit' : (SheetLeaf.ofSeed atom v rest eM perm).LitAt e₀ he₀ u h₀ ink') :
    (a.letter F levels e₀ he₀ atom h₀ v rest eM perm u L₁ π u₁ hlit ψ ψ').leaf =
      (SheetLeaf.ofSeed atom v rest eM perm).point ψ ψ'
        ((SheetLeaf.ofSeed atom v rest eM perm).formal e₀ he₀ u h₀ L₁ π u₁ hlit') := rfl

end Letter

end SeedLines
end SectionConjecture.LogBound.TraceCharts

import SectionConjecture.LogBound.FullRows.Uniform
import SectionConjecture.LogBound.InternalSheets.GateEndpoints
import SectionConjecture.LogBound.MarkedCatalogue.Prescribed
import SectionConjecture.LogBound.MovingGates.VertexField

/-!
# Marked rows with explicit point gates

Proposition L22.1, item (W1) of the addendum, and `trchoice.tex` §23.1 items 1–4 (l.22–28: "All
coefficients including the roots used in their expansions lie in a number field fixed at `k`").
For the H comparison the rows `GateBlock.rows` of `SignedSamples.fibre_of_gates` are given with
explicit point gates. The point gate of an atom `c` is, over `qbar`, the leaf gate of a sampled
operator (`FullRows.leafGate`, `FullRows.sampledOp`):
`leafGate js jc n d ι h eM τ (sampledOp ψM ψS gM gS)`, with the moving gate `gM` and the Tate seed
gate `gS`. Over the number field `K` of the row it is the descended gate `downU ι` of that.

* `PointLeaf`: the data of the point gate of one atom (the moving gate and the seed gate with their
  variables and ports, the ports of the modem and the template permutation); `PointLeaf.gate`, the
  point gate over `qbar`; `PointLeaf.point`, the point gate over `K`.
* `PointLeaf.stored_gate`: the point gate is stored over `K` (`FullRows.Stored`: the gate and its
  inverse are defined over `K`, `OnM`, and the descended gate carries the budget) as soon as the
  moving and the seed gate are, for the merged renamed budgets. Then `upU_point` gives the point
  gate back over `qbar`, the shape `TraceCharts.evalM_point` (#2819) takes, and `carries_point` is
  the field `point` of `RowData.AtMesh`.
* `RowData.ofLeaves`, `InternalSheets.SheetRow.ofLeaves`: the marked row with these point gates.
  The other data (operands, preparations, last gates, present and future ports, flags, fills) are
  those of the row and do not depend on the base point; only the markings move.
* `PointLeaf.moving`: the point leaf of H, with the moving gate of the substituted markings along a
  route and the Tate seed gate; `PointLeaf.stored_moving`, `PointLeaf.upU_moving_point`.
* `exists_field_points`: **one number field.** For finitely many routes and substitutions there is
  one number field containing the coefficients of all markings along the routes
  (`MovingGates.exists_field_route`), of all the series of the substitutions and a primitive `d`-th
  root of unity. The substituted markings (`coeff_substMarking_mem`) and the re-marked ones
  (`coeff_push_mem`, one deck element per vertex at a receiver) keep their coefficients in it. This
  is the hypothesis on the coefficients in `MovingGates.stored_gate_subst_zero_uniform` and
  `FullRows.stored_seed_uniform` (`mem_range_algebraMap`), so the actual moving and seed gates, and
  with them the point gates (`PointLeaf.stored_gate`), are stored over it. It is a number field
  (`numberField_of_finiteDimensional`) with the root of unity of the Fourier conjugation
  (`isPrimitiveRoot_mk`).
* `stored_sup`: finitely many point gates, stored for their own budgets, are stored for their
  supremum, the one budget `GateBlock.s` of a block.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.FullRows

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Puiseux Groups
open HodgeBounds FourierGates MarkedSystems MarkedCharts MovingGates TateSeeds
open Schanuel.Presentation

/-! ### The point gate of one atom -/

/-- **The data of the point gate of one atom**, on the ports `P` of the modem, in the common
variables `L`, with `n` samples and `d` cusp branches (addendum, item (W1)): the moving gate `gM`
in the variables `I` on the ports `XM`, the seed gate `gS` in the variables `I'` on the ports `XS`,
their renamings `ψM`, `ψS` into the common variables, the spectator registers `A`, the
identification `eM` of the Fourier hub with the remaining registers with the ports of the modem,
and the template permutation `τ`. -/
structure PointLeaf (n d : ℕ) (L P : Type) where
  /-- The variables of the moving gate. -/
  I : Type
  [fintypeI : Fintype I]
  /-- The variables of the seed gate. -/
  I' : Type
  [fintypeI' : Fintype I']
  /-- The ports of the moving gate. -/
  XM : Type
  [fintypeXM : Fintype XM]
  [decXM : DecidableEq XM]
  /-- The ports of the seed gate. -/
  XS : Type
  [fintypeXS : Fintype XS]
  [decXS : DecidableEq XS]
  /-- The spectator registers. -/
  A : Type
  [fintypeA : Fintype A]
  [decA : DecidableEq A]
  /-- The variables of the moving gate among the common variables. -/
  ψM : I ↪ L
  /-- The variables of the seed gate among the common variables. -/
  ψS : I' ↪ L
  /-- The moving gate. -/
  gM : Air I qbar XM
  /-- The seed gate. -/
  gS : Air I' qbar XS
  /-- The ports of the modem. -/
  eM : Pump.Hub n d (XM × XS) × A ≃ P
  /-- The template permutation. -/
  τ : Equiv.Perm P

namespace PointLeaf

attribute [instance] fintypeI fintypeI' fintypeXM decXM fintypeXS decXS fintypeA decA

variable {L K P : Type} [Fintype L] [Field K] [NumberField K] [Fintype P] [DecidableEq P]
  (js jc : L) (n d : ℕ) [NeZero n] [NeZero d] (ι : K →+* qbar) {ζ : K} (h : IsPrimitiveRoot ζ d)
  (x : PointLeaf n d L P)

/-- **The point gate over `qbar`**: the leaf gate of the sampled operator of the moving and the
seed gate. -/
def gate : Air L qbar P :=
  leafGate js jc n d ι h x.eM x.τ (sampledOp x.ψM x.ψS x.gM x.gS)

/-- **The point gate over `K`**: the descended point gate. -/
def point : Air L K P :=
  downU ι (x.gate js jc n d ι h)

omit [Fintype L] [NumberField K] in
theorem gate_def :
    x.gate js jc n d ι h = leafGate js jc n d ι h x.eM x.τ (sampledOp x.ψM x.ψS x.gM x.gS) :=
  rfl

omit [Fintype L] [NumberField K] in
theorem point_def : x.point js jc n d ι h = downU ι (x.gate js jc n d ι h) :=
  rfl

variable {js jc n d ι h x}

/-- **The point gate is stored** for the merged renamed budgets of the moving and the seed gate,
if the root orders agree. -/
theorem stored_gate {dM : x.I → ℕ+} {dS : x.I' → ℕ+} {e : L → ℕ+} {sM : GrowthBudget K dM}
    {sS : GrowthBudget K dS} (heM : e ∘ x.ψM = dM) (heS : e ∘ x.ψS = dS)
    (hM : Stored ι sM x.gM) (hS : Stored ι sS x.gS) :
    Stored ι ((sM.rename x.ψM e).merge (sS.rename x.ψS e)) (x.gate js jc n d ι h) :=
  stored_leafGate js jc n d ι h (stored_sampledOp heM heS hM hS) x.eM x.τ

variable {e : L → ℕ+} {s : GrowthBudget K e}

/-- The point gate over `K` gives back the point gate over `qbar`. -/
theorem upU_point (hs : Stored ι s (x.gate js jc n d ι h)) :
    upU ι (x.point js jc n d ι h) =
      leafGate js jc n d ι h x.eM x.τ (sampledOp x.ψM x.ψS x.gM x.gS) :=
  hs.upU_downU

/-- The point gate over `K` carries the budget. -/
theorem carries_point (hs : Stored ι s (x.gate js jc n d ι h)) :
    s.Carries (x.point js jc n d ι h) :=
  hs.carries

/-- The coefficients of the point gate lie in `K`. -/
theorem onM_gate (hs : Stored ι s (x.gate js jc n d ι h)) : OnM ι (x.gate js jc n d ι h).val :=
  hs.on

/-- The coefficients of the inverse point gate lie in `K`. -/
theorem onM_gate_inv (hs : Stored ι s (x.gate js jc n d ι h)) :
    OnM ι ((x.gate js jc n d ι h)⁻¹).val :=
  hs.on_inv

end PointLeaf

/-! ### The rows -/

open Schanuel Schanuel.Pairing
open scoped Classical

variable {L K : Type} [Fintype L] [Field K] [NumberField K]
  (js jc : L) (n d : ℕ) [NeZero n] [NeZero d] (ι : K →+* qbar) {ζ : K} (h : IsPrimitiveRoot ζ d)

/-- **The marked full row with explicit point gates**: the point gate of the atom `c` is
`(leaf c).point`, the other data are given. -/
def RowData.ofLeaves (M : PortLayout) (I J : Type) (u v : Term (Atom I J))
    (leaf : I → PointLeaf n d L M.port) (τ : J → Equiv.Perm M.port) (L₁ L₂ : (Block M L K)ˣ)
    (present future : Set M.port) (Y : Finset ℝ) (hY : Y.Nonempty) (C₁ C₂ : ℝ) : RowData L K :=
  ⟨M, I, J, u, v, fun c => (leaf c).point js jc n d ι h, τ, L₁, L₂, present, future, Y, hY, C₁,
    C₂⟩

omit [Fintype L] [NumberField K] in
theorem RowData.ofLeaves_point (M : PortLayout) (I J : Type) (u v : Term (Atom I J))
    (leaf : I → PointLeaf n d L M.port) (τ : J → Equiv.Perm M.port) (L₁ L₂ : (Block M L K)ˣ)
    (present future : Set M.port) (Y : Finset ℝ) (hY : Y.Nonempty) (C₁ C₂ : ℝ) (c : I) :
    (RowData.ofLeaves js jc n d ι h M I J u v leaf τ L₁ L₂ present future Y hY C₁ C₂).point c =
      (leaf c).point js jc n d ι h :=
  rfl

/-- The points of the row are stored if the point gates of its atoms are: they carry the
budget, as the field `point` of `RowData.AtMesh` asks. -/
theorem RowData.carries_ofLeaves {e : L → ℕ+} {s : GrowthBudget K e} (M : PortLayout) (I J : Type)
    (u v : Term (Atom I J)) (leaf : I → PointLeaf n d L M.port) (τ : J → Equiv.Perm M.port)
    (L₁ L₂ : (Block M L K)ˣ) (present future : Set M.port) (Y : Finset ℝ) (hY : Y.Nonempty)
    (C₁ C₂ : ℝ) (hs : ∀ c, Stored ι s ((leaf c).gate js jc n d ι h)) (c : I) :
    s.Carries
      ((RowData.ofLeaves js jc n d ι h M I J u v leaf τ L₁ L₂ present future Y hY C₁ C₂).point c) :=
  (hs c).carries

end

end SectionConjecture.LogBound.FullRows

namespace SectionConjecture.LogBound.InternalSheets.SheetRow

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Puiseux FullRows
open Schanuel Schanuel.Presentation Schanuel.Pairing
open scoped Classical

variable {X : Type} [Fintype X] [DecidableEq X] {B : Scored.Bank X} {I J : Type}
  {L K : Type} [Fintype L] [Field K] [NumberField K]
  (js jc : L) (n d : ℕ) [NeZero n] [NeZero d] (ι : K →+* qbar) {ζ : K} (h : IsPrimitiveRoot ζ d)

/-- **The row on the bank `B` with explicit point gates**: the point gate of the atom `c` is
`(leaf c).point`, the preparations, last gates, present and future ports and fills are given. -/
def ofLeaves (u v : Term (Atom I J)) (leaf : I → PointLeaf n d L B.W.gen.portLayout.port)
    (perm : J → Equiv.Perm B.W.gen.portLayout.port)
    (first second : (Block B.W.gen.portLayout L K)ˣ) (present future : Set B.W.gen.portLayout.port)
    (hY : B.sites.Nonempty) (C₁ C₂ : ℝ) : SheetRow B u v L K where
  point c := (leaf c).point js jc n d ι h
  perm := perm
  first := first
  second := second
  present := present
  future := future
  hY := hY
  C₁ := C₁
  C₂ := C₂

omit [DecidableEq X] in
/-- Its marked row is `RowData.ofLeaves`. -/
theorem data_ofLeaves (u v : Term (Atom I J)) (leaf : I → PointLeaf n d L B.W.gen.portLayout.port)
    (perm : J → Equiv.Perm B.W.gen.portLayout.port)
    (first second : (Block B.W.gen.portLayout L K)ˣ) (present future : Set B.W.gen.portLayout.port)
    (hY : B.sites.Nonempty) (C₁ C₂ : ℝ) :
    (ofLeaves js jc n d ι h u v leaf perm first second present future hY C₁ C₂).data =
      RowData.ofLeaves js jc n d ι h B.W.gen.portLayout I J u v leaf perm first second present
        future B.sites hY C₁ C₂ :=
  rfl

omit [DecidableEq X] in
/-- The point gate of an atom of the row, over `qbar`: the leaf gate of its sampled operator. -/
theorem upU_ofLeaves_point {e : L → ℕ+} {s : GrowthBudget K e} (u v : Term (Atom I J))
    (leaf : I → PointLeaf n d L B.W.gen.portLayout.port)
    (perm : J → Equiv.Perm B.W.gen.portLayout.port)
    (first second : (Block B.W.gen.portLayout L K)ˣ) (present future : Set B.W.gen.portLayout.port)
    (hY : B.sites.Nonempty) (C₁ C₂ : ℝ) (c : I) (hs : Stored ι s ((leaf c).gate js jc n d ι h)) :
    upU ι ((ofLeaves js jc n d ι h u v leaf perm first second present future hY C₁ C₂).point c) =
      leafGate js jc n d ι h (leaf c).eM (leaf c).τ
        (sampledOp (leaf c).ψM (leaf c).ψS (leaf c).gM (leaf c).gS) :=
  PointLeaf.upU_point hs

end

end SectionConjecture.LogBound.InternalSheets.SheetRow

namespace SectionConjecture.LogBound.FullRows

noncomputable section

open OAI.NumberTheory.Transcendence VolumeComparison PeriodBounds Puiseux Groups
open HodgeBounds FourierGates MarkedSystems MarkedCharts MovingGates TateSeeds

/-! ### One number field -/

section Field

/-- The coefficients of a substituted marking lie in every subfield containing those of the
marking and of the series of the substitution. -/
theorem coeff_substMarking_mem {J J' : Type} [Fintype J] [DecidableEq J] [Fintype J']
    [DecidableEq J'] {A G : Type} [CommRing A] [Group G] {C : PuncturedLineData A}
    {F : Torsor C.B G} {s : Subst J J' qbar} {χ : F →+* Puiseux J qbar}
    (hχ : ∀ y, χ y ∈ s.Rooted) (E : IntermediateField ℚ qbar)
    (hc : ∀ y i, (χ y).coeff i ∈ E) (hU : ∀ j ∈ s.moved, ∀ a, (s.U j).coeff a ∈ E) (y : F)
    (a : J' → ℤ) : (substMarking s χ hχ y).coeff a ∈ E :=
  s.coeff_run_mem E.toSubalgebra.toSubring (hc y) hU a

/-- Pushing a marking by an element of the group keeps its coefficients. -/
theorem coeff_push_mem {B J : Type} [CommRing B] {G : Type} [Group G] (T : Torsor B G) (g : G)
    {χ : T.A →+* Puiseux J qbar} (E : Set qbar) (hc : ∀ y i, (χ y).coeff i ∈ E) (y : T.A)
    (i : J → ℤ) : ((T.push g χ) y).coeff i ∈ E := by
  rw [Torsor.push_apply]
  exact hc _ i

/-- **One number field** (`trchoice.tex` l.22–28). For finitely many routes `r t` on marked
charts `M t` and substitutions `s t` whose series have coefficients in a number field, there is
one number field containing the coefficients of all markings along all routes, of all series of
the substitutions, and a primitive `d`-th root of unity. -/
theorem exists_field_points {T : Type} [Finite T] {S : T → Bottom} (M : ∀ t, MarkedChart (S t))
    (U : ∀ t, Coords (S t)) {Lr : T → Type} (r : ∀ t, Route (S t) (Lr t)) {J' : T → Type}
    (s : ∀ t, Subst (U t).Var (J' t) qbar)
    (hs : ∀ t, ∃ E : IntermediateField ℚ qbar, FiniteDimensional ℚ E ∧
      ∀ j ∈ (s t).moved, ∀ a, ((s t).U j).coeff a ∈ E) (d : ℕ) [NeZero d] :
    ∃ E : IntermediateField ℚ qbar, FiniteDimensional ℚ E ∧
      (∀ t (γ : (r t).Markings (M t) (U t)) i y j, ((γ i).1 y).coeff j ∈ E) ∧
      (∀ t, ∀ j ∈ (s t).moved, ∀ a, ((s t).U j).coeff a ∈ E) ∧
      ∃ ζ ∈ E, IsPrimitiveRoot ζ d := by
  choose E₁ hE₁ hm using fun t => exists_field_route (M := M t) (U := U t) (r t)
  choose E₂ hE₂ hu using hs
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot qbar d
  have : ∀ t, FiniteDimensional ℚ (E₁ t) := hE₁
  have : ∀ t, FiniteDimensional ℚ (E₂ t) := hE₂
  have hi : IsIntegral ℚ ζ := (hζ.isIntegral (NeZero.pos d)).tower_top
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {ζ}) :=
    IntermediateField.adjoin.finiteDimensional hi
  refine ⟨(⨆ t, E₁ t) ⊔ (⨆ t, E₂ t) ⊔ IntermediateField.adjoin ℚ {ζ}, inferInstance,
    fun t γ i y j => ?_, fun t j hj a => ?_, ζ, ?_, hζ⟩
  · exact le_sup_left.trans le_sup_left |>.trans' (le_iSup E₁ t) (hm t γ i y j)
  · exact le_sup_right.trans le_sup_left |>.trans' (le_iSup E₂ t) (hu t j hj a)
  · exact le_sup_right (a := (⨆ t, E₁ t) ⊔ (⨆ t, E₂ t))
      (IntermediateField.mem_adjoin_simple_self ℚ ζ)

/-- A finite-dimensional subfield of `qbar` is a number field: the coefficient field of the
points. -/
theorem numberField_of_finiteDimensional (E : IntermediateField ℚ qbar) [FiniteDimensional ℚ E] :
    NumberField E where

/-- An element of the subfield `E` lies in the range of its embedding `ι = algebraMap E qbar`: the
form of the coefficient hypotheses of `MovingGates.stored_gate_subst_zero_uniform` and
`FullRows.stored_seed_uniform`. -/
theorem mem_range_algebraMap {E : IntermediateField ℚ qbar} {x : qbar} (hx : x ∈ E) :
    x ∈ Set.range (algebraMap E qbar) :=
  ⟨⟨x, hx⟩, rfl⟩

/-- A primitive `d`-th root of unity of `qbar` in the subfield `E` is one of `E`: the root of unity
of the Fourier conjugation in the leaf gates. -/
theorem isPrimitiveRoot_mk {E : IntermediateField ℚ qbar} {d : ℕ} {ζ : qbar} (hζ : ζ ∈ E)
    (h : IsPrimitiveRoot ζ d) : IsPrimitiveRoot (⟨ζ, hζ⟩ : E) d :=
  h.of_map_of_injective (f := algebraMap E qbar) (algebraMap E qbar).injective

end Field

/-! ### The moving point gates of H -/

section Moving

variable {L K P : Type} [Fintype L] [Field K] [NumberField K] [Fintype P] [DecidableEq P]
  {js jc : L} {n d : ℕ} [NeZero n] [NeZero d] {ι : K →+* qbar} {ζ : K} {h : IsPrimitiveRoot ζ d}
  {S : Bottom} {M : MarkedChart S} {J J' : Type} [Fintype J] [DecidableEq J] [Fintype J']
  [DecidableEq J'] {Lm LS : Type} [Fintype Lm] [DecidableEq Lm] [Fintype LS] [DecidableEq LS]
  {A : Type} [Fintype A] [DecidableEq A]

variable (n d) in
/-- **The point leaf of a moving point gate** (`trchoice.tex` §23.1 items 1 and 4; addendum, item
(W1)): the moving gate `gM` of the markings `γ` at the `k + 1` vertices of a route after the
substitution `s` (`MovingGates.gate`, `MovingGates.substMarking`), with the action `ρ`, `D` modes,
intermediate jets of length `m` and the label permutations `shear`, and the Tate seed gate `gS`
along the route `r` (`TateSeeds.seedGate`), in the cusp root alone. At a receiver the arc markings
are re-marked by one deck element per vertex before (`coeff_push_mem`). -/
def PointLeaf.moving (s : Subst J J' qbar) (ρ : M.G → Equiv.Perm Lm) (D m : ℕ) {k : ℕ}
    (shear : Fin (k + 1) → Equiv.Perm Lm) (γ : Fin (k + 1) → (M.F.A →+* Puiseux J qbar))
    (hγ : ∀ i y, γ i y ∈ s.Rooted) (U : Coords S) (ρS : M.G → Equiv.Perm LS) (DS mS : ℕ)
    (r : Route S LS) (γS : r.Markings M U) (hγS : ∀ i y, (γS i).1 y ∈ (fibre U).Rooted)
    (ψM : J' ↪ L) (ψS : Unit ↪ L)
    (eM : Pump.Hub n d ((Lm × Bool × Fin D) × (LS × Bool × Fin DS)) × A ≃ P)
    (τ : Equiv.Perm P) : PointLeaf n d L P where
  I := J'
  I' := Unit
  XM := Lm × Bool × Fin D
  XS := LS × Bool × Fin DS
  A := A
  ψM := ψM
  ψS := ψS
  gM := MovingGates.gate HahnSeries.C ρ D m shear fun i => substMarking s (γ i) (hγ i)
  gS := seedGate ρS DS mS r γS hγS
  eM := eM
  τ := τ

variable {s : Subst J J' qbar} {ρ : M.G → Equiv.Perm Lm} {D m : ℕ} {k : ℕ}
  {shear : Fin (k + 1) → Equiv.Perm Lm} {γ : Fin (k + 1) → (M.F.A →+* Puiseux J qbar)}
  {hγ : ∀ i y, γ i y ∈ s.Rooted} {U : Coords S} {ρS : M.G → Equiv.Perm LS} {DS mS : ℕ}
  {r : Route S LS} {γS : r.Markings M U} {hγS : ∀ i y, (γS i).1 y ∈ (fibre U).Rooted}
  {ψM : J' ↪ L} {ψS : Unit ↪ L}
  {eM : Pump.Hub n d ((Lm × Bool × Fin D) × (LS × Bool × Fin DS)) × A ≃ P} {τ : Equiv.Perm P}

/-- **The moving point gate is stored** for the merged renamed budgets of its moving gate and its
seed gate. These are stored over every number field containing the coefficients of the markings,
of the series of the substitution and of the seed markings
(`MovingGates.stored_gate_subst_zero_allLabels`, `MovingGates.stored_gate_subst_zero_uniform`,
`TateSeeds.stored_seed_allLabels`, `FullRows.stored_seed_uniform`), for instance over the field of
`exists_field_points`, through `mem_range_algebraMap`. -/
theorem PointLeaf.stored_moving {e : L → ℕ+} {e' : J' → ℕ+} {sM : GrowthBudget K e'}
    {sS : GrowthBudget K fun _ : Unit => M.e} (heM : e ∘ ψM = e') (heS : e (ψS ()) = M.e)
    (hM : Stored ι sM (MovingGates.gate HahnSeries.C ρ D m shear fun i =>
      substMarking s (γ i) (hγ i)))
    (hS : Stored ι sS (seedGate ρS DS mS r γS hγS)) :
    Stored ι ((sM.rename ψM e).merge (sS.rename ψS e))
      ((PointLeaf.moving n d s ρ D m shear γ hγ U ρS DS mS r γS hγS ψM ψS eM τ).gate
        js jc n d ι h) :=
  PointLeaf.stored_gate (x := PointLeaf.moving n d s ρ D m shear γ hγ U ρS DS mS r γS hγS ψM ψS eM τ)
    heM (funext fun _ => heS) hM hS

/-- **The moving point gate over `qbar`**, the form `TraceCharts.evalM_point` (#2819) takes: the
leaf gate of the sampled operator of the moving gate of the substituted markings and the seed
gate. -/
theorem PointLeaf.upU_moving_point {e : L → ℕ+} {t : GrowthBudget K e}
    (ht : Stored ι t
      ((PointLeaf.moving n d s ρ D m shear γ hγ U ρS DS mS r γS hγS ψM ψS eM τ).gate
        js jc n d ι h)) :
    upU ι ((PointLeaf.moving n d s ρ D m shear γ hγ U ρS DS mS r γS hγS ψM ψS eM τ).point
        js jc n d ι h) =
      leafGate js jc n d ι h eM τ (sampledOp ψM ψS
        (MovingGates.gate HahnSeries.C ρ D m shear fun i => substMarking s (γ i) (hγ i))
        (seedGate ρS DS mS r γS hγS)) :=
  PointLeaf.upU_point ht

end Moving

/-! ### One budget for finitely many points -/

/-- **One budget for finitely many point gates.** Point gates stored for their own budgets are
stored for the supremum of these budgets. This gives the one budget `GateBlock.s` of a block of
rows with finitely many point atoms. -/
theorem stored_sup {J K X : Type} [Field K] [NumberField K] [Fintype J] [Fintype X]
    [DecidableEq X] {e : J → ℕ+} {φ : K →+* qbar} {T : Type} (t : Finset T)
    (g : T → Air J qbar X) (s : T → GrowthBudget K e) (hs : ∀ i ∈ t, Stored φ (s i) (g i))
    {i : T} (hi : i ∈ t) : Stored φ (t.sup s) (g i) :=
  (hs i hi).up (Finset.le_sup hi)

end

end SectionConjecture.LogBound.FullRows

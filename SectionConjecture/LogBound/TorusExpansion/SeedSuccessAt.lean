import SectionConjecture.LogBound.TorusExpansion.SeedWitnessAt
import SectionConjecture.LogBound.TraceCharts.SeedIssueOrder
import SectionConjecture.LogBound.TraceCharts.IssuedOrder

/-!
# One receiver pairing for the issued lists of all seeds

Proof-InternalSpecialization §1 and Proof-MarkedFibres, for seed systems of
any rank (#3672, comments 8132829255 and 8134377492). The levels of the
success witness are the seeds of one request. Every seed keeps its own line,
frames, level and chart, and all seeds use the common root order `e`. The
same pair of packet lifts `ℓ₀`, `ℓ₁` and the same common points are used for
every seed. The two orders of the actual positions are fixed at issue, by the
geometric enumeration with the arc and the common base kept separate. Neither
order is selected by the receiver: `reindexSeeds` only transports along the
compositions `pair ∘ pair.symm` and `pair.symm ∘ pair`.

* `seedSuccessAt` takes the two orders as inputs.
* `issuedSuccessAt` uses the issued positions of `SeedLines.AtOrder.issueFactors`
  (`SpreadSheets.SeedFactors.positions`) over the arc and the common base.

The root data are those of `rootData` at the receiver embedding `ω`, so the
observed embedding of every level witness is `ω` by definition.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusExpansion.Interpolation

noncomputable section

open SAV Filter Topology OAI.NumberTheory.Transcendence Arith
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV SmallDivision Vertical Division Complexity
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open Projection.Geometry TorusCharts Counterexample.Original.Charts TorusSamples InverseChart
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds VolumeComparison Puiseux
open MovingGates MarkedCharts Specialize LocalSplitting
open LocalSplitting.Receiver LocalSplitting.Receiver.Pullback
open Real (exp log)
open scoped Classical
attribute [local instance] Counterexample.Coordinates.completedAlgebra FixedField.number

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k]
  [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {o : x.Original}
  {σ ρ τ : Type} [Finite σ] [Finite ρ] [Finite τ]
  {I : Finset (PadicAlgCl p)} {K₀ : IntermediateField ℚ k} {R : ℕ}

variable {c : x.Coordinates} {b : c.Prepared o.I.u} {f : b.Fixed}
variable {l : o.Charts f.π.toProjector}
  {u : σ → l.T.R} {z : ρ → l.T.R} {T : Tower l.sectionAtZero u}
  {V : TorusCharts.Values l.T τ} {A₀ : Patch T (PadicAlgCl p)} {B₀ : Disk l.T ℂ_[p]}
  {hv : V.Fits B₀} {hw : Nested A₀ B₀}
  {ν : Parameters l.T.origin u} {m₀ : ℕ}
  {Q : ArcInput (Reserved.points (Slots σ ρ f.π.a) τ) K₀ I R}
  {A : OnTower Q.ground hv hw z ν m₀}
  {s : l.Multiple} {d : LocalData A₀ z I s} {c₀ : ℕ}

attribute [local instance] PairPatch.ring PairPatch.alg

open TraceCharts LevelTorsors

variable [IsAlgClosed k]
  {nᵣ N : ℕ} {Vᵣ : Universal (target f.π.toProjector) nᵣ} {Uᵣ : ScalarOpen Vᵣ.family}
  {Kᵣ Lᵣ : Type} [Field Kᵣ] [Field Lᵣ] [Algebra (MvPolynomial (Fin nᵣ) Uᵣ.C.R) Kᵣ]
  [Algebra Kᵣ Lᵣ] {Bᵣ : TorusCharts.Centre Uᵣ N Kᵣ Lᵣ}
  {Sd : Type} {Jᵣ Iᵣ Hᵣ : Sd → Type} {D : ∀ t, Bᵣ.Paths (Jᵣ t) (Iᵣ t) (Hᵣ t)}
  {σᵣ : k →+* ℂ} {sᵣ : Vᵣ.family.Normalized l.T} {ι : Type} {zᵣ : ι → l.T.R}
  {C : (Centre.Paths.jointPaths D).OnCover sᵣ zᵣ σᵣ}
  [Module.Finite (Localization.Away C.P.d) (C.P.Cover Bᵣ.ring)]
  (lines : SeedLines C) [∀ t, Fintype (Jᵣ t)] [∀ t, DecidableEq (Jᵣ t)]

variable {B : PairPatch l.T C.P.d (u ∘ ν.index) ν.coord} {right : ν.J → B.A}
  {Y : Interpolation A c₀ d} {n : ℕ} {v : l.T.R →ₐ[k] k} {χ : k →+* qbar}
  {ξ : qbar →+* PadicAlgCl p} {h : ℝ}
  {J L : Type} [Fintype J] [Fintype L] {b' : Axes L} {E₀ : IntermediateField ℚ qbar}
  {hE : ∀ x, Q.ground.φ x ∈ E₀} {eJ : J → ℕ+} {eL : L → ℕ+} {t : J} {err : ν.J ↪ J}
  {Δ : ν.J → L} {hd : ∀ i, Δ i ∈ b'.free} {E₁ : IntermediateField ℚ qbar}
  {z' : J → ℂ_[p]} {hdv : IsUnit (v C.P.d)}

local notation "cover" => C.P.Cover Bᵣ.ring
local notation "p₀" => Fractions.lift C.P.d l.T.origin (isUnit_iff_ne_zero.mpr C.P.regular)
local notation "hp₀" => OverSpread.pair_zero (C := C) B
local notation "arcSol" => Sol C.P.zeroPoint cover
local notation "commonSol" => Sol (AlgHom.toRingHom (Fractions.lift C.P.d v hdv)) cover

local notation "ringC" => Pullback.Cover B.plus.toRingHom cover
local notation "inc" => algebraMap B.A ringC
local notation "vars" => ν.J ⊕ ν.J
local notation "args" => Sum.elim (B.left ∘ u ∘ ν.index) right

set_option maxHeartbeats 400000 in
/-- **The success witness of one request, over all its seeds**, at the receiver embedding `ω`.
The levels are the seeds. At the common lift `o` and the seed `t'`, the level witness is
`LevelsAt.seedWitnessAt` at the arc lift `pair.symm o`, with the seed's own frames `F t'`, level
`levels t'`, bottom level `b₀ t'` and chart centre `q₀ t'`, at the common root order `e`.

The packet lifts `ℓ₀` at the conjugated arc centres and `ℓ₁` at the conjugated common points
are shared by all seeds. The common point `pt o` is indexed by the common lift; for a point
`qb` indexed by the arc lifts through a reference bijection `ref`, take `pt o := qb (ref.symm o)`
and `hi o` from `ref.apply_symm_apply o`, without identifying `ref` with `pair`.

The two orders `common` and `arc` of the actual positions are given over the separate bases
`baseB` and `baseA`. They are transported along `pair ∘ pair.symm` and `pair.symm ∘ pair` by
`reindexSeeds`, which keeps every sheet evaluation and the window. The definition is reducible,
so that `pair`, `level`, `windows`, `oa` and `ob` unfold by `rfl`. -/
@[reducible] def seedSuccessAt (F : ∀ t, SeedFrames (lines.line t).cage.W) (levels : Sd → ℕ)
    (e : ℕ+) (he : ∀ t, Nat.card (GL (F t).I (ZMod (2 ^ levels t))) ∣ e.val)
    (b₀ : Sd → ℕ) (h₀ : ∀ t, 1 ≤ b₀ t) (hb : ∀ t, b₀ t ≤ levels t)
    (q₀ : ∀ t, (lines.line t).M.D.R →+* qbar) (pair : arcSol ≃ commonSol)
    {w : ∀ t, arcSol → Ink (SeedLine.seedCoords (lines.line t) (F t) (b₀ t)).Var}
    {aux : Sd → L → ℂ_[p]}
    (hL : ∀ t' a, LevelsAt B cover p₀ hp₀ right Y n v χ ξ h
      (SeedLine.seedCoords (lines.line t') (F t') (b₀ t')) (lines.coverBase t') hE eJ eL t err
      Δ hd E₁ z' (w t' a) (aux t') hdv pair a)
    (hlit : ∀ (t' : Sd) (a : arcSol) {r : ℕ} {Z : Type} (js : Fin (r + 1) → Jᵣ t')
      (sh : Fin (r + 1) → Equiv.Perm Z)
      (γ : (((lines.line t').spread ((F t').level (b₀ t'))).route js sh).Markings
        ((((lines.line t').spread ((F t').level (b₀ t'))).levelAt χ a
          (lines.line t').cusp_mem ((F t').level (levels t'))
          ((F t').reduces (h₀ t') (hb t'))).withOrder e (he t'))
        (SeedLine.seedCoords (lines.line t') (F t') (b₀ t'))),
      Lit (w t' a) (((lines.line t').spread ((F t').level (b₀ t'))).route js sh) γ)
    (haux : ∀ t' y, aux t' y ≠ 0) (θ : ℂ_[p]) (actual trunc : J → ℂ_[p])
    (pow_time : z' t ^ (eJ t : ℕ) = θ)
    (pow_error : ∀ y, y ≠ t → z' y ^ (eJ y : ℕ) = actual y - trunc y)
    (g : qbar →+* qbar) (φ : k →+* qbar) (hφ : φ = g.comp χ)
    (ω : qbar →+* ℂ_[p]) (hω : place ξ = ω.comp g)
    (het : (MvPolynomial.aeval (R := k) args).toRingHom.Etale)
    (hopen : AlgebraicGeometry.IsOpenImmersion (pairMap l.T B.left B.right))
    (pt : commonSol → ringC →+* qbar)
    (hl : ∀ o, (pt o).comp ((inc).comp B.left.toRingHom) = χ.comp v.toRingHom)
    (hr : ∀ o, (pt o).comp ((inc).comp B.right.toRingHom) = χ.comp l.T.origin.toRingHom)
    (hi : ∀ o, (pt o).comp (fromCover B.plus.toRingHom cover) = χ.comp o.toRingHom)
    (ℓ₀ : letI := coverAlgebra B cover right;
          ∀ a : arcSol, Lift k (arcCentre B cover p₀ hp₀ φ a) (some : vars → Option vars))
    (ℓ₁ : letI := coverAlgebra B cover right;
          ∀ o : commonSol, Lift k (g.comp (pt o)) (freeze : vars → Option ν.J))
    {Γ : Type} (baseA : Γ ≃ arcSol) (baseB : Γ ≃ commonSol) {count windows : ℕ}
    (common : Fin count ≃ (Σ i : Γ, ∀ t' j, Sol (baseB i).toRingHom
      (SeedLines.AtOrder.sheet lines F levels e he ⟨t', j⟩)) × Fin windows)
    (arc : Fin count ≃ (Σ i : Γ, ∀ t' j, Sol (baseA i).toRingHom
      (SeedLines.AtOrder.sheet lines F levels e he ⟨t', j⟩)) × Fin windows) :
    SuccessWitness p count where
  R := (rootData (L := L) ξ z' t eJ θ actual trunc pow_time pow_error).atPlace ω
  Oa := arcSol
  Ob := commonSol
  pair := pair
  Λ := Sd
  level o t' := LevelsAt.seedWitnessAt lines F levels e he t' (h₀ t') (hb t') (q₀ t')
    (hL t' (pair.symm o)) (hlit t' (pair.symm o)) (haux t') θ actual trunc pow_time pow_error
    g φ hφ ω hω het hopen (pt o) (hl o) (hr o)
    ((hi o).trans (by rw [pair.apply_symm_apply])) (ℓ₀ (pair.symm o)) (ℓ₁ o)
  windows := windows
  oa := reindexSeeds (E := cover) (k := k)
    (fun t' j => SeedLines.AtOrder.sheet lines F levels e he ⟨t', j⟩) baseB
    (fun x => x.toRingHom) (fun o => pair (pair.symm o)) pair.apply_symm_apply common
  ob := reindexSeeds (E := cover) (k := k)
    (fun t' j => SeedLines.AtOrder.sheet lines F levels e he ⟨t', j⟩) baseA
    (fun x => x.toRingHom) (fun o => pair.symm (pair o)) pair.symm_apply_apply arc

attribute [local instance] TraceCharts.SpreadSheets.domain JointPlan.Centres.fibreFintype
  JointPlan.Centres.LiftPairing.fibreNonempty

open SpreadSheets JointPlan.Centres OperandLetters in
set_option maxHeartbeats 400000 in
/-- **The success witness of one request at the issued positions** (`seedSuccessAt` with the
orders of `SeedLines.AtOrder.issueFactors`). The request `rq` and the alternative `alt` fix the
frames `F rq alt`, the levels `levels rq alt` and the common root order `e rq alt` of all seeds.
Both orders are `SpreadSheets.SeedFactors.positions` of the same issue, over the arc base `baseA`
and over the common base `baseB`, with the same windows. So the number of positions is the source
length of `positions`, and the window is last. -/
@[reducible] def issuedSuccessAt {hq dq : ℕ} {Alt : Type} [Fintype Sd] [Fintype Alt]
    (F : ∀ (_ : Request hq dq) (_ : Alt) t, SeedFrames (lines.line t).cage.W)
    (levels : Request hq dq → Alt → Sd → ℕ) (e : Request hq dq → Alt → ℕ+)
    (he : ∀ rq y t, Nat.card (GL (F rq y t).I (ZMod (2 ^ levels rq y t))) ∣ (e rq y).val)
    (five : Request hq dq → Alt → Five) (ξc : cover →+* ℂ) (rq : Request hq dq) (alt : Alt)
    [IsDomain Bᵣ.ring] [Nontrivial cover] [Module.Free (Localization.Away C.P.d) cover]
    [Algebra.Etale (Localization.Away C.P.d) cover]
    (Z : LiftPairing (S := Localization.Away C.P.d) cover k) (delay : ℕ → ℕ) {κ : ℝ}
    (hk : 1 < κ) (iz windows : ℕ) (lifts : ℕ+)
    (hlifts : (lifts : ℕ) = Module.finrank (Localization.Away C.P.d) cover) (mq : ℕ)
    (baseA : Z.Γ iz ≃ arcSol) (baseB : Z.Γ iz ≃ commonSol)
    (b₀ : Sd → ℕ) (h₀ : ∀ t, 1 ≤ b₀ t) (hb : ∀ t, b₀ t ≤ levels rq alt t)
    (q₀ : ∀ t, (lines.line t).M.D.R →+* qbar) (pair : arcSol ≃ commonSol)
    {w : ∀ t, arcSol → Ink (SeedLine.seedCoords (lines.line t) (F rq alt t) (b₀ t)).Var}
    {aux : Sd → L → ℂ_[p]}
    (hL : ∀ t' a, LevelsAt B cover p₀ hp₀ right Y n v χ ξ h
      (SeedLine.seedCoords (lines.line t') (F rq alt t') (b₀ t')) (lines.coverBase t') hE eJ eL
      t err Δ hd E₁ z' (w t' a) (aux t') hdv pair a)
    (hlit : ∀ (t' : Sd) (a : arcSol) {r : ℕ} {Z : Type} (js : Fin (r + 1) → Jᵣ t')
      (sh : Fin (r + 1) → Equiv.Perm Z)
      (γ : (((lines.line t').spread ((F rq alt t').level (b₀ t'))).route js sh).Markings
        ((((lines.line t').spread ((F rq alt t').level (b₀ t'))).levelAt χ a
          (lines.line t').cusp_mem ((F rq alt t').level (levels rq alt t'))
          ((F rq alt t').reduces (h₀ t') (hb t'))).withOrder (e rq alt) (he rq alt t'))
        (SeedLine.seedCoords (lines.line t') (F rq alt t') (b₀ t'))),
      Lit (w t' a) (((lines.line t').spread ((F rq alt t').level (b₀ t'))).route js sh) γ)
    (haux : ∀ t' y, aux t' y ≠ 0) (θ : ℂ_[p]) (actual trunc : J → ℂ_[p])
    (pow_time : z' t ^ (eJ t : ℕ) = θ)
    (pow_error : ∀ y, y ≠ t → z' y ^ (eJ y : ℕ) = actual y - trunc y)
    (g : qbar →+* qbar) (φ : k →+* qbar) (hφ : φ = g.comp χ)
    (ω : qbar →+* ℂ_[p]) (hω : place ξ = ω.comp g)
    (het : (MvPolynomial.aeval (R := k) args).toRingHom.Etale)
    (hopen : AlgebraicGeometry.IsOpenImmersion (pairMap l.T B.left B.right))
    (pt : commonSol → ringC →+* qbar)
    (hl : ∀ o, (pt o).comp ((inc).comp B.left.toRingHom) = χ.comp v.toRingHom)
    (hr : ∀ o, (pt o).comp ((inc).comp B.right.toRingHom) = χ.comp l.T.origin.toRingHom)
    (hi : ∀ o, (pt o).comp (fromCover B.plus.toRingHom cover) = χ.comp o.toRingHom)
    (ℓ₀ : letI := coverAlgebra B cover right;
          ∀ a : arcSol, Lift k (arcCentre B cover p₀ hp₀ φ a) (some : vars → Option vars))
    (ℓ₁ : letI := coverAlgebra B cover right;
          ∀ o : commonSol, Lift k (g.comp (pt o)) (freeze : vars → Option ν.J)) :
    SuccessWitness p ((((TorusLevels.PreparedPlan.FramesAt.table
      (SpreadFrames.generic (Family.spread
        (SeedFactors.family (SeedLines.AtOrder.issueFactors lines F levels e he five)) ξc))
      lifts).terms delay hk).marks mq rq alt : ℕ) * windows) :=
  seedSuccessAt lines (F rq alt) (levels rq alt) (e rq alt) (he rq alt) b₀ h₀ hb q₀ pair hL hlit
    haux θ actual trunc pow_time pow_error g φ hφ ω hω het hopen pt hl hr hi ℓ₀ ℓ₁ baseA baseB
    ((SeedLines.AtOrder.issueFactors lines F levels e he five).positions ξc rq alt
      (fun v => SpreadSheet.extends_field
        ((SeedLines.AtOrder.issueFactors lines F levels e he five).sheet rq alt v) k)
      Z delay hk iz baseB lifts hlifts mq windows)
    ((SeedLines.AtOrder.issueFactors lines F levels e he five).positions ξc rq alt
      (fun v => SpreadSheet.extends_field
        ((SeedLines.AtOrder.issueFactors lines F levels e he five).sheet rq alt v) k)
      Z delay hk iz baseA lifts hlifts mq windows)

end
end SectionConjecture.LogBound.TorusExpansion.Interpolation

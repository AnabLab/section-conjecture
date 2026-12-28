import SectionConjecture.LogBound.TorusExpansion.WitnessAt
import SectionConjecture.LogBound.TraceCharts.SeedIssuedList
import SectionConjecture.LogBound.TraceCharts.PairScale

/-!
# The level witness of one seed at the receiver embedding

Proof-MarkedFibres, “Equality of germs and weights”, trperiod 982–1013 and
Proof-InternalSpecialization §1, for seed systems of any rank (#3672,
comments 8132829255 and 8134377492). Every seed keeps its own line, its own
frames and its own chart. Its issued lists over the arc lift and the paired
common lift are `SeedLines.issuedList` at the common root order `e`.

`LevelsAt.seedWitnessAt` specializes `LevelsAt.witnessAt` to these lists:
* the arc sheets satisfy every property of lit markings, by the price on all
  routes of the seed at the lift (`SeedLine.seedSampledList_of_lit`); the
  chart at the lift is the route chart with the order `e` (`withOrder`);
* the common sheets are rooted (`SeedLine.seedIssuedList_rooted`);
* the lists at the conjugated centres are the same issued lists read through
  `φ` instead of `χ`, with the same index;
* the cusp polynomials `X` and `0` are fixed by every conjugation.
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
  (lines : SeedLines C) (F : ∀ t, SeedFrames (lines.line t).cage.W) (levels : Sd → ℕ)
  (e : ℕ+) (he : ∀ t, Nat.card (GL (F t).I (ZMod (2 ^ levels t))) ∣ e.val)
  (sd : Sd) {b₀ : ℕ} (h₀ : 1 ≤ b₀) (hb : b₀ ≤ levels sd)
  [∀ t, Fintype (Jᵣ t)] [∀ t, DecidableEq (Jᵣ t)]

variable {B : PairPatch l.T C.P.d (u ∘ ν.index) ν.coord} {right : ν.J → B.A}
  {Y : Interpolation A c₀ d} {n : ℕ} {v : l.T.R →ₐ[k] k} {χ : k →+* qbar}
  {ξ : qbar →+* PadicAlgCl p} {h : ℝ}
  {J L : Type} [Fintype J] [Fintype L] {b' : Axes L} {E₀ : IntermediateField ℚ qbar}
  {hE : ∀ x, Q.ground.φ x ∈ E₀} {eJ : J → ℕ+} {eL : L → ℕ+} {t : J} {err : ν.J ↪ J}
  {Δ : ν.J → L} {hd : ∀ i, Δ i ∈ b'.free} {E₁ : IntermediateField ℚ qbar}
  {z' : J → ℂ_[p]} {aux : L → ℂ_[p]} {hdv : IsUnit (v C.P.d)}

local notation "cover" => C.P.Cover Bᵣ.ring
local notation "p₀" => Fractions.lift C.P.d l.T.origin (isUnit_iff_ne_zero.mpr C.P.regular)
local notation "hp₀" => OverSpread.pair_zero (C := C) B
local notation "U₀" => SeedLine.seedCoords (lines.line sd) (F sd) b₀
local notation "X₀" => SeedLine.spread (lines.line sd) (SeedFrames.level (F sd) b₀)
local notation "sheet" => SeedLines.AtOrder.sheet lines F levels e he

local notation "ringC" => Pullback.Cover B.plus.toRingHom cover
local notation "inc" => algebraMap B.A ringC
local notation "vars" => ν.J ⊕ ν.J
local notation "args" => Sum.elim (B.left ∘ u ∘ ν.index) right

set_option maxHeartbeats 400000 in
/-- **The level witness of one seed at the receiver embedding `ω`.** At the arc lift `a` and the
paired common lift `pair a`, the full lists at every named vertex `j` of the seed `sd` are the
issued lists `SeedLines.issuedList` at the common root order `e`, indexed by the solutions of the
factor of that vertex. The ink `w` is lit on every route of the seed at the lift (`hlit`), in the
route chart with the order `e`. The conjugation `g` with `φ = g ∘ χ` and `place ξ = ω ∘ g` moves
the witness to `ω`. Its two substitutions are read through the given lifts `ℓ₀` at the conjugated
arc centre and `ℓ₁` at the conjugated common point; `common` is determined by its restrictions
(`LevelsAt.common_eq`). The lists at the conjugated centres are the issued lists read through
`φ`, with the same index. -/
def LevelsAt.seedWitnessAt (q₀ : (lines.line sd).M.D.R →+* qbar)
    {pair : Sol C.P.zeroPoint cover ≃ Sol (Fractions.lift C.P.d v hdv).toRingHom cover}
    {a : Sol C.P.zeroPoint cover} {w : Ink (U₀).Var}
    (hL : LevelsAt B cover p₀ hp₀ right Y n v χ ξ h U₀ (lines.coverBase sd) hE eJ eL t err Δ hd
      E₁ z' w aux hdv pair a)
    (hlit : ∀ {r : ℕ} {Z : Type} (js : Fin (r + 1) → Jᵣ sd) (sh : Fin (r + 1) → Equiv.Perm Z)
      (γ : ((X₀).route js sh).Markings
        (((X₀).levelAt χ a (lines.line sd).cusp_mem ((F sd).level (levels sd))
          ((F sd).reduces h₀ hb)).withOrder e (he sd)) U₀),
      Lit w ((X₀).route js sh) γ)
    (haux : ∀ y, aux y ≠ 0) (θ : ℂ_[p]) (actual trunc : J → ℂ_[p])
    (pow_time : z' t ^ (eJ t : ℕ) = θ)
    (pow_error : ∀ y, y ≠ t → z' y ^ (eJ y : ℕ) = actual y - trunc y)
    (g : qbar →+* qbar) (φ : k →+* qbar) (hφ : φ = g.comp χ)
    (ω : qbar →+* ℂ_[p]) (hω : place ξ = ω.comp g)
    (het : (MvPolynomial.aeval (R := k) args).toRingHom.Etale)
    (hopen : AlgebraicGeometry.IsOpenImmersion (pairMap l.T B.left B.right))
    (common : ringC →+* qbar)
    (hl : common.comp ((inc).comp B.left.toRingHom) = χ.comp v.toRingHom)
    (hr : common.comp ((inc).comp B.right.toRingHom) = χ.comp l.T.origin.toRingHom)
    (hi : common.comp (fromCover B.plus.toRingHom cover) = χ.comp (pair a).toRingHom)
    (ℓ₀ : letI := coverAlgebra B cover right;
          Lift k (arcCentre B cover p₀ hp₀ φ a) (some : vars → Option vars))
    (ℓ₁ : letI := coverAlgebra B cover right;
          Lift k (g.comp common) (freeze : vars → Option ν.J)) :
    LevelWitness ((rootData (L := L) ξ z' t eJ θ actual trunc pow_time pow_error).atPlace ω) :=
  letI : ∀ j, Fintype (Sol a.toRingHom (sheet ⟨sd, j⟩)) := fun j =>
    @Fintype.ofFinite _ ((lines.line sd).seedIssued_finite (he sd) j a.toRingHom)
  letI : ∀ j, Fintype (Sol (pair a).toRingHom (sheet ⟨sd, j⟩)) := fun j =>
    @Fintype.ofFinite _ ((lines.line sd).seedIssued_finite (he sd) j (pair a).toRingHom)
  haveI : ∀ j, Nonempty (Sol a.toRingHom (sheet ⟨sd, j⟩)) := fun j =>
    (lines.line sd).seedIssued_nonempty (he sd) j a.toRingHom χ
  haveI : ∀ j, Nonempty (Sol (pair a).toRingHom (sheet ⟨sd, j⟩)) := fun j =>
    (lines.line sd).seedIssued_nonempty (he sd) j (pair a).toRingHom χ
  LevelsAt.witnessAt hL haux t eJ θ actual trunc pow_time pow_error
    ((lines.line sd).seedMarked (he sd) h₀ hb q₀) (Jᵣ sd) (lines.line sd).M.centre
    (fun j => if (lines.line sd).M.centre j ∈ (lines.line sd).M.line.holes then
      Polynomial.X else 0)
    (fun j => Sol a.toRingHom (sheet ⟨sd, j⟩)) (fun j => Sol (pair a).toRingHom (sheet ⟨sd, j⟩))
    (fun j => SeedLines.issuedList lines F levels e he ⟨sd, j⟩ h₀ hb a.toRingHom χ q₀)
    (fun j => SeedLines.issuedList lines F levels e he ⟨sd, j⟩ h₀ hb (pair a).toRingHom χ q₀)
    (fun prop hprop j δ i g => (lines.line sd).seedSampledList_of_lit (he sd) j h₀ hb
      (χ.comp a.toRingHom) q₀ hlit prop hprop (δ.map χ) i g)
    (fun s' hkeep j δ i g => (lines.line sd).seedIssuedList_rooted (he sd) j h₀ hb
      (pair a).toRingHom χ q₀ s' hkeep δ i g)
    g φ hφ ω hω het hopen common hl hr hi ℓ₀ ℓ₁
    (fun j => by
      let P : Polynomial qbar :=
        if (lines.line sd).M.centre j ∈ (lines.line sd).M.line.holes then Polynomial.X else 0
      change P.map g = P
      unfold P
      split <;> simp)
    (fun j => SeedLines.issuedList lines F levels e he ⟨sd, j⟩ h₀ hb a.toRingHom φ q₀)
    (fun j => SeedLines.issuedList lines F levels e he ⟨sd, j⟩ h₀ hb (pair a).toRingHom φ q₀)

end
end SectionConjecture.LogBound.TorusExpansion.Interpolation

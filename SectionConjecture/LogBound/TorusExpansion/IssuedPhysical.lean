import SectionConjecture.LogBound.TorusExpansion.IssuedSuccessAt
import SectionConjecture.LogBound.TraceCharts.IssueReading
import SectionConjecture.LogBound.TorusLevels.MatchedGates

/-!
# Read the original tensor marks at both positions of a successful match

Proof-InternalSpecialization §1. The reference lift is fixed before the draw.
The receiver changes the order of reading the sheets, leaving the individual
marks at their original positions.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open Filter Topology Metric Polynomial InternalSheets MovingGates
open Real (exp)
open PriceRows RowLaws FullRows SignedSamples
open Schanuel.ThermalPrice Groups FourierGates Arith

open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors LegendreBlock
open SampleDisc VolumeComparison Puiseux
open scoped TensorProduct Classical

variable {k : Type} [Field k] [CharZero k] {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {J I H : Type} {D : B.Paths J I H}
  {σ : k →+* ℂ} {O : OriginChart G} {s : V.family.Normalized O}
  {ι : Type} {z : ι → O.R} {C : D.OnCover s z σ}
  {T : Type} [CommRing T] {p : B.ring[X] →+* T} {q : T →+* B.ring}
  {P : PuncturedLineData B.ring} {Q : PuncturedLineData T}

open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily Transport

namespace BlockModel

variable [IsAlgClosed k] [IsDomain T]
  {A : Type} {Y : A → T} (R : BlockModel C p q P Q Y)
  {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {c : E} {a : LegendreBlock.Pair c}

open JointPlan.Centres OperandLetters SpreadSheets

variable {h d : ℕ} {Alt : Type} [Fintype J]
  {Λ₀ : Request h d → Alt → Type} [∀ ν y, Fintype (Λ₀ ν y)]
  (paths : ∀ ν y, Λ₀ ν y → Pass R.cage.W (chart c).U)
  (frames : ∀ ν y i, BlockFrames R.cage a (paths ν y i))
  (levels : ∀ ν y, Λ₀ ν y → ℕ) (five : Request h d → Alt → Five)

variable (ξ : C.P.Cover B.ring →+* ℂ) [Fintype Alt] (ν : Request h d) (y : Alt)
  [d₁ : DecidableEq (Λ₀ ν y)] [d₂ : DecidableEq J]
  (exts : ∀ l j, (R.issuedFactor (paths ν y) (frames ν y) (levels ν y) l j).Extends k)
  [IsDomain B.ring] [Nontrivial (C.P.Cover B.ring)]
  [Module.Free (Localization.Away C.P.d) (C.P.Cover B.ring)]
  [Module.Finite (Localization.Away C.P.d) (C.P.Cover B.ring)]
  [Algebra.Etale (Localization.Away C.P.d) (C.P.Cover B.ring)]
  (Z : LiftPairing (S := Localization.Away C.P.d) (C.P.Cover B.ring) k)
  (delay : ℕ → ℕ) {κ : ℝ} (hk : 1 < κ) (i w : ℕ)

attribute [local instance] fibreFintype LiftPairing.fibreNonempty domain

local notation "tbl" => R.issueFamily paths frames levels five
local notation "cnt" => R.sheetCount (paths ν y) (frames ν y) (levels ν y) w

variable {z' : Localization.Away C.P.d →+* k} (base : Z.Γ i ≃ Sol z' (C.P.Cover B.ring))

variable (lifts : ℕ+) (hlifts : (lifts : ℕ) = Module.finrank (Localization.Away C.P.d)
  (C.P.Cover B.ring)) (m : ℕ)

local notation "issued" => TorusLevels.PreparedPlan.FramesAt.table
  (SpreadFrames.generic (SpreadSheets.Family.spread tbl ξ)) lifts

local notation "r" => R.issueOrder paths frames levels five ξ ν y exts Z delay hk i base

/-- The index to use in the lift table, the window and all vertex readings
come from the same issued point. Use once with each of the original bases. -/
theorem issue_physical (hs : (((issued).terms delay hk).marks m ν y : ℕ) * w = cnt)
    (a₀ : Fin ((((issued).terms delay hk).marks m ν y : ℕ) * w))
    (χ : k →+* qbar) :
    let z₀ := R.issueWindows paths frames levels five ξ ν y exts Z delay hk i w base (finCongr hs a₀)
    let pos := (tbl).atIssue ξ Z delay hk i ν y exts ((tbl).spread ξ) rfl lifts hlifts
      (fun x => (base x).toRingHom) m w a₀
    pos.1.1 = (r).lift z₀.1 ∧ pos.2 = z₀.2 ∧
      ∀ l j, (R.sampledSheet (paths ν y) (frames ν y) (levels ν y)
        (orderedSheet z' χ r z₀.1) l j).toRingHom = χ.comp (pos.1.2 l j).toRingHom := by
  intro z₀ pos
  have h := R.issueReading paths frames levels five ξ ν y exts Z delay hk i w base
    lifts hlifts m hs a₀
  exact ⟨congrArg Sigma.fst (congrArg Prod.fst h), congrArg Prod.snd h,
    fun l j => R.issueSheet paths frames levels five ξ ν y exts Z delay hk i w base
      lifts hlifts m hs a₀ χ l j⟩

end BlockModel
end SectionConjecture.LogBound.TraceCharts
end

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

open TraceCharts LevelTorsors LegendreBlock
open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily Transport

variable [IsAlgClosed k]
  {nᵣ N : ℕ} {Vᵣ : Universal (target f.π.toProjector) nᵣ} {Uᵣ : ScalarOpen Vᵣ.family}
  {Kᵣ Lᵣ : Type} [Field Kᵣ] [Field Lᵣ] [Algebra (MvPolynomial (Fin nᵣ) Uᵣ.C.R) Kᵣ]
  [Algebra Kᵣ Lᵣ] {Bᵣ : TorusCharts.Centre Uᵣ N Kᵣ Lᵣ}
  {Jᵣ Iᵣ Hᵣ : Type} {D : Bᵣ.Paths Jᵣ Iᵣ Hᵣ}
  {σᵣ : k →+* ℂ} {sᵣ : Vᵣ.family.Normalized l.T} {ι : Type} {zᵣ : ι → l.T.R}
  {C : D.OnCover sᵣ zᵣ σᵣ}
  [Module.Finite (Localization.Away C.P.d) (C.P.Cover Bᵣ.ring)]
  {Tᵣ : Type} [CommRing Tᵣ] [IsDomain Tᵣ]
  {pᵣ : Polynomial Bᵣ.ring →+* Tᵣ} {qᵣ : Tᵣ →+* Bᵣ.ring}
  {Pᵣ : PuncturedLineData Bᵣ.ring} {Qᵣ : PuncturedLineData Tᵣ}
  {Aᵣ : Type} {Yᵣ : Aᵣ → Tᵣ} (Rᵣ : BlockModel C pᵣ qᵣ Pᵣ Qᵣ Yᵣ)
  {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {cᵣ : E}
  {aᵣ : LegendreBlock.Pair cᵣ}
  {b₀ : ℕ} (h₀ : 1 ≤ b₀)
  [Fintype Jᵣ] [DecidableEq Jᵣ]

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

variable {Λ : Type} [DecidableEq Λ] (paths : Λ → Pass Rᵣ.cage.W (chart cᵣ).U)
    (frames : ∀ i, BlockFrames Rᵣ.cage aᵣ (paths i)) (levels : Λ → ℕ)
    (hb : ∀ i, b₀ ≤ levels i)

local notation "uAt" i => Rᵣ.M.D.coords Rᵣ.M.line Rᵣ.M.cusp (BlockFrames.level (frames i) b₀)
local notation "xAt" i => Rᵣ.spread (BlockFrames.level (frames i) b₀)
local notation "sAt" i => Rᵣ.sheet (frames i) (levels i)


local notation "ringC" => Pullback.Cover B.plus.toRingHom cover
local notation "inc" => algebraMap B.A ringC
local notation "vars" => ν.J ⊕ ν.J
local notation "args" => Sum.elim (B.left ∘ u ∘ ν.index) right

open scoped TensorProduct

local notation "Towers" => (⨂[cover] t : Λ × Jᵣ,
  Rᵣ.sheet (frames (Prod.fst t)) (levels (Prod.fst t)) (Prod.snd t))
local notation "lineAt" i => Rᵣ.lineLevel (frames i) (levels i)

set_option maxHeartbeats 400000 in
/-- The receiver pairs exactly the given lifts at the original two positions.
For a wire on either side, two projections of `issue_physical` give the two
premises of `BeltSource.issued_tag`. The base used to type each sheet includes
the round trip through the matching, while the lift used for the wire is read
directly at the original index. The final argument to each run equality
chooses the decidable equality used by the priced wire. -/
theorem issued_physical (q₀ : Λ → Rᵣ.M.D.R →+* qbar) (pair : arcSol ≃ commonSol)
    {w : ∀ i : Λ, arcSol → Ink (uAt i).Var} {aux : Λ → L → ℂ_[p]}
    (hL : ∀ i a, LevelsAt B cover p₀ hp₀ right Y n v χ ξ h (uAt i) Rᵣ.coverBase
      hE eJ eL t err Δ hd E₁ z' (w i a) (aux i) hdv pair a)
    (hlit : ∀ (i : Λ) (a : arcSol) {e : ℕ} {Z : Type} (js : Fin (e + 1) → Jᵣ)
      (sh : Fin (e + 1) → Equiv.Perm Z)
      (γ : ((xAt i).route js sh).Markings
        ((xAt i).levelAt χ a Rᵣ.cusp_mem ((frames i).level (levels i))
          ((frames i).reduces h₀ (hb i))) (uAt i)),
      Lit (w i a) ((xAt i).route js sh) γ)
    (haux : ∀ i y, aux i y ≠ 0) (θ : ℂ_[p]) (actual trunc : J → ℂ_[p])
    (pow_time : z' t ^ (eJ t : ℕ) = θ)
    (pow_error : ∀ y, y ≠ t → z' y ^ (eJ y : ℕ) = actual y - trunc y)
    (g : qbar →+* qbar) (φ : k →+* qbar) (hφ : φ = g.comp χ)
    (ω : qbar →+* ℂ_[p]) (hω : place ξ = ω.comp g)
    (het : (MvPolynomial.aeval (R := k) args).toRingHom.Etale)
    (hopen : AlgebraicGeometry.IsOpenImmersion (pairMap l.T B.left B.right))
    (ref : arcSol ≃ commonSol) (pt : arcSol → ringC →+* qbar)
    (hl : ∀ a, (pt a).comp ((inc).comp B.left.toRingHom) = χ.comp v.toRingHom)
    (hr : ∀ a, (pt a).comp ((inc).comp B.right.toRingHom) = χ.comp l.T.origin.toRingHom)
    (hi : ∀ a, (pt a).comp (fromCover B.plus.toRingHom cover) = χ.comp (ref a).toRingHom)
    (ℓ₀ : letI := coverAlgebra B cover right;
          ∀ a : arcSol, Lift k (arcCentre B cover p₀ hp₀ φ a) (some : vars → Option vars))
    (ℓ₁ : letI := coverAlgebra B cover right;
          ∀ o : commonSol, Lift k (g.comp (pt (ref.symm o))) (freeze : vars → Option ν.J))
    {Γ : Type} (baseA : Γ ≃ arcSol) (baseB : Γ ≃ commonSol) {count windows : ℕ}
    (common : Fin count ≃
      (Σ g : Γ, ∀ i j, Sol (baseB g).toRingHom ((sAt i) j)) × Fin windows)
    (arc : Fin count ≃
      (Σ g : Γ, ∀ i j, Sol (baseA g).toRingHom ((sAt i) j)) × Fin windows) :
    letI := coverAlgebra B cover right
    let wit := issuedSuccessAt Rᵣ h₀ paths frames levels hb q₀ pair hL hlit haux θ actual trunc
      pow_time pow_error g φ hφ ω hω het hopen ref pt hl hr hi ℓ₀ ℓ₁ baseA baseB common arc
    let π := bottomMap B cover Rᵣ.coverBase
    let U₁ := (arcInputs Y n h hE eJ eL t err Δ hd).transport g
    let V₁ := Axes.common E₁ eL Δ hd
    (∀ ia : Fin count, (wit.ob ia).1.1 = baseA (arc ia).1.1 ∧ (wit.ob ia).2 = (arc ia).2) ∧
    (∀ ic : Fin count, (wit.oa ic).1.1 = baseB (common ic).1.1 ∧ (wit.oa ic).2 = (common ic).2) ∧
    (∀ ic : Fin count,
      let ia := wit.lists.forward ic
      let u₀ := (wit.ob ia).1
      (wit.ρ u₀, (arc ia).2) = wit.oa ic ∧
      pair (baseA (arc ia).1.1) = baseB (common ic).1.1 ∧ (arc ia).2 = (common ic).2 ∧
      ∀ i j, Sol.toRingHom ((wit.level (pair u₀.1) i).matching (u₀.2 i) j) =
        ((common ic).1.2 i j).toRingHom) ∧
    ∀ (i : Λ) {r : ℕ} (pr : Fin (r + 1) → Jᵣ) (deck : Jᵣ → GL (Ix × Ix) (ZMod (2 ^ levels i))),
      (∀ (ia : Fin count) (idx : Γ) (mark : Towers →+* qbar),
        (arc ia).1.1 = idx →
        (∀ j, (Rᵣ.sampledSheet paths frames levels mark i j).toRingHom =
          φ.comp ((arc ia).1.2 i j).toRingHom) →
        let a := baseA (arc ia).1.1
        let β := (pair.symm (pair a)).toRingHom
        let δ : ∀ j, Sol β ((sAt i) j) := (wit.ob ia).1.2 i
        let W := wit.level (pair a) i
        let γ := fun j => substMarking W.s (W.arcWalk pr deck δ j) (W.arcWalk_rooted pr deck δ j)
        (∀ j, (Rᵣ.sampledSheet paths frames levels mark i j).toRingHom = φ.comp (δ j).toRingHom) ∧
        ∀ (dA : DecidableEq (J ⊕ L)) j f, γ j f =
          letI := dA
          (U₁.plug ((ℓ₀ (baseA idx)).increments (uAt i) π)).run
            ((lineAt i).push (deck (pr j))
              ((Rᵣ.issuedList (frames i) (levels i) (pr j) h₀ (hb i) β φ (q₀ i)).γ
                (δ (pr j)) 0) f)) ∧
      (∀ (ic : Fin count) (idx : Γ) (mark : Towers →+* qbar),
        (common ic).1.1 = idx →
        (∀ j, (Rᵣ.sampledSheet paths frames levels mark i j).toRingHom =
          φ.comp ((common ic).1.2 i j).toRingHom) →
        let b := baseB (common ic).1.1
        let β := (pair (pair.symm b)).toRingHom
        let δ : ∀ j, Sol β ((sAt i) j) := (wit.oa ic).1.2 i
        let W := wit.level b i
        let γ := fun j => substMarking W.s' (W.commonWalk pr deck δ j)
          (W.commonWalk_rooted pr deck δ j)
        (∀ j, (Rᵣ.sampledSheet paths frames levels mark i j).toRingHom = φ.comp (δ j).toRingHom) ∧
        ∀ (dB : DecidableEq L) j f, γ j f =
          letI := dB
          (V₁.plug ((ℓ₁ (baseB idx)).increments (uAt i) π)).run
            ((lineAt i).push (deck (pr j))
              ((Rᵣ.issuedList (frames i) (levels i) (pr j) h₀ (hb i) β φ (q₀ i)).γ
                (δ (pr j)) 0) f)) := by
  intro wit π U₁ V₁
  letI := coverAlgebra B cover right
  refine ⟨fun _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩, ?_, ?_⟩
  · intro ic ia u₀
    have eq := wit.forward_position ic
    refine ⟨eq, congrArg Sigma.fst (congrArg Prod.fst eq), congrArg Prod.snd eq, ?_⟩
    intro i j
    let read (u : wit.Common) : (sAt i) j →+* k := Sol.toRingHom (u.2 i j)
    exact congrArg read (congrArg Prod.fst eq)
  intro i r pr deck
  constructor
  · intro ia idx mark hz hm a β δ W γ
    refine ⟨fun j => hm j, ?_⟩
    let eq₀ : DecidableEq (wit.R.A ⊕ wit.R.B) := inferInstance
    intro dA j f
    let val := (lineAt i).push (deck (pr j))
      ((Rᵣ.issuedList (frames i) (levels i) (pr j) h₀ (hb i) β φ (q₀ i)).γ (δ (pr j)) 0) f
    exact congrArg₂ (fun (dec : DecidableEq (J ⊕ L)) (x : arcSol) =>
      letI := dec
      (U₁.plug ((ℓ₀ x).increments (uAt i) π)).run val) (Subsingleton.elim eq₀ dA)
      ((pair.symm_apply_apply a).trans (congrArg baseA hz))
  · intro ic idx mark hz hm b β δ W γ
    refine ⟨fun j => hm j, ?_⟩
    let eq₀ : DecidableEq wit.R.B := inferInstance
    intro dB j f
    let val := (lineAt i).push (deck (pr j))
      ((Rᵣ.issuedList (frames i) (levels i) (pr j) h₀ (hb i) β φ (q₀ i)).γ (δ (pr j)) 0) f
    exact congrArg₂ (fun (dec : DecidableEq L) (x : commonSol) =>
      letI := dec
      (V₁.plug ((ℓ₁ x).increments (uAt i) π)).run val) (Subsingleton.elim eq₀ dB)
      (congrArg baseB hz)

end
end SectionConjecture.LogBound.TorusExpansion.Interpolation

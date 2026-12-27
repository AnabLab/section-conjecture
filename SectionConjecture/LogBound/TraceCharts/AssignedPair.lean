import SectionConjecture.LogBound.TraceCharts.AssignedOrdered
import SectionConjecture.LogBound.TraceCharts.ReadBoth
import SectionConjecture.LogBound.LocalSplitting.OrderedPairs

/-!
# Assignment of both marked lists on the same cover

Trperiod 982–1013 and trmean 190–250 and 316–323. Apply the Taylor
comparisons of the lead and internal paths using the same change of
graph from the observed label to the reference label. The continuation
disk of each path can have its own radius.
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

variable {Λ₀ : Type} [DecidableEq Λ₀]
  (paths : Λ₀ → Pass R.cage.W (chart c).U)
  (frames : ∀ i, BlockFrames R.cage a (paths i))
  (levels : Λ₀ → ℕ)

local notation "N₁" => C.P.Cover B.ring
variable {H₀ L₀ : ℝ}

variable [DecidableEq J]

local notation "allPaths" => (fun t : Λ₀ × J => paths (Prod.fst t))
local notation "allFrames" => (fun t : Λ₀ × J => frames (Prod.fst t))
local notation "allLevels" => (fun t : Λ₀ × J => levels (Prod.fst t))
local notation "Towers" =>
  (⨂[N₁] t : Λ₀ × J, R.sheet (frames (Prod.fst t)) (levels (Prod.fst t)) (Prod.snd t))

open Arith LocalSplitting FullRows Specialize EndpointBase Receiver

open AlgebraicGeometry CategoryTheory PeriodBoxes Trace TraceRows
open Tensor Schanuel Schanuel.Presentation Schanuel.Window Schanuel.Pairing Schanuel.Circuit Pivot

variable {F : Type} [Field F] [Algebra F ℂ] {A₀ : AbVar F} {incl : F →+* k}
  (α : SFT.Cart (Sp.map incl) (model G).alg (model A₀).alg)
  {g : ℕ} (o : Origin A₀ g) {ι₀ : Type} [Fintype ι₀] (cuts : ι₀ → Cut A₀)
  (hg : 0 < g) (i : ι₀)
  [Algebra k ℂ] (hincl : (algebraMap k ℂ).comp incl = algebraMap F ℂ)
  {Λ' : Trace.Basis g} {S : Set (Space g)} (ev : Evaluation C Λ' S)
  {x₀ : Space g} (hx : x₀ ∈ S)
  (hT : α.hom ⁻¹ᵁ (cuts i).locus ≤ (principalEmb O C.P.d).opensRange)
  (c₀ : Coordinates A₀ (2 * g))
  (hdom : S ⊆ ((Cut.divisors o cuts hg).sections c₀).region.domain L₀)
  (hE : ∀ u ∈ S, ev.u u = chartValue O (pointAt hincl α o.lie u))
  (b : ((C.P.Cover B.ring) →+* ℂ) → ℂ → R.M.D.R →+* ℂ)

local notation "R₁" => Localization.Away C.P.d
local notation "xb" => R.coverReading allPaths allFrames allLevels Prod.snd

attribute [local instance] MarkedRows.fintype MarkedRows.field MarkedRows.number

variable [Fintype Λ₀] [Fintype J] [FiniteDimensional K L]
  {w₀ b₀ N₀ d₀ : ℕ} (h₀ : 1 ≤ b₀)
  {X I₁ J₁ : Type} [Fintype X] [DecidableEq X] {bank : Scored.Bank X}
  (leaf : Fin w₀ → I₁ → R.SheetLeaf paths frames levels b₀ N₀ d₀ bank.Leg)
  {κ : ℝ} {hk : 2 ≤ κ} {b₁ j₁ : ℕ} {q₁ : ℝ} {c₁ : RowLaws.Parameters} {ι₁ : Type}
  (m mA mB : MarkedRows hk b₁ j₁ (R.sheetCount paths frames levels w₀) q₁
    (c₁.ordinary + c₁.privateDim))
  [NeZero d₀] {ζ : m.K} (hζ : IsPrimitiveRoot ζ d₀)
  (jσ jκ : m.L) {ρ ρ₀ : ℝ}
  (hb : ∀ χ, overPeriod o cuts hg (periodProjection α C) L₀ χ → R.coverDisc H₀ L₀ b χ)
  (hρ : 1 < ρ) (hlt : ρ < ρ₀)
  (hr : ∀ z ∈ ball (0 : m.L → ℂ) ρ₀, ∀ j, H₀ * (1 + L₀) < m.S j →
    ‖scale m.e m.S j z‖ ^ (m.e j).val < exp (-H₀ * (1 + L₀)))
  (hσ : m.e jσ = 1) (hs : H₀ * (1 + L₀) < m.S jσ) (hk' : H₀ * (1 + L₀) < m.S jκ)
  (hκ : ∀ i c, (m.e jκ).val =
    Nat.card (GL (Ix × Ix) (ZMod (2 ^ levels (leaf i c).moving.i))))


open OAI.Analysis.Harmonic
open scoped OAI.Analysis.Harmonic

variable {s₀ : Slots c₁ g} (o₀ : s₀.Outer b₁) (a₀ a' : ι₁) (t t' : UnitAddTorus (Fin g))
  {U₁ : Fin w₀ → I₁ → Type} [∀ j c, Fintype (U₁ j c)]
  (ψ : ∀ j c, U₁ j c ↪ m.L) (ψ' : Unit ↪ m.L) (hψ : ψ' () = jκ)
  (series : ∀ j c, Air (U₁ j c) qbar (leaf j c).moving.Port)
  (p₀ : Fin w₀ → I₁ → GrowthBudget m.K (m.e ∘ ψ'))
  (hseed : ∀ j c, Stored m.ι (p₀ j c) (leaf j c).seed)
  (hprice : ∀ j c i, (p₀ j c).h none
    ((palette m (s₀.recover b₁ (o₀, a₀, t))).1.1.comp m.ι) i ≤ m.S (ψ' i))

variable {u v : Term (Atom I₁ J₁)} {right : Branch (Atom I₁ J₁)}
  (perm : Fin w₀ → J₁ → Equiv.Perm bank.Leg) (r : X ≃ bank.Leg)
  (present future : Fin w₀ → Set bank.Leg) (C₁ C₂ : Fin w₀ → ℝ)
  (fallback : Fin w₀ → Stack.Window bank (units hk b₁ j₁).lam (Branch.compile u) right)
  (hS : IsOpen S) (hw : 0 < w₀)

local notation "count₀" => R.sheetCount paths frames levels w₀
local notation "obs₁" => s₀.recover b₁ (o₀, a₀, t)
local notation "obs₂" => s₀.recover b₁ (o₀, a', t')

open Receiver.Pullback
attribute [local instance] PairPatch.ring PairPatch.alg PairPatch.RightData.ring PairPatch.RightData.alg

variable {X₁ I₀ ZA ZB : Type} [Fintype X₁] [Fintype I₀] [Fintype ZA] [Fintype ZB]
  {slot : X₁ → O.R} {δ : I₀ → O.R} (P₁ : PairPatch O C.P.d slot δ)
  (rightData : P₁.RightData)
  {EA EB : IntermediateField ℚ qbar} {dA : Axes ZA} {dB : Axes ZB}
  (uA : Axes.Inputs dA EA (X₁ ⊕ I₀)) (uB : Axes.Inputs dB EB I₀)
  {ΓA ΓB : Type} [Fintype ΓA] [Nonempty ΓA] [Fintype ΓB] [Nonempty ΓB]
  (b₂ : Localization.Away C.P.d →+* k) (χ : k →+* qbar)
  (rA : MarkingOrder ΓA (fun x : Sol C.P.zeroPoint (C.P.Cover B.ring) => Sol x.toRingHom
    (⨂[C.P.Cover B.ring] t : Λ₀ × J, R.sheet (frames t.1) (levels t.1) t.2)))
  (rB : MarkingOrder ΓB (fun x : Sol b₂ (C.P.Cover B.ring) => Sol x.toRingHom
    (⨂[C.P.Cover B.ring] t : Λ₀ × J, R.sheet (frames t.1) (levels t.1) t.2)))
  (twist : qbar ≃ₐ[ℚ] qbar)

local notation "ringC" => Receiver.Pullback.Cover P₁.plus.toRingHom N₁
local notation "π" => fromCover P₁.plus.toRingHom N₁
local notation "inc" => algebraMap P₁.A ringC
local notation "τ" => Prod.fst (Prod.fst o₀)
local notation "χ₁" => RingHom.comp τ χ
local notation "χ₀" => twist.symm.toRingEquiv.toRingHom.comp χ
local notation "markA" => orderedSheet (D := Towers) (N := N₁) C.P.zeroPoint χ rA
local notation "markB" => orderedSheet (D := Towers) (N := N₁) b₂ χ rB

set_option maxHeartbeats 400000 in
/-- Both assignments at one observation. The point above the pair chart
in the internal clause may depend on the period representative. -/
def BothAssignments [NeZero N₀] [NeZero count₀] : Prop :=
  ∀ (ev₁ : Evaluation C Λ' S)
    (hχ : (χ₁).comp incl = algebraMap F ℂ)
    (_hE₁ : letI := (χ₁).toAlgebra
           have hi : (algebraMap k ℂ).comp incl = algebraMap F ℂ := hχ
           ∀ v ∈ S, ev₁.u v = chartValue O (pointAt hi α o.lie v))
    (f₀ : R₁ ≃+* R₁) (j₀ : N₁ ≃+* N₁) (e₀ : Towers ≃+* Towers)
    (_hj : ∀ r : R₁, j₀ (algebraMap R₁ N₁ r) = algebraMap R₁ N₁ (f₀ r))
    (_he : ∀ x : N₁, e₀ (algebraMap N₁ Towers x) = algebraMap N₁ Towers (j₀ x))
    (_hρ₁ : ∀ v ∈ S, (ev₁.ρ hx v).comp f₀.toRingHom = ev.ρ hx v)
    (_hj₀ : j₀.toRingHom.comp R.coverBase = R.coverBase)
    (_he₀ : ∀ φ : Towers →+* qbar, (xb φ).comp j₀.toRingHom = xb (φ.comp e₀.toRingHom) ∧
      R.SameReadings paths frames levels φ (φ.comp e₀.toRingHom))
    (_hopen : IsOpenImmersion (pairMap O P₁.left P₁.right))
    (hz : P₁.atOrigin.toRingHom.comp P₁.plus.toRingHom = C.P.zeroPoint)
    (pair : Sol C.P.zeroPoint N₁ ≃ Sol b₂ N₁) (v₀ : O.R →ₐ[k] k)
    (qb : Sol C.P.zeroPoint N₁ → ringC →+* qbar)
    (_hl : ∀ x, (qb x).comp ((inc).comp P₁.left.toRingHom) = (χ₀).comp v₀.toRingHom)
    (_hright : ∀ x, (qb x).comp ((inc).comp P₁.right.toRingHom) = (χ₀).comp O.origin.toRingHom)
    (_hbase : ∀ x, (qb x).comp π = (χ₀).comp (pair x).toRingHom)
    (oa : Fin count₀ ≃ Fin rA.marks × Fin w₀) (ob : Fin count₀ ≃ Fin rB.marks × Fin w₀)
    (yA : ZA → ℂ) (yB : ZB → ℂ)
    (_hfA : ∀ j, (uA.val j).support.Finite) (_hfB : ∀ j, (uB.val j).support.Finite)
    (_hwire : bank.W.Plain r) (core : Set (Space g)) (starts : Set (Space g))
    (pathB : Space g → ℂ → Space g) {ρA : ℝ} (_hρA : 1 < ρA),
    let := coordinates (k := k) P₁.plus.toRingHom N₁ rightData.args
    let a := fun j => (Pullback.fibre P₁.plus.toRingHom P₁.atOrigin hz).symm (rA.base j)
    let lead := fun j => Pullback.origin P₁.plus.toRingHom P₁.atOrigin χ (a j)
    let common := fun j => twist.toRingEquiv.toRingHom.comp (qb (pair.symm (rB.base j)))
    ∀ (la : ∀ j, Receiver.Lift k (lead j) (some : X₁ ⊕ I₀ → Option (X₁ ⊕ I₀)))
      (lb : ∀ j, Receiver.Lift k (common j) (freeze (X := X₁) (I := I₀))),
    R.AtObservation (H₀ := H₀) (L₀ := L₀) (ζ := ζ) (η := some) (k₁ := k)
      paths frames levels h₀ leaf m mA jσ jκ o₀ a' t' u v perm present future C₁ C₂
      π uA oa markA (fun j => lead (rA.lift j)) (fun j => la (rA.lift j)) yA →
    R.AtObservation (H₀ := H₀) (L₀ := L₀) (ζ := ζ) (η := freeze) (k₁ := k)
      paths frames levels h₀ leaf m mB jσ jκ o₀ a' t' u v perm present future C₁ C₂
      π uB ob markB (fun j => common (rB.lift j)) (fun j => lb (rB.lift j)) yB →
    (letI := (χ₁).toAlgebra
     have hi : (algebraMap k ℂ).comp incl = algebraMap F ℂ := hχ
     ∀ t ∈ starts, ∃ x : P₁.A →ₐ[k] ℂ,
       (∀ j, ((τ).comp (common j)).comp inc = x.toRingHom) ∧
       x.comp P₁.right = O.atZero ℂ ∧ O.point (x.comp P₁.left) = pointAt hi α o.lie t) →
    (letI := (χ₁).toAlgebra
     have hi : (algebraMap k ℂ).comp incl = algebraMap F ℂ := hχ
     ∃ path : ℂ → Space g, path 0 = 0 ∧ DifferentiableOn ℂ path (ball 0 ρA) ∧
       Set.MapsTo path (ball 0 ρA) S ∧ path 1 ∈ core ∧
       ∀ z : Sol P₁.atOrigin.toRingHom ringC,
         let q := Pullback.origin P₁.plus.toRingHom P₁.atOrigin χ z
         ∀ l : Receiver.Lift k q (some : X₁ ⊕ I₀ → Option (X₁ ⊕ I₀)), ∀ᶠ s : ℂ in 𝓝 0,
           (((readPoint l uA τ (s • yA)).comp π).comp (algebraMap R₁ N₁)).comp
             (algebraMap O.R R₁) = chartValue O (pointAt hi α o.lie (path s))) →
    (letI := (χ₁).toAlgebra
     have hi : (algebraMap k ℂ).comp incl = algebraMap F ℂ := hχ
     ∀ (q : ringC →+* qbar) (x : P₁.A →ₐ[k] ℂ),
       ((τ).comp q).comp inc = x.toRingHom → x.comp P₁.right = O.atZero ℂ →
     ∀ t, O.point (x.comp P₁.left) = pointAt hi α o.lie t →
       ∀ ρ' > 1, Set.MapsTo (pathB t) (ball 0 ρ') S →
       ∀ l : Receiver.Lift k q (freeze (X := X₁) (I := I₀)), ∀ᶠ s : ℂ in 𝓝 0,
         (((readPoint l uB τ (s • yB)).comp π).comp (algebraMap R₁ N₁)).comp
           (algebraMap O.R R₁) = chartValue O (pointAt hi α o.lie (pathB t s))) →
    let cover := R.sheetCover paths frames levels α o cuts hg i hincl ev hx hT c₀ hdom hE b
      h₀ leaf m obs₁ hζ jσ jκ hb hρ hlt hr hσ hs hk' hκ ψ ψ' hψ series p₀ hseed hprice
      perm r present future C₁ C₂ q₁ fallback hS hw
    (∃ y ∈ core, cover.Assigned mA obs₂ v y) ∧
    ∀ t ∈ starts, ∀ ρ' > 1, DifferentiableOn ℂ (pathB t) (ball 0 ρ') →
      Set.MapsTo (pathB t) (ball 0 ρ') S → cover.Assigned mB obs₂ v (pathB t 1)

set_option maxHeartbeats 400000 in
/-- Apply the two comparisons on the very same graph, changing only
the order of the lifts, the Taylor arguments and the physical path. -/
theorem assigned_pair [NeZero N₀] [NeZero count₀] :
    R.BothAssignments (v := v) paths frames levels α o cuts hg i hincl ev hx hT c₀ hdom hE b
      h₀ leaf m mA mB hζ jσ jκ hb hρ hlt hr hσ hs hk' hκ o₀ a₀ a' t t' ψ ψ' hψ series p₀
      hseed hprice perm r present future C₁ C₂ fallback hS hw P₁ rightData uA uB b₂ χ
      rA rB twist := by
  intro ev₁ hχ hE₁ f₀ j₀ e₀ hj he hρ₁ hj₀ he₀ hopen hz pair v₀ qb hl hright hbase oa ob
    yA yB hfA hfB hwire core starts pathB ρA hρA alg a lead common la lb rowsA rowsB start readA
    readB cover
  obtain ⟨hBA, hPA, hBB, hPB⟩ := P₁.ordered_pairs N₁ χ twist hopen hz rA.base rB.base
    pair v₀ qb hl hright hbase
  let iA : Fin rA.marks := ⟨0, rA.marks.pos⟩
  let iB : Fin rB.marks := ⟨0, rB.marks.pos⟩
  let w := rightData.r ∘ rightData.coord
  obtain ⟨path, -, hp, hm, hend, hsum⟩ := readA
  refine ⟨⟨path 1, hend, ?_⟩, ?_⟩
  · exact R.assigned_ordered paths frames levels α o cuts hg i hincl ev hx hT c₀ hdom hE b
      h₀ leaf m mA hζ jσ jκ hb hρ hlt hr hσ hs hk' hκ o₀ a₀ a' t t' ψ ψ' hψ series p₀
      hseed hprice perm r present future C₁ C₂ fallback hS hw P₁ uA C.P.zeroPoint χ rA
      w some ev₁ χ₁ hχ hE₁ f₀ j₀ e₀ hj he hρ₁ hj₀ he₀ rightData.etale
      isOpen_ball (convex_ball _ _) (mem_ball_self (zero_lt_one.trans hρA))
      (by simpa using hρA) path hp hm oa lead hBA hPA yA la iA
      (hsum (a (rA.lift iA)) (la (rA.lift iA))) hfA hwire rowsA
  · intro t₀ ht ρ' hρ' hp' hm'
    obtain ⟨x, hcomp, hr', hl'⟩ := start t₀ ht
    let j := rB.lift iB
    exact R.assigned_ordered paths frames levels α o cuts hg i hincl ev hx hT c₀ hdom hE b
      h₀ leaf m mB hζ jσ jκ hb hρ hlt hr hσ hs hk' hκ o₀ a₀ a' t t' ψ ψ' hψ series p₀
      hseed hprice perm r present future C₁ C₂ fallback hS hw P₁ uB b₂ χ rB
      w freeze ev₁ χ₁ hχ hE₁ f₀ j₀ e₀ hj he hρ₁ hj₀ he₀ rightData.etale
      isOpen_ball (convex_ball _ _) (mem_ball_self (zero_lt_one.trans hρ'))
      (by simpa using hρ') (pathB t₀) hp' hm' ob common hBB hPB yB lb iB
      (readB (common j) x (hcomp j) hr' t₀ hl' ρ' hρ' hm' (lb j)) hfB hwire rowsB

end BlockModel
end SectionConjecture.LogBound.TraceCharts

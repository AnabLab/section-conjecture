import SectionConjecture.LogBound.TraceCharts.SeedLocalShot
import SectionConjecture.LogBound.TraceCharts.SeedFrameEstimates
import SectionConjecture.LogBound.TraceCharts.PairPrice
import SectionConjecture.LogBound.TraceCharts.OrderedSheets
import SectionConjecture.LogBound.LocalSplitting.ReceiverArguments
import SectionConjecture.LogBound.PriceChange.PointSlope
import SectionConjecture.LogBound.PriceChange.ArithmeticMoving
import SectionConjecture.LogBound.PriceChange.EndpointInputs

/-!
# The two prices at the observed H label

Trperiod 982–1013 and trmean 190–268, 316–323. A single frame bound
prices the original orders, with the transported arc and the frozen
common chart at the same embedding. Retain the ink before substitution
for the local comparison and its main slope afterwards for the stored
moving series. Only the latter is pressed down to the coefficient field.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open Filter MovingGates Arith LocalSplitting FullRows Specialize
open Polynomial InternalSheets Schanuel.ThermalPrice
open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors LegendreBlock
open SampleDisc VolumeComparison Puiseux
open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily Transport
open HodgeBounds.FourierGates (PrescribedBranch)
open scoped TensorProduct Classical

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {σ : k →+* ℂ} {O : OriginChart G}
  {s : V.family.Normalized O} {ι : Type} {z : ι → O.R}

open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily Transport

namespace SeedLines

variable {Seed : Type} {J I H : Seed → Type} {D : ∀ t, B.Paths (J t) (I t) (H t)}
  {C : (Centre.Paths.jointPaths D).OnCover s z σ} (a : SeedLines C)
  (frames : ∀ t, SeedFrames (a.line t).cage.W)
  [Fintype Seed]

variable [DecidableEq Seed] [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]

open Receiver Receiver.Pullback Radial Ground EndpointBase
open Groups

local notation "base₁" => C.P.Cover B.ring
section Pair

variable {A₁ : Type} [CommRing A₁] [Algebra k A₁]
  (m : Localization.Away C.P.d →+* A₁) {X₁ Y₁ : Type} [Fintype X₁] [Fintype Y₁]
  (a₁ : X₁ ⊕ Y₁ → A₁) (he : (MvPolynomial.aeval (R := k) a₁).toRingHom.Etale)
  (p₀ : A₁ →ₐ[k] k) (hm : p₀.toRingHom.comp m = C.P.zeroPoint)
  {k₀ : Type} [Field k₀] [Algebra k₀ A₁] {σ₀ : k₀ →+* ℂ}
  {D₁ : Set (Sol σ₀ A₁)} {p₁ : Nat.Primes} {b₀ c₀ c₁ : ℕ}

local notation "ringC" => Pullback.Cover m base₁
local notation "π" => fromCover m base₁

omit [Fintype Seed] [DecidableEq Seed] [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)] in
set_option maxHeartbeats 400000 in
/-- The cutoff precedes the mixed chart arguments, the orders, the
individual shots, all lifts and the embedding. Use the actual two mesh
equalities of `Centre.taylor_inputs` and the common base equality there.
Only the common points need the compactness test at this embedding. -/
theorem pair_local_shots {C₀ : ℕ} {D₀ K₀ P₁ B₁ t₁ : ℝ}
    (bounds : a.FrameEstimates frames m a₁ he p₀ hm (freeze (X := X₁) (I := Y₁))
      b₀ D₁ p₁ D₀ K₀ c₀ C₀)
    (hc : c₀ ≤ c₁) (N₁ : ℕ) (hK : 0 ≤ K₀) (hP : 0 ≤ P₁) (hD : 0 ≤ D₀)
    (hB : 0 < B₁) (ht : 0 < t₁) :
    ∀ᶠ κ : ℝ in atTop,
    D₀ < B₁ * κ ^ t₁ ∧
    let := Pullback.coordinates (k := k) m base₁ a₁
    ∀ {F V₂ D₂ : Type} [Field F] {φ : F →+* qbar}
      {v : Emb qbar} {b : ℕ} (U₂ : Rule φ v p₁ b)
      [Fintype D₂] {a₂ : ℕ} {H₂ L₂ : ℝ}
      (weight : V₂ → ℕ) (P₂ : Ground.Chart φ V₂ D₂ a₂ H₂ L₂) (y₂ : D₂ → Small φ v U₂.t b)
      {A₂ B₂ : Type} [Fintype A₂] [Fintype B₂] [DecidableEq (A₂ ⊕ B₂)] [DecidableEq B₂]
      {d : Axes B₂} (E₂ : IntermediateField ℚ qbar) (hE : ∀ x, φ x ∈ E₂)
      (eA : A₂ → ℕ+) (e : B₂ → ℕ+) (t : A₂) (err : X₁ → A₂) (n₂ : ℕ)
      (slot : X₁ → V₂) (δ : Y₁ → B₂) (hd : ∀ j, δ j ∈ d.free) (g : qbar →+* qbar),
    0 ≤ L₂ → Fintype.card (X₁ ⊕ Y₁) ≤ N₁ → Fintype.card D₂ ≤ N₁ →
    L₂ + U₂.D ≤ P₁ → (n₂ : ℝ) ≤ κ ^ 2 →
    let uA := (Axes.arc U₂ weight c₁ P₂ y₂ E₂ eA e t err n₂ slot δ hE hd).transport g
    let uB := Axes.common E₂ e δ hd
    ∀ (ls : Seed → ℕ) (pitch : ℕ+)
      (hpitch : ∀ i, Nat.card (GL (frames i).I (ZMod (2 ^ ls i))) ∣ pitch.val)
      (_hdvd : ∃ n : ℕ, pitch.val ∣ C₀ * 2 ^ n)
      (h₀ : 1 ≤ b₀) {Z : Type} {band : Z → TensorBand}
      (f : ∀ j, a.BeltSource frames ls b₀ (band j)),
      (e d.cusp).val = pitch.val → e d.sigma = 1 →
    ∀ (ℓA ℓB : PrescribedBranch ℂ), e d.cusp = ℓA.d → e d.cusp = ℓB.d →
    ∀ (ordA : A₂ ⊕ B₂ → ℕ+) (ordB : B₂ → ℕ+), ordA = Sum.elim eA e → ordB = e →
    ∀ {ΓA ΓB : Type} [Fintype ΓA] [Nonempty ΓA] [Fintype ΓB] [Nonempty ΓB]
      (χ : k →+* qbar) (b₂ : Localization.Away C.P.d →+* k)
      (rA : MarkingOrder ΓA (fun x : Sol C.P.zeroPoint base₁ =>
        Sol x.toRingHom (AtOrder.joint a frames ls pitch hpitch)))
      (rB : MarkingOrder ΓB (fun x : Sol b₂ base₁ =>
        Sol x.toRingHom (AtOrder.joint a frames ls pitch hpitch)))
      (common : ΓB → ringC →+* qbar),
      (∀ j, (common j).comp π = χ.comp (rB.base j).toRingHom) →
    let qa := fun j => Pullback.origin m p₀ χ ((Pullback.fibre m p₀ hm).symm (rA.base j))
    let ma := orderedSheet (D := AtOrder.joint a frames ls pitch hpitch) (N := base₁)
      C.P.zeroPoint χ rA
    let mb := orderedSheet (D := AtOrder.joint a frames ls pitch hpitch) (N := base₁) b₂ χ rB
    ∀ (la : ∀ j, Receiver.Lift k (qa j) (some : X₁ ⊕ Y₁ → Option (X₁ ⊕ Y₁)))
      (lb : ∀ j, Receiver.Lift k (common j) (freeze (X := X₁) (I := Y₁)))
      (τ : qbar →+* ℂ),
      (∀ j, ∃ z ∈ D₁, (τ.comp (common j)).comp (algebraMap A₁ ringC) = z.toRingHom) →
    let PA := fun i j => a.ShotPrice frames ls pitch hpitch (ma i) (f j).i h₀ (f j).hi
      (la (rA.lift i)) π uA ordA ℓA
    let PB := fun i j => a.ShotPrice frames ls pitch hpitch (mb i) (f j).i h₀ (f j).hi
      (lb (rB.lift i)) π uB ordB ℓB
    (∀ i, ∃ paid : (∀ j, PA i j), ∀ j, (paid j).LocalAt τ D₀ (B₁ * κ ^ t₁)) ∧
    (∀ i, ∃ paid : (∀ j, PB i j), ∀ j, (paid j).LocalAt τ D₀ (B₁ * κ ^ t₁)) := by
  filter_upwards [Axes.eventual_pair_price p₁ c₁ N₁ hK hP hD hB ht,
    LocalPrice.below_power 0 hD hB ht] with κ hκ hκ₀
  rw [pow_zero, mul_one] at hκ₀
  refine ⟨hκ₀, ?_⟩
  intro alg F V₂ D₂ _ φ v b U₂ _ a₂ H₂ L₂ weight P₂ y₂ A₂ B₂ _ _ _ _ d E₂ hE
    eA e t err n₂ slot δ hd g hL hI hN hU hn uA uB ls pitch hpitch hdvd h₀ Z band f hcusp hσ
    ℓA ℓB hℓA hℓB ordA ordB hoA hoB
  subst ordA
  subst ordB
  intro ΓA ΓB _ _ _ _ χ b₂ rA rB common hbase qa ma mb la lb τ hτ PA PB
  have := C.P.etale B.ring
  have := cover_etale m base₁ a₁ he
  have hpair (ia : Fin rA.marks) (ib : Fin rB.marks) (j : Z) :
      ∃ (pa : PA ia j) (pb : PB ib j),
        pa.LocalAt τ D₀ (B₁ * κ ^ t₁) ∧ pb.LocalAt τ D₀ (B₁ * κ ^ t₁) := by
    let i := (f j).i
    let W := (a.line i).seedCoords (frames i) b₀
    let va := AtOrder.base a frames ls pitch hpitch (ma ia)
    let vb := AtOrder.base a frames ls pitch hpitch (mb ib)
    let M := a.sampledWireChart frames ls pitch hpitch (ma ia) i h₀ (f j).hi
    let M' := a.sampledWireChart frames ls pitch hpitch (mb ib) i h₀ (f j).hi
    have ea : e d.cusp = M.e := Subtype.ext hcusp
    have eb : e d.cusp = M'.e := Subtype.ext hcusp
    have ha : va = χ.comp (rA.base (rA.lift ia)).toRingHom :=
      orderedSheet_cover C.P.zeroPoint χ rA ia
    have hb : vb = (common (rB.lift ib)).comp π :=
      (orderedSheet_cover b₂ χ rB ib).trans (hbase _).symm
    obtain ⟨wa, wb, hla, hlb, hwa, hwb, hfa, hfb⟩ :=
      bounds i h₀ (f j).hi c₁ hc pitch (hpitch i) hdvd χ
        (rA.base (rA.lift ia)) (common (rB.lift ib))
        va vb ha hb τ (hτ _)
    let lA := la (rA.lift ia)
    let lB := lb (rB.lift ib)
    let π₀ := (π).comp (a.coverBase i)
    obtain ⟨hfitA, hfitB, hsA, hsB⟩ :=
      hκ U₂ weight P₂ y₂ E₂ hE eA e t err n₂ slot δ hd g
        (lA.increments W π₀) (lB.increments W π₀)
        (lA.feasible W π₀) (lB.feasible W π₀) M M' wa wb (fun _ => ∅) (fun _ => ∅)
        τ hL ea eb hσ (by simp) (by simp) (by simp) (by simp) (hfa lA).2 hI hN hU hn
        (hfa lA).1 (hfb lB) hwa hwb
    let pa : PA ia j :=
      ⟨wa, hla, (lA.feasible W π₀).lowest, Radial.slope p₁ c₁ (U₂.rate_nonneg D₂ hL) n₂,
        n₂, fun _ => ∅, hfitA, ea.symm.trans hℓA⟩
    let pb : PB ib j :=
      ⟨wb, hlb, (lB.feasible W π₀).lowest, CompositeHeights.Airy.arch 0 le_rfl,
        n₂, fun _ => ∅, hfitB, eb.symm.trans hℓB⟩
    exact ⟨pa, pb, ⟨hwa, hsA⟩, ⟨hwb, hsB⟩⟩
  choose pa pb hp using hpair
  let ia : Fin rA.marks := ⟨0, rA.marks.pos⟩
  let ib : Fin rB.marks := ⟨0, rB.marks.pos⟩
  exact ⟨fun i => ⟨pa i ib, fun j => (hp i ib j).1⟩,
    fun i => ⟨pb ia i, fun j => (hp ia i j).2⟩⟩

end Pair
end SeedLines
end SectionConjecture.LogBound.TraceCharts

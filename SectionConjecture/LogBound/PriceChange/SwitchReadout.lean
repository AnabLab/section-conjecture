import SectionConjecture.LogBound.CorrectionSlots.PlaybackReadout
import SectionConjecture.LogBound.Coding.PhysicalPlayback
import SectionConjecture.LogBound.PriceChange.PhysicalCodes

/-!
# Finite readouts at the two scalar switches

Pojunction 174–189. At each switch the new columns have zero finite
response. Both comparisons use the full physical layout, including
the polynomial copies.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.Coding.SmallColumns.Table

open Filter Real Scales PriceBounds JointPlan.Centres FactorialColumns
open OAI.NumberTheory.Transcendence Groups PadicSchanuel Encoding EncodingParameters
open OutputJets Components Polynomials Brackets MovingGates.Radial Arith PeriodBounds
open RegisterMatch MarkedWindows MvPolynomial Equations.Jet Polylogarithm
open scoped Classical

variable {K F : Type} [Field K] [Field F] [NumberField F] {V : FI}
  {θ : F} {p : Nat.Primes} {R h : ℕ} {ι : F →+* K} {q : Pair V p θ R}
  {b : Polynomials V q.β R} {T W : FI} {d : ℕ} {hR : 1 < R}
  {sel v : Fin h → V.α} {anchor : Fin h} {a : ℕ} {B : Band} {m : ℕ} {c k : ℝ}
  {E : (FixedColumns.equations V T R).α → MvPolynomial V.α K}
  {x : V.α → PowerSeries F}
  (A : Table ι q b T W d hR sel v anchor a B m c k E x)
  {z : output V → ℂ} {n : ℕ}
  (e : F →ₐ[ℚ] ℂ) (he : z (.inl (.inr ())) = e q.β)
  (base : Base (multiplier p ⌊ramp B k⌋₊ ^ m) (code B true R R k).H z) (hn : n ≤ R)

private def slotReadHom {V : FI} (n : ℕ) (z : output V → ℂ) (R S : ℕ) :
    MonomialWeights (output V) →+ Ambient.Space ℂ (output V) n where
  toFun := slotRead n z R S
  map_zero' := slotRead_zero n z R S
  map_add' := slotRead_add n z R S

local notation "read₀" => slotRead (V := V) n z R (EncodingParameters.K (code B true R R k))
local notation "read₊" => slotReadHom n z R (EncodingParameters.K (code B true R R k))

include he base hn in
/-- Pojunction 174–184. The first switch at shutter two has the same
normalized finite readout as the common code on the full layout. -/
theorem slot_first_switch (hw : z (.inr 4) = 2)
    (o : Bool) (i : ((parameters V T W hR sel anchor).layout (Request h d)).shape.In) :
    read₀ (A.physical.commonCode o i) = read₀ (A.physical.step false o i) :=
  PhysicalTape.read_first_switch A.physical read₊
    (fun j => (A.read_first e he base hn j).1 hw) o i

include he base hn in
/-- Pojunction 184–189. At the second switch the added equation terms
have zero normalized finite response on the full layout. -/
theorem slot_second_switch (hw : z (.inr 4) = 1 + e θ - z (.inr 0))
    (o : Bool) (i : ((parameters V T W hR sel anchor).layout (Request h d)).shape.In) :
    read₀ (A.physical.step false o i) = read₀ (A.physical.step true o i) :=
  PhysicalTape.read_second_switch A.physical read₊
    (fun j => (A.read_second e he base hn j).1 hw) o i

end SectionConjecture.LogBound.Coding.SmallColumns.Table

namespace SectionConjecture.LogBound.Coding.OutputJets

open OAI.NumberTheory.Transcendence MvPolynomial PolyAction Groups
open PadicSchanuel Encoding Polylogarithm
open Equations.Jet JointPlan.Centres
open scoped MvPolynomialNorm

set_option maxHeartbeats 400000 in
/-- At a shutter endpoint, equality of the ordinary reads bounds the difference of the
physical lifts by the sum of their tails (`pojunction.tex`, lines 174–189). -/
theorem physicalLift_pair {V : FI} {R K : ℕ} (hR : 0 < R)
    (w v : MonomialWeights (output V)) (Y z : output V → ℂ) (hy : spin ∘ Y = z)
    (same : slotRead (V := V) R z R K w = slotRead (V := V) R z R K v)
    {k s W : ℝ} (hk : 0 ≤ k) (hW : 0 ≤ W) (half : decay k s 0 ≤ 1 / 2)
    (degree : ∀ m ∈ w.support ∪ v.support, (m.degree : ℝ) ≤ W)
    (dec : ∀ m ∈ w.support ∪ v.support, 0 < m (.inr 2) ∧
      ‖monoEval m z‖ ≤ Real.exp (-(k ^ s / 2 * m (.inr 2)))) (l : output V →₀ ℕ) :
    dist (coeff l (lift R w Y)) (coeff l (lift R v Y)) ≤
      ‖w‖ * (physicalTailCost R W * decay k s K) +
        ‖v‖ * (physicalTailCost R W * decay k s K) := by
  obtain ⟨n, rfl⟩ : ∃ n, R = n + 1 := Nat.exists_eq_succ_of_ne_zero hR.ne'
  subst z
  let y (i : output V) : ℂˣ := Units.mk0 (spin (Y i)) (spin_ne (Y i))
  have hy : spin ∘ Y = fun i => (y i).val := rfl
  let x := slotRead (V := V) (n + 1) (spin ∘ Y) (n + 1) K w
  obtain ⟨p, hp⟩ := Ideal.Quotient.mkₐ_surjective ℂ (idealOfVars (output V) ℂ ^ (n + 1))
    ((logChange n tatePeriodUnit (fun i => some (y i))).symm x)
  let P := p.toMvPowerSeries.truncTotal (n + 1)
  have low : P.totalDegree < n + 1 :=
    MvPowerSeries.totalDegree_truncTotal_lt _ (Nat.succ_ne_zero n)
  have jet : Ambient.proj ℂ (output V) (n + 1) P =
      (logChange n tatePeriodUnit (fun i => some (y i))).symm x := by
    rw [← hp]
    apply jetCoeff_injective
    funext m
    rw [jetCoeff_proj, jetCoeff_proj]
    exact MvPowerSeries.coeff_truncTotal _ m.prop
  have estimate (u : MonomialWeights (output V)) (hs : u.support ⊆ w.support ∪ v.support)
      (read : slotRead (V := V) (n + 1) (spin ∘ Y) (n + 1) K u = x) :
      dist (coeff l (lift (n + 1) u Y)) (coeff l (playbackScale (n + 1) 1 • P)) ≤
        ‖u‖ * (physicalTailCost (n + 1) W * decay k s K) := by
    refine physicalLift_prescribed n K 1 u y Y hy x P low ?_ jet hk hW half
      (fun m hm => degree m (hs hm)) (fun m hm => dec m (hs hm)) l
    simpa only [slotRead, Nat.add_sub_cancel, Nat.cast_one, one_mul, ← hy] using read
  have hw := estimate w Finset.subset_union_left rfl
  have hv := estimate v Finset.subset_union_right same.symm
  rw [dist_comm] at hv
  exact (dist_triangle _ _ _).trans (add_le_add hw hv)

end SectionConjecture.LogBound.Coding.OutputJets

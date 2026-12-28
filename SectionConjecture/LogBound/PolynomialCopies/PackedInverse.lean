import SectionConjecture.LogBound.PolynomialCopies.PackedLevels
import SectionConjecture.LogBound.PolynomialCopies.Effects
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.FlagCalculus

/-!
# Reading the complex scalar filtration on the original registers

Both outputs are tested on the same coefficient vector. All copies of
the polynomial input survive, each with its original index. The extra
top output degree can be omitted on the physical register.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PolynomialCopies

open OAI.NumberTheory.Transcendence PolyAction Matrix MvPolynomial
open OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm
open PeriodBounds.FlagInterpolation (Tape std push mem_std)

private theorem push_unit_mem {J : Type} [Fintype J] [DecidableEq J]
    (g : GL J ℂ) (d : J → ℤ) (k : ℤ) (z : J → ℂ) :
    z ∈ push g.val (std d) k ↔ ∀ i, d i < k → (g⁻¹.val *ᵥ z) i = 0 := by
  rw [← mem_std]
  constructor
  · rintro ⟨v, hv, rfl⟩
    rw [mulVecLin_apply, mulVec_mulVec, Units.inv_mul, one_mulVec]
    exact hv
  · intro hv
    refine ⟨_, hv, ?_⟩
    rw [mulVecLin_apply, mulVec_mulVec, Units.mul_inv, one_mulVec]

variable {I : Type} [Fintype I] [DecidableEq I] (s : Shape) (h : 1 < s.D) (y : s.Y)
    (x : s.S → ℂ) (D : I → s.Pin → ℂ) (z : s.Out → ℂ) (v : s.Q → ℂ)

local notation "T" => model s h y I

/-- The common index tape before packing and before identifying any
of the polynomial copies with a moving coefficient. -/
def modelTape (F : (T).Lifts ℂ) : Tape ℂ (T).Wire :=
  push ((T).model v F).val (std fun j => ((T).idx j : ℤ))

theorem modelTape_mem (F : (T).Lifts ℂ) (k : ℤ) :
    entries s h y x D z ∈ modelTape s h y v F k ↔
      (∀ i (p : s.Pin), ((s.D + p.val.degree : ℕ) : ℤ) < k → recenter s D (-v) i p = 0) ∧
      (∀ j, (s.index j : ℤ) < k → x j = 0) ∧
      ∀ j : s.Out, (j.2.val.degree : ℤ) < k →
        (s.outMat (-v) *ᵥ z + (T).cross F *ᵥ inputs s h y x (recenter s D (-v))) j = 0 := by
  rw [modelTape, push_unit_mem, inverse, ← pack_levels s h y (recenter s D (-v)) k]
  constructor
  · intro read
    exact ⟨fun j => read (.inr (.inr j)), fun j => read (.inr (.inl j)), fun j => read (.inl j)⟩
  · rintro ⟨copy, scalar, out⟩ (j | j | j)
    · exact out j
    · exact scalar j
    · exact copy j

theorem modelTape_mem_short (F : (T).Lifts ℂ) (low : (T).Low F)
    (short : Short s z) (k : ℤ) :
    entries s h y x D z ∈ modelTape s h y v F k ↔
      (∀ i (p : s.Pin), ((s.D + p.val.degree : ℕ) : ℤ) < k → recenter s D (-v) i p = 0) ∧
      (∀ j, (s.index j : ℤ) < k → x j = 0) ∧
      ∀ j : s.Out, j.2.val.degree < s.R → (j.2.val.degree : ℤ) < k →
        (s.outMat (-v) *ᵥ z + (T).cross F *ᵥ inputs s h y x (recenter s D (-v))) j = 0 := by
  rw [modelTape_mem]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun f j _ => f j, ?_⟩
  intro f j hj
  by_cases small : j.2.val.degree < s.R
  · exact f j small hj
  let o := s.outMat (-v) *ᵥ z + (T).cross F *ᵥ inputs s h y x (recenter s D (-v))
  have sh : Short s o := short_add s h y x (recenter s D (-v)) _ low (short_centres s z (-v) short)
  by_contra hn
  have nz : coeff j.2.val (s.outPoly o j.1) ≠ 0 := by
    rw [s.coeff_outPoly]
    exact hn
  exact small ((le_totalDegree (mem_support_iff.mpr nz)).trans_lt (sh j.1))

/-- The polynomial added to each centred output by the actual finite
code. Its coefficients can be compared directly with the displaced
Taylor correction. -/
def liftedEffect (p : s.O → s.S → MonomialWeights s.Q)
    (w : s.O → I → MonomialWeights s.Q) (o : s.O) : MvPolynomial s.Q ℂ :=
  (∑ a, C (x a) * lift (s.index a) (p o a) v) +
    ∑ i, lift s.D (w o i) v * rename s.sel (fromCoeffs (D i))

set_option maxHeartbeats 400000 in
theorem flag_mem_short (p : s.O → s.S → MonomialWeights s.Q)
    (w : s.O → I → MonomialWeights s.Q) (short : Short s z) (k : ℤ) :
    entries s h y x D z ∈ push ((T).flag (code s h y p w) v).val
      (std fun j => ((T).idx j : ℤ)) k ↔
      (∀ i (a : s.Pin), ((s.D + a.val.degree : ℕ) : ℤ) < k → recenter s D (-v) i a = 0) ∧
      (∀ j, (s.index j : ℤ) < k → x j = 0) ∧
      ∀ j : s.Out, j.2.val.degree < s.R → (j.2.val.degree : ℤ) < k →
        coeff j.2.val (translate v (s.outPoly z j.1)) +
          coeff j.2.val (liftedEffect s x (recenter s D (-v)) v p w j.1) = 0 := by
  refine (modelTape_mem_short s h y x D z v _ ((T).low_lifts (code s h y p w) v) short k).trans ?_
  refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun j =>
    forall_congr' fun _ => forall_congr' fun _ => ?_
  rw [Pi.add_apply, complex_effect s h y p w x (recenter s D (-v)) v j,
    ← s.coeff_outPoly (s.outMat (-v) *ᵥ z) j.1 j.2, s.outPoly_outMat, neg_neg] <;> rfl

end SectionConjecture.LogBound.PolynomialCopies

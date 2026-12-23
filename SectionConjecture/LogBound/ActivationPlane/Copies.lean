import SectionConjecture.LogBound.ActivationPlane.Shear

/-!
# Two copies of a real phase test

[A, §F.8] for Appendix A and §23.8. The real square has
two coordinate queries. On each radial band the fee for one
coordinate is exactly the old fee.
-/

namespace SectionConjecture.LogBound.ActivationPlane

noncomputable section

open OAI.NumberTheory.Transcendence
open PeriodBounds CuspComparison LimitStates Schanuel.MovingFlags
open Schanuel.Circuit Schanuel.CAT
open Filter Topology Arena
open scoped Alphabet

local instance : FullBandLaws := FullBandLaws.holds
local instance : FullBand.Core := FullBand.Core.holds

variable [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm}
variable {M : Meter A} {k : ℝ} {cost : ℝ → ℝ}

/-- The two addresses of the tensor square. -/
def pairIndex : Unit ⊕ Unit ≃ Duo where
  toFun := Sum.elim (fun i => (i, false)) (fun i => (i, true))
  invFun x := if x.2 then .inr x.1 else .inl x.1
  left_inv := by rintro (i|i) <;> rfl
  right_inv := by rintro ⟨_, _|_⟩ <;> rfl

/-- Expose the two factors before testing either coordinate. -/
theorem copies (x : StateSpace A t Unit) :
    x.toComplex = (x.tensor x).reindex pairIndex := by
  suffices h : x.toComplex.reindex pairIndex.symm = x.tensor x by
    rw [← h, StateSpace.reindex_symm']
  unfold StateSpace.toComplex StateSpace.power
  rw [StateSpace.reindex_reindex]
  exact StateSpace.pile_pair _ _ (fun _ => rfl) (fun _ => rfl)

omit [A.FlagInterpolation] in
/-- Ignore the left factor just as one can ignore the right
factor in the pinned pack law. -/
theorem right (h : M.Laws k cost) {X Q : Type} [Alphabet Q] (u : ℝ) (x : A X)
    (p : X → Q → ℂ) :
    M.fee u (x ⊠ x) (fun z q => p z.2 q) = M.fee u x p := by
  have e := h.fee_run u (Equiv.prodComm X X) (x ⊠ x) (fun z q => p z.1 q)
  have r : run (Equiv.prodComm X X) (x ⊠ x) = x ⊠ x := run_swap x x
  rw [r, h.pack_left] at e
  exact e.symm

/-- Read either of the two copies on a radial band. -/
theorem cost_eq (h : M.Laws k cost) {Q : Type} [Alphabet Q] (w : Q → ℂ)
    (x : StateSpace A t Unit) (n : ℕ) (j : Duo) :
    M.fee t.u (x.toComplex.rho n) (tone (ask (coordQ j)) w) =
      M.fee t.u (x.rho n) (tone (ask reQ) w) := by
  rw [copies, StateSpace.rho_reindex, StateSpace.rho_tensor]
  unfold DigitBand.stitch
  erw [h.fee_run, h.fee_run]
  rcases j with ⟨⟨⟩, _|_⟩
  · exact h.pack_left _ (x.rho n) (x.rho n) (tone (ask reQ) w)
  · exact right h _ (x.rho n) (tone (ask reQ) w)

variable {α : Type} {B : Batch α} [B.VanishingBatch] {K : LogScale B.U}
variable {m : ∀ i, Meter (B.arena i)} {x : BandFamily B t Unit}

omit [A.FlagInterpolation] [A.Fold] in
/-- Each coordinate of the real square passes with every list
permitted on the full bands, with its own varying ghost. -/
theorem two (hm : AsymptoticMeasurements B.U K.height m) (h : Reads K m x reQ)
    (j : Duo) : Reads K m x.toComplex (coordQ j) := by
  obtain ⟨toll, law⟩ := hm.laws
  intro Q _ w hw hb
  refine (h Q w hw hb).congr' (.of_forall fun p => ?_)
  exact congrArg (fun d : ℝ => d / √(Real.log (K.height p.1)))
    (cost_eq (law p.1) (w p) (x p.1) p.2 j).symm

end
end SectionConjecture.LogBound.ActivationPlane

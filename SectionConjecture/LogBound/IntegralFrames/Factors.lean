import SectionConjecture.LogBound.IntegralFrames.Radical
import SectionConjecture.LogBound.LocalFourier.Factor

/-!
# Use one return group in the two Fourier factors

Lemma 21.5 (`lem:fixD`). The joint sheet and translation
operations live in the pinned return group and act through
the supplied permutation representation.
-/

namespace SectionConjecture.LogBound.IntegralFrames

noncomputable section

open OAI.NumberTheory.Transcendence PadicSchanuel
open Polylogarithm FourierFrames PolyAction HeightBounds.RadicalBounds
open PowerSeries IntegralGerms

variable {N : ℕ} [NeZero N] {s : Shape} {c : s.Code} {i : s.Q}
open LocalWeights LocalWeights.UltrametricAbsoluteValue
open Matrix
variable [UltrametricAbsoluteValue ℂ]
variable {ζ : ℂ} {a : EndpointRoots s c i N}
    (ha : a.Settled ν ζ) (hu : ν (a.r i ^ N) = 1)
    (hζ : IsPrimitiveRoot ζ N) (hN : ν (N : ℂ) = 1)

/-- A product of signed powers of controlled units gives
one integral Taylor coefficient at a time. -/
theorem weight {J : Type} [Fintype J] (f : J → ℂ⟦X⟧ˣ)
    (h : ∀ j, Controlled ultrametric (f j)) (e : J → ℤ) (k : ℕ) :
    ν (coeff k (∏ j, (f j ^ e j).val)) ≤ 1 :=
  bound ultrametric ((integral ultrametric).prod_mem fun j _ => h j (e j)) k

/-- The logarithm translation, indexed in the same subgroup as
the joint corrections. -/
def line : LocalFourier.Factor (s.returns c i (ZMod N)) Unit N where
  move d := ⟨s.trans (Pi.single i (d ())), s.trans_mem_returns c i _⟩
  add d e := by
    apply Subtype.ext
    change s.trans (Pi.single i (d () + e ())) = s.trans _ * s.trans _
    rw [Pi.single_add, Shape.trans_add]
  w _ := (a.expand ζ).v i
  weight := weight _ fun _ => translation ultrametric hN ha hu

/-- One simultaneous projector system for all monomials and
sheet labels of both lists. -/
def letters : LocalFourier.Factor (s.returns c i (ZMod N)) (s.Sheet c i (ZMod N)) N where
  move d := ⟨s.G c i d, s.G_mem_returns c i d⟩
  add d e := Subtype.ext (s.G_add c i d e)
  w := (a.expand ζ).w
  weight := weight _ (sheet ultrametric hN ha hu hζ)

end
end SectionConjecture.LogBound.IntegralFrames

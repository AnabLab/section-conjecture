import SectionConjecture.LogBound.ArcCharts.Split
import SectionConjecture.LogBound.RaySizes.Signal
import SectionConjecture.LogBound.TapTemplates.Lease

/-!
# The five references and their raw squared distances

Sections 16, 19 and 21. These are the actual references of
one position. The raw scale uses the size of the page and the
step of the sampled price system, before any normalization.
-/

namespace SectionConjecture.LogBound.ArcCharts

noncomputable section
open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds
open Nonstandard Grid ValuedLattice DigitWindows Groups
open scoped Alphabet
open Filter Topology
open Flags DigitBlocks ScalarCopy Ranks Realization

variable {h d : ℕ}

open MarkedWires ShortTranslations
open FlagChanges
open OAI.NumberTheory.Transcendence.PadicSchanuel
variable {K : Region} {Z : Systems} {S : Polylogarithm.Shape}


open PolyAction PolynomialFrames
variable {I : Type} [Fintype I] [DecidableEq I] {d₀ : ℕ}

open Matrix RegisterMatch JointFlags NominatedFrames TorusCovariance
open scoped Classical
attribute [local instance] TorusCovariance.Run.fin TorusCovariance.Run.dec

open TerminalFrames LocalWeights
variable [HasFullValueGroup]
    {b : RegisterMatch.Layout Z S I d₀} {i : S.Q} {C : b.shape.Code}
open Tensor Schanuel Schanuel.Presentation Schanuel.ShiftedLattice Filter
open PadicSchanuel.LatticeGeometry
open OAI.Analysis
open scoped ValuedScan

variable {ι : Type}

open EndpointFlags

open Schanuel.Circuit FlagTests TapCoordinates
variable [OperatorBounds] {β : ChargeScale ι} {F : DenseValueField}
    (s : ι → Side) (p : ∀ i, NonarchimedeanPrice ℂ (β.t i))
    {X : Type} [MetricSpace X]
    (a : Position b K C i h d (β.envₚ s p) X)
    (R : Ingress Z K h d) (n : ℕ)

open TapDistances
attribute [local instance] EndpointFlags.Paths.group

omit [OperatorBounds] in
/-- The exact page size gives the rate with no limit error. -/
theorem rate (τ : ι → ℕ) (l : ℕ) (ht : ∀ i, β.step i = VolumeComparison.tick (τ i))
    (hc : ∀ᶠ i in β.U, Fintype.card (a.run.data i).positions.α =
      pageLen (fun j => (τ j).succ) l i) :
    Tendsto (fun j => β.step j ^ 2 * Fintype.card (a.run.data j).positions.α)
      β.U (𝓝 ((2 : ℝ) ^ l)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hc] with i hi
  rw [hi, ht, VolumeComparison.tick_sq, pageLen, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    mul_comm ((↑(τ i).succ : ℝ)⁻¹), mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]

/-- One atlas gives all five actual unshifted references as well
as the five distances required in the arithmetic comparison. -/
theorem bundle {m k T t : ℝ} {l : ℕ} (hs : Split s p a R n)
    (hl : Laced (PriceSystem.frost β F s p))
    (w : FlagTemplateLaws (PriceSystem.frost β F s p))
    (hm : 0 ≤ m) (hu : 0 ≤ k * T * t)
    (hr : Tendsto (fun j => β.step j ^ 2 * Fintype.card (a.run.data j).positions.α)
      β.U (𝓝 ((2 : ℝ) ^ l))) :
    ∃ A : Flags.Atlas (diagram R n).registers.AB X (2 * (n + 4)),
      (∀ j, a.At j (A.ray ((diagram R n).registers.reference j))
        (window (β.envₚ s p) (2 * (n + 4)) m (k * T * t) β.step (step s p)) 0) ∧
      ∀ j, dist A.cold (A.ray ((diagram R n).registers.reference j)) ^ 2 =
        RaySizes.raw k T t l * RaySizes.energy ((diagram R n).registers.reference j)
          (2 * (n + 4)) := by
  have : Finite (diagram R n).registers.AB := inferInstanceAs (Finite (Register Z K))
  have : CAT.Space (a.run.space (β.envₚ s p)) := inferInstanceAs
    (CAT.Space (Room (PriceSystem.frost β F s p) (a.run.labels.prod a.run.sweep.modes)))
  have : CAT.Space X := by
    apply CAT.Geoconvex.of_range _ a.place.symm.isometry
    rw [a.place.symm.surjective.range_eq]
    exact fun _ _ _ _ _ => Set.mem_univ _
  have g := geometry s p a (diagram R n).registers (coordinates s p a R n) hl w hm hu hr
  exact ⟨g.atlas, fun j => at_arc s p a _ _ hl w hm hu hr j (five s p a R n hs j),
    RaySizes.five (diagram R n).registers g⟩

end
end SectionConjecture.LogBound.ArcCharts

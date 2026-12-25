import SectionConjecture.LogBound.EndpointFlags.Flag

/-!
# The four comparisons of taps at the matched endpoint

Section 21, Lemmas 21.4 and 21.5. The ordered registration
of all earlier modes is kept when taking the comparisons
for the restrictions of E, F, V and Λ.
-/

namespace SectionConjecture.LogBound.EndpointFlags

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
variable {K : Region} {Z : Systems} {S : Polylogarithm.Shape} {A : Type} [AddCommGroup A]
    {Y : A} {y : S.Q → ℂˣ}

open PolyAction PolynomialFrames
variable {I : Type} [Fintype I] [DecidableEq I] {d₀ : ℕ}

open Matrix RegisterMatch JointFlags NominatedFrames TorusCovariance
open scoped Classical
attribute [local instance] TorusCovariance.Run.fin TorusCovariance.Run.dec

namespace Modes
variable {b : RegisterMatch.Layout Z S I d₀} {J : Type} [Fintype J]
    {t : Run b.shape (2 ^ K.len)} (e : Modes (K := K) b J t)
variable (R : Ingress Z K h d) (r a c : Chart Z K h S Y y)
    {m j W s : ℕ} {ν : Request h d}
  {x f : PathCoordinates.Mark h (2 ^ (j + m)) Y} {T : A}
  (hx : PathReadings.Paired m j x T ν) (hf : f.root = T)
  (eq : 2 ^ (j + m) = W * 2 ^ K.len) (hw : W ≠ 0)
  (ha : a.path = PathLifts.cut x eq hw (by positivity))
  (hc : c.path = PathLifts.cut f eq hw (by positivity))
  (hlen : ∀ i : ℕ, i ≤ s → Even.cut s K.len (i+1) - Even.cut s K.len i ≤ m)

include hx hf ha hc hlen

/-- The two tap systems use the same schedule. Each quotient
has a change of labels compatible with the one hub permutation
determined by the pair of marked paths. -/
theorem levels (δ : Schedule) (j : Test) (hj : j ≠ .H) :
    let F := e.flag (view b.dup R r a).central s ν j δ
    let G := e.flag (view b.dup R r c).central s (origin h d) j δ
    ∀ l : Fin δ.length, ∃ p : F.Q l ≃ G.Q l,
      ∀ u, p (F.π l u) = G.π l (e.bridge a.torus c.torus (a.raw c) u) := by
  intro F G l
  have h := NominatedFrames.aligned b.dup R r a c (b.others a.torus c.torus)
    hx hf eq hw ha hc hlen
  obtain ⟨p, hp⟩ := h.partitions J j hj (δ.level l)
  refine ⟨p, fun u => ?_⟩
  change p _ = restrict _ (e.read (e.bridge a.torus c.torus (a.raw c) u))
  rw [changed]
  exact hp _

end Modes

end
end SectionConjecture.LogBound.EndpointFlags

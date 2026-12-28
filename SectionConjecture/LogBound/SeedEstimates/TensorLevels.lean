import SectionConjecture.LogBound.SeedEstimates.Rearc
import SectionConjecture.LogBound.MarkedCharts.OrderedHall
import SectionConjecture.LogBound.MarkedCharts.TableLevel

/-!
# The same frame tower at all arithmetic levels of a tensor line

Trmark 155–220. Make the tower choice before specifying the root,
the levels or the point. All five identifications in the table are
taken on the original chart. The zero axis and the horizontal axes
are the very functions used by the analytic disk.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.RootedSweep

open OAI.AlgebraicGeometry.ZilberPink Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open MarkedCharts Matrix Polynomial AlgebraicGeometry

variable {I : Type} [Fintype I] [DecidableEq I] {O : VariationTuple}

theorem tensor_tower {H : Hall} (V : TensorPresentation O I) (f : ∀ j, Pass H (O.U j)) :
    ∃ F : ∀ n : ℕ, Torsor H.A (GL I (ZMod (2 ^ n))),
      (∀ n, LevelTorsors.IsFrameTorsor (composite_integral V f).onAnchorZ n (F n)) ∧
      ∀ (a : ∀ j, Arc (O.B j)) (n : ℕ),
        LevelTorsors.IsFrameTorsor (composite_integral (onArcs V a) f).onAnchorZ n (F n) := by
  let h := composite_integral V f
  choose F full using fun n : ℕ =>
    LevelTorsors.exists_frameTorsor h.onAnchorZ h.continuous_onAnchorZ n
  exact ⟨F, full, fun _ => full⟩

variable {k E T : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [CommRing E] [CommRing T] [IsDomain T] {g : ℕ}
    {f : MvPolynomial (Fin g) k →+* E} {A : RationalChart f}
    {p : E[X] →+* T} {q : T →+* E} (D : MovingChart A p q)
    {σ : k →+* ℂ} {z : E →+* ℂ} {hz : ∀ x : k, z (f (MvPolynomial.C x)) = σ x}
    (L : Cage (D.orderedHall σ z hz)) (cusp : L.cusp)
    {V : TensorPresentation O I} {ports : ∀ j, Pass L.W (O.U j)}
    {F : ∀ n : ℕ, Torsor L.W.A (GL I (ZMod (2 ^ n)))}
    (full : ∀ n, LevelTorsors.IsFrameTorsor (composite_integral V ports).onAnchorZ n (F n))
    {n₀ n : ℕ} (pos : 1 ≤ n₀) (le : n₀ ≤ n) (β : D.R →+* qbar)

local notation "S₀" => D.bottom L 0 (F n₀)
local notation "U₀" => D.coords L 0 (F n₀)

include cusp full pos le in
/-- Keep the coordinate equations together with the algebraic point and
the order used for the marked root. -/
theorem frame_table :
    (U₀).Adapted ∧
    ∃ (M : MarkedChart (S₀)) (a : TableLevel M L (F n)),
      β.comp a.base.toRingHom = M.q ∧ (∀ r, a.base r = r) ∧
      M.e.val = Nat.card (GL I (ZMod (2 ^ n))) ∧
      a.base ((U₀).u 0) = D.ψ X ∧
      (∀ j : Fin g, a.base ((U₀).u j.succ) = D.ψ (C (A.chart (MvPolynomial.X j)))) ∧
      ∀ m (h : m ≤ n), (a.down h).comp a.deck.toMonoidHom = LevelTorsors.reduce h := by
  let : ConnectedSpace (PrimeSpectrum (S₀).C.B) :=
    inferInstanceAs (ConnectedSpace (PrimeSpectrum L.W.A))
  have clear : PuiseuxBounds.Clear L 0 β := by
    intro i hi ne
    exact fun eq => ne (L.injOn_holes β cusp hi eq)
  let a := TableLevel.ordered (S₀) _ pos le (full n₀) (F n) (full n) β clear
  exact ⟨D.adapted L 0 _, _, a, rfl, fun _ => rfl, rfl, rfl, fun _ => rfl,
    fun _ h => a.reduce h⟩

end SectionConjecture.LogBound.SeedEstimates.RootedSweep

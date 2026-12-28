import SectionConjecture.LogBound.GeneratingLine.OrderedProjections
import SectionConjecture.LogBound.MarkedCharts.TableLevel
import OAI.AlgebraicGeometry.ZilberPink.Transport.CombinedSeeds

/-!
# All dyadic levels on one ordered generating line

Trmark 155–220. Use the tensor of the two pulled-back systems in
the order of the detector. Keep the full torsors fixed when choosing
the arithmetic point and the bottom and current levels.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.GeneratingLine.OrderedPair

open MarkedCharts Polynomial Matrix AlgebraicGeometry
open OAI.AlgebraicGeometry.ZilberPink Transport
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds

variable {I : Type} [DecidableEq I] [Fintype I] {F : SeedFamily I}
    {L : IntermediateField ℚ ℂ}
    {k E R : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [CommRing E] [CommRing R] {g : ℕ}
    {f : MvPolynomial (Fin g) k →+* E} {p : E[X] →+* R}
    {q : R →+* E} {z : E →+* ℂ} {J : Type}
    {σ : k →+* ℂ} {hz : ∀ x : k, z (f (MvPolynomial.C x)) = σ x}
    {w : J → E} {c v : Option F.ι ⊕ Option F.ι → L} {b : Option F.ι ⊕ Option F.ι → R}
    {s : Set E} {t : Set R} {P : Formula c v}
    (d : OrderedPair (p := p) (q := q) F.B σ hz w b s t P)

local notation "V₀" => ArithmeticSystem.tensor (F.V.toArithmeticSystem.pull d.legs.left)
  (F.V.toArithmeticSystem.dual.pull d.legs.right)

theorem integral {m : ℕ} (good : F.Ready m) : (V₀).Integral :=
  Tool.tensor.integral (good.good.integral.pull d.legs.left)
    ((Tool.dual.integral good.good.integral good.good.integral).pull d.legs.right)

variable (h : ((F.V.toArithmeticSystem.pull d.legs.left).tensor
  (F.V.toArithmeticSystem.dual.pull d.legs.right)).Integral)

/-- A full frame tower on exactly this punctured line. -/
theorem full_levels :
    ∃ levels : ∀ n : ℕ, Torsor (Cage.W (H := d.hall) d.M.line).A (GL (I × I) (ZMod (2 ^ n))),
      ∀ n, LevelTorsors.IsFrameTorsor h.onAnchorZ n (levels n) := by
  choose levels ok using fun n : ℕ => LevelTorsors.exists_frameTorsor h.onAnchorZ
    h.continuous_onAnchorZ n
  exact ⟨levels, ok⟩

variable {levels : ∀ n : ℕ, Torsor (Cage.W (H := d.hall) d.M.line).A (GL (I × I) (ZMod (2 ^ n)))}
    (full : ∀ n, LevelTorsors.IsFrameTorsor h.onAnchorZ n (levels n))
    {n₀ n : ℕ} (h₀ : 1 ≤ n₀) (hn : n₀ ≤ n) (β : d.M.D.R →+* qbar)

local notation "S" => d.M.D.bottom d.M.line d.M.cusp (levels n₀)

include full h₀ hn in
/-- Along with the chart, retain the given algebraic point and the
identity maps on the base, coordinate, full level and deck group. -/
theorem table_level :
    ∃ (M : MarkedChart (S)) (a : TableLevel M d.M.line (levels n)),
      β.comp a.base.toRingHom = M.q ∧ (∀ f, a.base f = f) ∧
      M.e.val = Nat.card (GL (I × I) (ZMod (2 ^ n))) := by
  let : ConnectedSpace (PrimeSpectrum (S).C.B) :=
    inferInstanceAs (ConnectedSpace (PrimeSpectrum (Cage.W (H := d.hall) d.M.line).A))
  have clear : Clear (S).C (S).c β := by
    intro i hi ne
    have mem : d.M.cusp ∈ d.M.line.holes := d.cusp.symm ▸ d.zero
    have e := ((d.M.line.sep d.M.cusp mem i hi ne).map β).ne_zero
    exact sub_ne_zero.mp ((map_sub β d.M.cusp i) ▸ e)
  exact ⟨_, TableLevel.ordered (S) _ h₀ hn (full n₀) (levels n) (full n) β clear,
    rfl, fun _ => rfl, rfl⟩

end SectionConjecture.LogBound.SeedEstimates.GeneratingLine.OrderedPair

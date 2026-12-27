import SectionConjecture.LogBound.SeedEstimates.PairedColumns
import SectionConjecture.LogBound.MarkedCharts.HallFrames

/-!
# The paired detector with the given tower on the punctured line

The comparison at the algebraic centre in trmark 164–220 uses the
same tower and the same marked point as the comparison on the chart.
The only agreement between the two passes needed for these columns
is equality of their restrictions to the auxiliary section.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.GeneratingLine

open OAI.AlgebraicGeometry.ZilberPink Transport HodgeMetric
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds MarkedSystems Groups Matrix
open SectionConjecture.LogBound.LegendreBlock
open MarkedCharts.HallFrames Diagonal

local instance : Digit := ⟨2, Nat.prime_two⟩

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {ι : Type} [Fintype ι] {B : BoundaryPair E ι}
    {n : Type} [DecidableEq n] [Fintype n]
    {T : Type} [TopologicalSpace T] {P : MarkedLines T} {J : Hall}
    {C : Cage J} {π : T → J.Pt} (p : Placement C P (fun t => (π t).toRingHom))

/-- Use the supplied placement also for lifting the monodromy loops. -/
def placed : Marking P C.W where
  base := {
    toFun z := C.pt (π z.val.1) z.val.2
      (fun i hi => (p.mem _ _).mp z.property ⟨i, hi⟩)
    continuous_toFun := by
      have hp : Continuous π := (Sol.continuous_iff _).mpr p.cont
      apply C.coordsHomeo.isEmbedding.continuous_iff.mpr
      apply continuous_induced_rng.mpr
      change Continuous fun z : ↥P.dom => C.coords (C.pt (π z.val.1) z.val.2 _)
      simp only [C.coords_pt]
      exact (hp.comp continuous_subtype_val.fst).prodMk continuous_subtype_val.snd
  }
  mark := p.mark
  agrees y := by
    apply C.pt_ext
    · refine Eq.trans ?_ (C.ptBase (π (P.base y)) (P.z y)
        (fun i hi => (p.mem _ _).mp (P.loc y).property ⟨i, hi⟩)).symm
      exact Sol.ext (p.base y)
    · rw [p.val]
      exact (C.ptW (π (P.base y)) (P.z y)
        (fun i hi => (p.mem _ _).mp (P.loc y).property ⟨i, hi⟩)).symm

theorem placed_aux (y : P.Y) (hy : y ∈ P.landing) :
    C.originHom.pt (π (P.base y)) = C.W.loc ((placed p).mark y) := by
  apply C.pt_ext
  · apply Sol.ext
    intro u
    change π (P.base y) (C.retraction (algebraMap J.A C.B u)) =
      C.W.loc (p.mark y) (algebraMap J.A C.B u)
    rw [C.retraction_base, p.base]
    rfl
  · change π (P.base y) (C.retraction C.w) = C.W.loc (p.mark y) C.w
    rw [C.retraction_w, p.val]
    exact (p.aux _).trans (show P.z y = P.aux (P.base y) from hy).symm

variable {V : PeriodVariation B n} {f g : Pass C.W B.U}

theorem diagonal_of_section (good : V.Good)
    (eq : g.toHom.comp C.originHom = f.toHom.comp C.originHom) :
    Diagonal (placed p) V f g where
  good := good
  same y hy := by
    rw [g.loc_lift, f.loc_lift, ← placed_aux p y hy]
    exact congrArg (fun h : MarkedSystems.Hom J B.U => h.pt (π (P.base y))) eq

variable [Nonempty n] (D : Diagonal (placed p) V f g)
    (full : ∀ x ∈ P.landing, (placed p).Full (system V f g) x)
    {h : (system V f g).Integral} (F : ArithmeticSystem.TorsorFrame h)
    (cusp : C.cusp) (large : C.large)

/-- The initial comparison for the horizontal columns. Choose the
algebraic notes simultaneously for all embeddings and chart points. -/
theorem placed_notes (eq : g.toHom.comp C.originHom = f.toHom.comp C.originHom)
    (β : J.A →+* qbar) :
    ∃ v : (p.block F (D.marked full) cusp large).Notes,
      ∀ (σ : qbar →+* ℂ) (t : T), (π t).toRingHom = σ.comp β →
        (p.block F (D.marked full) cusp large).MatchesFrame v β σ t
          (p.frames F (D.marked full) cusp large) := by
  let : Countable qbar := show (qbar : Set ℂ).Countable from
    (Algebraic.countable ℚ ℂ).mono (fun _ h => mem_algebraicClosure_iff.mp h)
  obtain ⟨v,hv⟩ := D.columns C.originHom eq F β
  refine ⟨fun m y _ => v m y, ?_⟩
  intro σ t hπ m r _ b y hb hy hr i
  have hi : C.originHom.pt (π t) = C.W.loc ((placed p).mark y) := by
    rw [← hb]
    exact placed_aux p y hy
  change b.val *ᵥ v m r = fun j => ((D.bell false).note () y j : DigitRing m)
  rw [D.bell_note false y hy]
  exact hv m r σ (π t) hπ y hy hi b hr

/-- The chart comparison uses the same Betti changes as the two arms. -/
theorem placed_shown :
    (p.block F (D.marked full) cusp large).ShownOn Set.univ
      (fun t => (π t).toRingHom) (p.frames F (D.marked full) cusp large) :=
  p.shownOn F _ cusp large (fun y z q => D.moveQ y z q _)

end SectionConjecture.LogBound.SeedEstimates.GeneratingLine

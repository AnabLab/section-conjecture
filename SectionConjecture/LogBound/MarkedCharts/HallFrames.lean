import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.BlockData
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.PuncturedLine.Analytic
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.TorsorFrame

/-!
# Marked lines and full level frames on the moving chart

For trmark 164–220 and trcal 193–258 use the universal cover of the
punctured family itself. The frames on this cover compare to the
arithmetic levels on the entire base, including the passive directions.
-/

set_option autoImplicit false

noncomputable section
namespace SectionConjecture.LogBound.MarkedCharts.HallFrames

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds Matrix

local instance : Digit := ⟨2, Nat.prime_two⟩

variable {H : Hall} {I : Type} [DecidableEq I] [Fintype I]

/-- A change over a fixed point acts on the level frame by the reduction
of its integral Betti matrix. -/
theorem change {X : ArithmeticSystem 2 H I} {h : X.Integral}
    (F : ArithmeticSystem.TorsorFrame h) (n : ℕ) (x y : H.Mark)
    (e : H.loc x = H.loc y) (g : GL I ℤ)
    (betti : GeneralLinearGroup.map (algebraMap ℤ ℚ) g = X.shift x y e) :
    (F.T n).push (GeneralLinearGroup.map (Int.castRingHom _) g)
      (F.frame n x).toRingHom = (F.frame n y).toRingHom := by
  have tr : h.trZ x y (H.dock e) = GeneralLinearGroup.map (Int.castRingHom _) g := by
    apply ArithmeticSystem.Integral.up_injective
    rw [h.up_trZ, X.tr_dock, ← betti]
    ext i j : 2
    simp [GeneralLinearGroup.map_apply]
  have red : ArithmeticSystem.toDigitRing n (h.trZ x y (H.dock e)) =
      GeneralLinearGroup.map (Int.castRingHom _) g := by
    rw [tr]
    ext i j : 2
    simp [ArithmeticSystem.toDigitRing, GeneralLinearGroup.map_apply]
  have eq := congrArg Sol.toRingHom (F.tr_frame n x y (H.dock e))
  rw [Torsor.pushSol_toRingHom, red, Hall.dock, Hall.sol_via] at eq
  exact eq

variable (C : Cage H)

/-- Use the marks of the total space for the family of punctured lines. -/
def lines : MarkedLines H.Pt where
  dom := ⟨C.region, C.isOpen_region⟩
  aux x := x C.aux
  aux_cont := Sol.continuous_apply _
  aux_mem x i hi := sub_ne_zero.mp (by
    simpa only [Sol.coe_toRingHom, map_sub] using ((C.clear i hi).map x.toRingHom).ne_zero)
  Y := C.W.Mark
  loc := C.coordsHomeo ∘ C.W.loc
  cover := C.W.covering.homeomorph_comp C.coordsHomeo
  surj := C.coordsHomeo.surjective.comp C.W.surjective

variable {T : Type} [TopologicalSpace T] {P : MarkedLines T}
    {loc : T → H.A →+* ℂ}

/-- Identify the punctures, the auxiliary section and the marks of a
specified line family with the corresponding data on the algebraic chart. -/
structure Placement (P : MarkedLines T) (loc : T → H.A →+* ℂ) where
  cont (r) : Continuous fun t => loc t r
  mem (t z) : z ∈ P.U t ↔ ∀ d : C.holes, z ≠ loc t d
  aux (t) : loc t C.aux = P.aux t
  mark : C(P.Y, C.W.Mark)
  base (y r) : C.W.loc (mark y) (algebraMap H.A C.B r) = loc (P.base y) r
  val (y) : C.W.loc (mark y) C.w = P.z y

/-- The full family uses the original mark at every point. -/
def canonical : Placement C (lines C) (fun t => t.toRingHom) where
  cont _ := Sol.continuous_apply _
  mem _ _ := ⟨fun h i => h i i.property, fun h i hi => h ⟨i, hi⟩⟩
  aux _ := rfl
  mark := ContinuousMap.id _
  base _ _ := rfl
  val _ := rfl

namespace Placement

variable {C} (p : Placement C P loc)

theorem mark_eq (x y : P.Y) (e : P.co x = P.co y) :
    C.W.loc (p.mark x) = C.W.loc (p.mark y) := by
  apply C.pt_ext
  · apply Sol.ext
    intro r
    change C.W.loc (p.mark x) (algebraMap H.A C.B r) =
      C.W.loc (p.mark y) (algebraMap H.A C.B r)
    rw [p.base, p.base, show P.base x = P.base y from congrArg Prod.fst e]
  · rw [p.val, p.val]
    exact congrArg Prod.snd e

variable {X : ArithmeticSystem 2 C.W I} {h : X.Integral}
    (F : ArithmeticSystem.TorsorFrame h) (B : MarkedBlock P I)

/-- The punctures, auxiliary section and tower come from the same line. -/
def block (cusp : C.cusp) (large : C.large) : UnmarkedBlock H.A T where
  I := I
  C := C
  tower := F.toTower
  P := P
  brass := B
  hole i t := loc t i.val
  hyper := large
  cont i := p.cont i
  disjoint t i j e := Subtype.ext (C.injOn_holes (loc t) i.property j.property e)
  centered i t := ⟨fun e => C.injOn_holes (loc t) i.property cusp
    (e.trans (map_zero (loc t)).symm), fun e => by rw [e, map_zero]⟩
  puncturedLine := p.mem

variable (cusp : C.cusp) (large : C.large)

/-- Keep the full frame at each mark on the supplied arithmetic tower. -/
def frames : (p.block F B cusp large).Frames :=
  fun n y => (F.frame n (p.mark y)).toRingHom

/-- The frame comparison holds throughout the base. The comparison
required from the integral block is its rational Betti change. -/
theorem shownOn
    (betti : ∀ x y q, GeneralLinearGroup.map (algebraMap ℤ ℚ) (B.change x y q) =
      X.shift (p.mark x) (p.mark y) (p.mark_eq x y q)) :
    (p.block F B cusp large).ShownOn Set.univ loc (p.frames F B cusp large) where
  hole _ _ _ := rfl
  aux t _ := p.aux t
  lies n y _ := ⟨fun r =>
    ((F.frame n (p.mark y)).commutes (algebraMap H.A C.B r)).trans (p.base y r),
    ((F.frame n (p.mark y)).commutes C.w).trans (p.val y)⟩
  cont n r := ((F.continuous_frame n r).comp p.mark.continuous).continuousOn
  change n x y q _ := change F n _ _ (p.mark_eq x y q) _ (betti x y q)
  lower l y _ := congrArg Sol.toRingHom (F.compat l (p.mark y))

end Placement
end SectionConjecture.LogBound.MarkedCharts.HallFrames

import SectionConjecture.LogBound.MarkedCharts.OrderedLevel

/-!
# The level used by an issued column table

Trmark 155–220. Read the base, punctured line, full finite cover and
deck group in their original coordinates. The ordered chart supplies
all four identifications, including at digit length zero.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.MarkedCharts

open AlgebraicGeometry Matrix
open OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds

variable {A : Type} [CommRing A] {I : Type} [Fintype I] [DecidableEq I]
    {D : PuncturedLineData A} {S : Bottom} {n : ℕ}

/-- Compare the actual issued chart with the selected level of the
original family. The line map identifies both coordinate functions. -/
structure TableLevel (M : MarkedChart S) (D : PuncturedLineData A)
    (F : Torsor D.B (GL I (ZMod (2 ^ n)))) where
  base : S.A ≃+* A
  line : S.C.B →+* D.B
  line_base (f) : line (algebraMap S.A S.C.B f) = algebraMap A D.B (base f)
  coord : line S.C.w = D.w
  read : M.F.A ≃+* F.A
  on_line : read.toRingHom.comp (algebraMap S.C.B M.F.A) = (algebraMap D.B F.A).comp line
  deck : GL I (ZMod (2 ^ n)) ≃* M.G
  push (g) (y : F.A →+* ℂ) :
    M.F.push (deck g) (y.comp read.toRingHom) = (F.push g y).comp read.toRingHom

namespace TableLevel
variable {M : MarkedChart S} {F : Torsor D.B (GL I (ZMod (2 ^ n)))}
    (a : TableLevel M D F)

theorem origin (f : S.A) :
    a.read (Jet.origin S.C M.F f) = algebraMap D.B F.A (algebraMap A D.B (a.base f)) :=
  (RingHom.congr_fun a.on_line _).trans (congrArg (algebraMap D.B F.A) (a.line_base f))

theorem axis : a.read (Jet.coord S.C M.F) = algebraMap D.B F.A D.w :=
  (RingHom.congr_fun a.on_line _).trans (congrArg (algebraMap D.B F.A) a.coord)

def down {m : ℕ} (size : m ≤ n) : M.G →* GL I (ZMod (2 ^ m)) :=
  (LevelTorsors.reduce size).comp a.deck.symm.toMonoidHom

theorem reduce {m : ℕ} (size : m ≤ n) :
    (a.down size).comp a.deck.toMonoidHom = LevelTorsors.reduce size := by
  ext g : 1
  change LevelTorsors.reduce size (a.deck.symm (a.deck g)) = _
  rw [a.deck.symm_apply_apply]

theorem centre (f : A →+* qbar) (h : f = M.q.comp a.base.symm.toRingHom) :
    f.comp a.base.toRingHom = M.q := by
  refine RingHom.ext fun x => ?_
  change f (a.base x) = _
  rw [h]
  exact congrArg M.q (a.base.symm_apply_apply x)

open LevelTorsors

variable (S : Bottom) [ConnectedSpace (PrimeSpectrum S.C.B)] {x : S.C.B →+* ℂ}
    (ρ : EtalePathAction.Line x x →* GL I ℤ_[2]) {b₀ b : ℕ} (h0 : 1 ≤ b₀) (hb : b₀ ≤ b)
    {F₀ : Torsor S.C.B (GL I (ZMod (2 ^ b₀)))} (hF₀ : IsFrameTorsor ρ b₀ F₀)
    (F : Torsor S.C.B (GL I (ZMod (2 ^ b)))) (hF : IsFrameTorsor ρ b F)
    (q : S.A →+* qbar) (clear : Clear S.C S.c q)

/-- The identity identifications come from the original chart itself. -/
def ordered : TableLevel (markedChart S ρ h0 hb hF₀ F hF q clear) S.C F where
  base := RingEquiv.refl _
  line := RingHom.id _
  line_base _ := rfl
  coord := rfl
  read := RingEquiv.refl _
  on_line := rfl
  deck := MulEquiv.refl _
  push := push_deck S ρ h0 hb hF₀ F hF q clear

theorem ordered_centre :
    q.comp (ordered S ρ h0 hb hF₀ F hF q clear).base.toRingHom =
      (markedChart S ρ h0 hb hF₀ F hF q clear).q := rfl

end TableLevel
end SectionConjecture.LogBound.MarkedCharts

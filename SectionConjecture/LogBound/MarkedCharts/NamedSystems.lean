import SectionConjecture.LogBound.MarkedCharts.LevelTorsors
import SectionConjecture.LogBound.TorusCharts.LevelMarkings
import SectionConjecture.LogBound.NominatedFrames.Chart

/-!
# Repeated occurrences in a full geometric frame

Trmark 188–220 and 386–404. At each name choose the identification
of the frame torsor at the reference point once. Carry it along the
chosen path and reduce that frame on every occurrence. The assignments
of names need not be injective or surjective.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.MarkedCharts.LevelTorsors

open AlgebraicGeometry Matrix
open OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open EtalePathAction (Line)

variable {R : Type} [CommRing R] [ConnectedSpace (PrimeSpectrum R)]
  {x y : R →+* ℂ} {b l : ℕ} {I : Type} [Fintype I] [DecidableEq I]
  {ρ : Line x x →* GL I ℤ_[2]} {F : Torsor R (GL I (ZMod (2 ^ b)))}
  (hF : IsFrameTorsor ρ b F) (p : Line x y)

/-- The matrix of a frame at the end of the path in the transported
basis. The identification at the start is the same for all paths. -/
def IsFrameTorsor.matrix : Sol y F.A ≃ GL I (ZMod (2 ^ b)) :=
  (hF.choose.trans (EtalePathAction.sol p)).symm

/-- A loop at the reference acts on the left. -/
theorem IsFrameTorsor.loop (hb : l ≤ b) (g : Line x x) (u : Sol x F.A) :
    reduce hb (hF.matrix p (EtalePathAction.sol (g.trans p) u)) =
      level ρ l g * reduce hb (hF.matrix p (EtalePathAction.sol p u)) := by
  obtain ⟨i, rfl⟩ := hF.choose.surjective u
  rw [EtalePathAction.sol_trans, Equiv.trans_apply, hF.choose_spec.1]
  simp only [matrix, Equiv.symm_trans_apply, Equiv.symm_apply_apply, map_mul, reduce_level]

/-- Changing the frame at the end acts on the right, including
after reducing the transported frame to the band. -/
theorem IsFrameTorsor.right (hb : l ≤ b) (g : GL I (ZMod (2 ^ b))) (u : Sol y F.A) :
    reduce hb (hF.matrix p (u.comp (F.act g).toAlgHom)) =
      reduce hb (hF.matrix p u) * reduce hb g := by
  obtain ⟨i, rfl⟩ := (hF.choose.trans (EtalePathAction.sol p)).surjective u
  rw [Equiv.trans_apply, ← EtalePathAction.sol_comp, hF.choose_spec.2]
  simp only [matrix, Equiv.symm_trans_apply, Equiv.symm_apply_apply, map_mul]

end SectionConjecture.LogBound.MarkedCharts.LevelTorsors

namespace SectionConjecture.LogBound.MarkedCharts

open AlgebraicGeometry Matrix
open OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open EtalePathAction (Line)
open LevelTorsors TorusCharts.LevelMarkings

variable {R : Type} [CommRing R] [ConnectedSpace (PrimeSpectrum R)]
  {x y : R →+* ℂ} {b : ℕ} {J N : Type} (A : J → Type) [∀ j, CommRing (A j)]
  [∀ j, Algebra R (A j)]

/-- The actual system factors among all the covers in a tuple.
Each is identified over the base, before either fibre is chosen.

For character labels in `Smooth.rawSong`, use the dual system at
both the nominated and internal frames. A primal frame with columns
`D` gives the dual frame `D⁻ᵀ`, so `coordinates` on labels acts by
`Dᵀ`. Use the same geometric section in the two descriptions. The
maps of the original diagram are still written in primal frames. -/
structure SystemNames (A : J → Type) [∀ j, CommRing (A j)] [∀ j, Algebra R (A j)]
    (x : R →+* ℂ) (N : Type) (b : ℕ) where
  index : N → J
  size : N → Type
  [finite : ∀ n, Fintype (size n)]
  [decidable : ∀ n, DecidableEq (size n)]
  monodromy : ∀ n, Line x x →* GL (size n) ℤ_[2]
  cover : ∀ n, Torsor R (GL (size n) (ZMod (2 ^ b)))
  full : ∀ n, IsFrameTorsor (monodromy n) b (cover n)
  identify : ∀ n, (cover n).A ≃ₐ[R] A (index n)

namespace SystemNames

attribute [local instance] finite decidable

variable {A} (S : SystemNames A x N b) (p : Line x y)
    (f : Frames A y) {l : ℕ} (hl : l ≤ b)

/-- The marking of the named system in a tuple of all sections. -/
def value (n : N) : GL (S.size n) (ZMod (2 ^ l)) :=
  reduce hl ((S.full n).matrix p ((f (S.index n)).comp (S.identify n).toAlgHom))

/-- Convert reference columns into the coordinates of this frame. -/
def coordinates (n : N) : AddAut (S.size n → ZMod (2 ^ l)) :=
  (GeneralLinearGroup.toLin (S.value p f hl n)).toLinearEquiv.symm.toAddEquiv

variable {D : Type} (name : D → N)

/-- The full direct sum, with a separate summand at every occurrence.
The tuple supplies a single frame per name, including names visited
in more than one summand. -/
def columns : AddAut ((Σ i, S.size (name i)) → ZMod (2 ^ l)) where
  toFun v i := S.coordinates p f hl (name i.1) (fun j => v ⟨i.1, j⟩) i.2
  invFun v i := (S.coordinates p f hl (name i.1)).symm (fun j => v ⟨i.1, j⟩) i.2
  left_inv v := funext fun i => congrFun
    ((S.coordinates p f hl (name i.1)).symm_apply_apply (fun j => v ⟨i.1, j⟩)) i.2
  right_inv v := funext fun i => congrFun
    ((S.coordinates p f hl (name i.1)).apply_symm_apply (fun j => v ⟨i.1, j⟩)) i.2
  map_add' v w := funext fun i => congrFun
    (map_add (S.coordinates p f hl (name i.1)) (fun j => v ⟨i.1, j⟩)
      (fun j => w ⟨i.1, j⟩)) i.2

/-- A transition at a repeated occurrence uses only the two frame
entries at its name, even for two different tuples. -/
theorem transition (g : Frames A y) (v : (Σ i, S.size (name i)) → ZMod (2 ^ l)) (i : D) :
    (fun j => S.columns p g hl name ((S.columns p f hl name).symm v) ⟨i, j⟩) =
      S.coordinates p g hl (name i) ((S.coordinates p f hl (name i)).symm
        (fun j => v ⟨i, j⟩)) := rfl

end SystemNames
end SectionConjecture.LogBound.MarkedCharts

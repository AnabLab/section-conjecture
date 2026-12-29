import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import SectionConjecture.LogBound.PlaneAnchor.CentralPaths

/-!
# The central classes test a change of representative

For C2.14–16 of #2721, trperiod, Lemma `lem:gen`, the columns attached to
the paths need not be identified with the given marking. Injectivity of
the collapse matrix shows that these columns already form a basis.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative.IncidenceSpread

open AlgebraicGeometry CategoryTheory Matrix Module
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies
open Cell Betti

variable {o a B : Type} [Fintype B] [Fintype o] [Fintype a]
  [DecidableEq B] [DecidableEq o] [DecidableEq a]
  {H : Hall} {I : IncidenceSpread H} {M : I.Marked}
  {eo : o → (SFT.base (Sp H.A) ⟶ I.O)} {ea : a → (SFT.base (Sp H.A) ⟶ I.A)}
  {s : H.Mark} {view : I.Z.pt (H.seat (H.loc s)) → (PSpace (Fin 3)).pt ℂ}

local notation "G" => ((o ⊕ a) ⊕ Unit)
local notation "N" => (G ⊕ B ⊕ G)
local notation "seat₀" => H.seat (H.loc s)

/-- The known marking supplies the dimension. The classes compared with
the incidence cone have independent readings on the prescribed loops,
so equality on those classes gives equality on every rational class. -/
theorem Paths.loopValue_eq {p : G → ℤ} {A : Matrix N M.c ℚ}
    (paths : Paths (B := B) (I := I) M eo ea s view p A)
    (m : Marking H M.c (single I.Z) 1)
    {x y : I.Z.pt seat₀} {γ : Path x x} {δ : Path y y}
    (h : ∀ (u : (Cell.cone I.cone).HB seat₀ ℚ 1) (w : (single I.Z).HB seat₀ ℚ 1),
      I.SameClass s u w →
      loopValue γ (singleB seat₀ ℚ 1 I.Z w) = loopValue δ (singleB seat₀ ℚ 1 I.Z w))
    (w : cohom ℚ (I.Z.pt seat₀) 1) :
    loopValue γ w = loopValue δ w := by
  let v := fun k => singleB seat₀ ℚ 1 I.Z (paths.m₀ k)
  have hi : LinearIndependent ℚ v := by
    refine Fintype.linearIndependent_iff.mpr fun u hu i => ?_
    have hz : A *ᵥ u = 0 := by
      funext j
      change (∑ k, A j k * u k) = 0
      rcases j with j | j
      · simp [paths.waist]
      · have he := congrArg (loopValue (paths.γ j)) hu
        rw [map_sum, map_zero] at he
        refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) he
        rw [loopValue_smul, smul_eq_mul, mul_comm (A (.inr j) k), paths.read]
    exact congrFun (paths.inj (hz.trans (Matrix.mulVec_zero A).symm)) i
  let b := (m.b s).map (singleB seat₀ ℚ 1 I.Z)
  have : FiniteDimensional ℚ (cohom ℚ (I.Z.pt seat₀) 1) := Module.Finite.of_basis b
  let e := basisOfLinearIndependentOfCardEqFinrank' v hi (finrank_eq_card_basis b).symm
  rw [← e.sum_repr w, map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : e k = v k :=
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' v hi (finrank_eq_card_basis b).symm) k
  rw [loopValue_smul, loopValue_smul, hk]
  exact congrArg (fun q : ℚ => e.repr w k • q) (h _ _ (paths.agrees k))

end SectionConjecture.LogBound.PlaneAnchor.Relative.IncidenceSpread

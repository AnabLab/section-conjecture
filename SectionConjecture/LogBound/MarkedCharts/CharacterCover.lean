import SectionConjecture.LogBound.MarkedCharts.NamedSystems

/-!
# Character bases on the original level torsor

Trmark 338–371. Use the same geometric fibre with the contragredient
action on both loops and frame changes. Align the reference identifications
once over the base. Then every transport reads the inverse transpose
of the original frame, including after reduction to a shorter band.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.MarkedCharts.LevelTorsors

open AlgebraicGeometry Matrix
open OAI.NumberTheory.Transcendence Groups
open PeriodBounds MarkedSystems
open EtalePathAction (Line)

variable {R : Type} [CommRing R] {x : R →+* ℂ}
    {b l : ℕ} {I : Type} [Fintype I] [DecidableEq I]
    {ρ : Line x x →* GL I ℤ_[2]} {F : Torsor R (GL I (ZMod (2 ^ b)))}

/-- Reduction of a character frame is dual to reduction of the primal frame. -/
theorem reduce_dual (hl : l ≤ b) (D : GL I (ZMod (2 ^ b))) :
    reduce hl (glDual D) = glDual (reduce hl D) := rfl

/-- Use the same algebra with the right action reindexed. -/
def characterCover (F : Torsor R (GL I (ZMod (2 ^ b)))) :
    Torsor R (GL I (ZMod (2 ^ b))) where
  A := F.A
  act := F.act.comp glDual
  nonempty := F.nonempty
  unique u v w := by
    obtain ⟨g, h, hu⟩ := F.unique u v w
    refine ⟨glDual g, ?_, fun j hj => ?_⟩
    · exact h
    · exact congrArg glDual (hu (glDual j) hj)

variable [ConnectedSpace (PrimeSpectrum R)] (hF : IsFrameTorsor ρ b F)

include hF in
/-- Both group actions use the same change of coordinates. -/
theorem IsFrameTorsor.character :
    IsFrameTorsor (glDual.comp ρ) b (characterCover F) := by
  let e : GL I (ZMod (2 ^ b)) ≃ GL I (ZMod (2 ^ b)) :=
    ⟨glDual, glDual, glDual_glDual, glDual_glDual⟩
  refine ⟨e.trans hF.choose, ?_, ?_⟩
  · intro g i
    change EtalePathAction.sol g (hF.choose (glDual i)) =
      hF.choose (glDual (glDual (level ρ b g) * i))
    rw [map_mul, glDual_glDual, hF.choose_spec.1]
  · intro g i
    change (hF.choose (glDual i)).comp (F.act (glDual g)).toAlgHom = hF.choose (glDual (i * g))
    rw [map_mul, hF.choose_spec.2]

/-- Match the two reference identifications over the base. Existence of
a frame torsor does not fix its coordinates. The isomorphism is chosen
before any lift, path, level cut or occurrence of the named system. -/
theorem IsFrameTorsor.character_iso :
    ∃ φ : (characterCover F).A ≃ₐ[R] F.A, ∀ {y : R →+* ℂ} (p : Line x y)
      (u : Sol y F.A), hF.character.matrix p (u.comp φ.toAlgHom) = glDual (hF.matrix p u) := by
  let e : GL I (ZMod (2 ^ b)) ≃ GL I (ZMod (2 ^ b)) :=
    ⟨glDual, glDual, glDual_glDual, glDual_glDual⟩
  let a := (hF.choose.symm.trans e).trans hF.character.choose
  have equiv (g : Line x x) (u : Sol x F.A) :
      EtalePathAction.sol g (a u) = a (EtalePathAction.sol g u) := by
    obtain ⟨i, rfl⟩ := hF.choose.surjective u
    simp only [a, Equiv.trans_apply, Equiv.symm_apply_apply,
      hF.choose_spec.1, hF.character.choose_spec.1]
    exact congrArg hF.character.choose (map_mul glDual (level ρ b g) i).symm
  obtain ⟨φ, hφ⟩ := EtalePathAction.full_iso a equiv
  refine ⟨φ, ?_⟩
  intro y p u
  obtain ⟨i, rfl⟩ := (hF.choose.trans (EtalePathAction.sol p)).surjective u
  rw [Equiv.trans_apply, ← EtalePathAction.sol_comp, hφ]
  simp only [matrix, a, Equiv.symm_trans_apply, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

/-- Aligning the reference frames intertwines the right actions
on the algebras over the base. -/
theorem IsFrameTorsor.character_act (g : GL I (ZMod (2 ^ b))) :
    let φ := hF.character_iso.choose
    (F.act g).toAlgHom.comp φ.toAlgHom =
      φ.toAlgHom.comp ((characterCover F).act (glDual g)).toAlgHom := by
  intro φ
  have right {F : Torsor R (GL I (ZMod (2 ^ b)))} {ρ : Line x x →* GL I ℤ_[2]}
      (h : IsFrameTorsor ρ b F) (u : Sol x F.A) (j : GL I (ZMod (2 ^ b))) :
      h.matrix 1 (u.comp (F.act j).toAlgHom) = h.matrix 1 u * j := by
    obtain ⟨z, rfl⟩ := (h.choose.trans (EtalePathAction.sol 1)).surjective u
    rw [Equiv.trans_apply, ← EtalePathAction.sol_comp, h.choose_spec.2]
    simp only [matrix, Equiv.symm_trans_apply, Equiv.symm_apply_apply]
  apply EtalePathAction.faithful (x := x)
  intro u
  apply (hF.character.matrix 1).injective
  change hF.character.matrix 1 ((u.comp (F.act g).toAlgHom).comp φ.toAlgHom) =
    hF.character.matrix 1 ((u.comp φ.toAlgHom).comp
      ((characterCover F).act (glDual g)).toAlgHom)
  unfold φ
  rw [hF.character_iso.choose_spec, right, right, hF.character_iso.choose_spec, map_mul]

end SectionConjecture.LogBound.MarkedCharts.LevelTorsors

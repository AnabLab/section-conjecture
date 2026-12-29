import SectionConjecture.LogBound.Division.Fractions
import SectionConjecture.LogBound.Division.Multiplication

/-!
# Coordinates for the vector extension on the origin chart

Trperiod 779–815. A point over a ring consists locally of a point
of the base chart and a vertical vector. On the open of the
addition law these coordinates add by the given cocycle.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.FormalExtension

noncomputable section

open SAV AV Vertical Vertical.Family Division
open scoped TensorProduct

variable {k : Type} [Field k] {G : AbVar k} {O : OriginChart G} {n : ℕ}
  {V : Family G n} (s : V.Normalized O)
  {R S : Type} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]

/-- Section and fibre coordinates over an arbitrary algebra. -/
def split (x : O.R →ₐ[k] R) (v : Fin n → R) : V.B R :=
  V.map x s.val + V.ι R v

theorem map_split (x : O.R →ₐ[k] R) (v : Fin n → R) (φ : R →ₐ[k] S) :
    V.map φ (split s x v) = split s (φ.comp x) (φ ∘ v) := by
  rw [split, map_add, V.comp, V.vector, split]

theorem split_inj {x y : O.R →ₐ[k] R} {v w : Fin n → R}
    (h : split s x v = split s y w) : x = y ∧ v = w := by
  have hp := congrArg (V.π R) h
  simp only [split, map_add, V.project_vector, add_zero, V.project, s.proj] at hp
  have he := Division.Infinitesimal.injective O (f := x) (g := y) hp
  subst y
  exact ⟨rfl, V.injective R (add_left_cancel h)⟩

@[simp] theorem split_zero : split s O.origin 0 = 0 := by
  rw [split, s.zero, map_zero, zero_add]

/-- Joint evaluation of the two chart arguments. -/
def both (x y : O.R →ₐ[k] R) : (O.R ⊗[k] O.R) →ₐ[k] R :=
  Algebra.TensorProduct.lift x y (fun _ _ => Commute.all _ _)

open Algebra.TensorProduct

@[simp] theorem both_left (x y : O.R →ₐ[k] R) :
    (both (O := O) x y).comp includeLeft = x := by
  ext r
  change both (O := O) x y (r ⊗ₜ[k] 1) = _
  rw [both, lift_tmul, map_one, mul_one]

@[simp] theorem both_right (x y : O.R →ₐ[k] R) :
    (both (O := O) x y).comp includeRight = y := by
  ext r
  change both (O := O) x y (1 ⊗ₜ[k] r) = _
  rw [both, lift_tmul, map_one, one_mul]

theorem map_both (x y : O.R →ₐ[k] R) (φ : R →ₐ[k] S) :
    φ.comp (both (O := O) x y) = both (O := O) (φ.comp x) (φ.comp y) := by
  refine AlgHom.ext fun r => ?_
  induction r using TensorProduct.inductionOn with
  | tmul a b => simp only [AlgHom.comp_apply, both, lift_tmul, map_mul]
  | add a b ha hb => rw [map_add, map_add, ha, hb]

variable {L : Type} [NormedField L] [Algebra k L] {s} (q : Law s L)

theorem add_split (x y : O.R →ₐ[k] R) (v w : Fin n → R)
    (h : IsUnit (both (O := O) x y q.den)) :
    let e := Fractions.lift q.den (both (O := O) x y) h
    split s x v + split s y w = split s (e.comp q.sum) (v + w + e ∘ q.values) := by
  let e := Fractions.lift q.den (both (O := O) x y) h
  let i := IsScalarTower.toAlgHom k (O.R ⊗[k] O.R) (Localization.Away q.den)
  have hi : e.comp i = both (O := O) x y := Fractions.lift_comp _ _ _
  have he := congrArg (V.map e) q.equation
  change V.map e (V.ι _ q.values) = V.map e (V.map (i.comp includeLeft) s.val +
    V.map (i.comp includeRight) s.val - V.map q.sum s.val) at he
  rw [V.vector, map_sub, map_add, V.comp, V.comp, V.comp,
    ← AlgHom.comp_assoc, ← AlgHom.comp_assoc e i, hi, both_left, both_right] at he
  dsimp only [split]
  rw [map_add, map_add, he]
  abel

end
end SectionConjecture.LogBound.FormalExtension

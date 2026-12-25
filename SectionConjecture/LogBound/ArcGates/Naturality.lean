import SectionConjecture.LogBound.ScalarGates.Taylor

/-!
# The Taylor gates commute with ring homomorphisms

Bridge item (1) for the arc gates (`#542`, R5). The gates are matrices over the Puiseux
series. At a receiver one evaluates them (a ring homomorphism on the convergent series),
and one may then embed the receiving field into `ℂ` (`LocalUltralimit.ι`). Both steps are
ring homomorphisms `f`, and the gate built from the data commutes with them: the image of
the gate is the gate of the images.

* `recentre_map`: the re-expansion matrix of `x = γ + s y`.
* `taylorGate_map`, `centreGate_map`: the gates, with `PowerSeries.map f` on the expansions
  and `Units.map f` on the centres.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.ScalarGates

open scoped Kronecker
open OAI.NumberTheory.Transcendence (jetMat jetMat_map)

variable {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)

/-- The re-expansion of `x = γ + s y` commutes with a ring homomorphism. -/
theorem recentre_map (D : ℕ) (γ s : R) :
    (recentre D γ s).map f = recentre D (f γ) (f s) := by
  ext i j
  simp only [Matrix.map_apply, recentre_apply, map_mul, map_pow, map_natCast]

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

/-- The image of a Taylor gate is the Taylor gate of the images. -/
theorem taylorGate_map (D : ℕ) (Φ Ψ : Matrix Λ Λ (PowerSeries R)) (γ s : R) :
    (taylorGate D Φ Ψ γ s).map f =
      taylorGate D (Φ.map (PowerSeries.map f)) (Ψ.map (PowerSeries.map f)) (f γ) (f s) := by
  have hk : ((1 : Matrix Λ Λ R) ⊗ₖ recentre D γ s).map f =
      (1 : Matrix Λ Λ S) ⊗ₖ recentre D (f γ) (f s) := by
    ext ⟨a, i⟩ ⟨b, j⟩
    simp only [Matrix.map_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, ← recentre_map f]
    split_ifs <;> simp
  rw [taylorGate, taylorGate, Matrix.map_mul, Matrix.map_mul, hk, jetMat_map, jetMat_map]

/-- The image of the gate between two unit centres is the gate between their images. -/
theorem centreGate_map (D : ℕ) (Φ Ψ : Matrix Λ Λ (PowerSeries R)) (α β : Rˣ) :
    (centreGate D Φ Ψ α β).map f =
      centreGate D (Φ.map (PowerSeries.map f)) (Ψ.map (PowerSeries.map f))
        (Units.map f.toMonoidHom α) (Units.map f.toMonoidHom β) := by
  rw [centreGate, centreGate, taylorGate_map]
  simp only [Units.val_mul, Units.coe_map, Units.coe_map_inv, map_sub, map_mul, map_one,
    MonoidHom.coe_coe, RingHom.toMonoidHom_eq_coe]

end SectionConjecture.LogBound.ScalarGates

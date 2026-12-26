import SectionConjecture.LogBound.PlaneAnchor.NeckPaths
import SectionConjecture.LogBound.PlaneAnchor.PlacedCylinder

/-!
# The affine readings of the three paths in one closed neck

Use the same paths for the signed Betti turn and the equation in affine
coordinates. The affine coordinate functions only need to recover points
in the closed patch.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Node.Chart.Cylinder

open OAI.NumberTheory.Transcendence.Betti
open scoped unitInterval

variable {S G T : Type} [TopologicalSpace T] {C : Chart S G} {F : Pencil S G}
  {y : S × G × ℂ} {u v L : ℂ}

/-- At every choice of logarithm the new crossing adds the initial waist,
with the path coordinates read through the original inverse plane chart. -/
theorem paths (m : C.Cylinder F y u v (neck u v L)) (j : C(F.fibre y, T))
    (x : T → ℂ × ℂ) (hx : ∀ z : F.fibre y, z.val ∈ C.patch F y u v → x (j z) = z.val) :
    let f := m.place j
    ∃ p q : Path (f (0, 1)) (f (1, 1)), ∃ w : Path (f (0, 1)) (f (0, 1)),
      (∀ t : I, x (p t) = C.xy (y, traverse u v L t)) ∧
      (∀ t : I, x (q t) = C.xy (y, traverse u v (L + spin) t)) ∧
      (∀ t : I, x (w t) = C.xy (y, traverse u (v * Complex.exp L) spin t)) ∧
      ∀ {A : Type} [AddCommGroup A] {c : (cochain A T).E 1},
        (cochain A T).Cycle c → pathEval q c = pathEval p c + pathEval w c :=
  neck_paths u v L x (fun z => C.xy (y, z)) (m.place j) (m.read j x hx)

end SectionConjecture.LogBound.PlaneAnchor.Node.Chart.Cylinder

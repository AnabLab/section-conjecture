import OAI.AlgebraicGeometry.ZilberPink.Transport.TensorVariation.Products
import OAI.AlgebraicGeometry.ZilberPink.Transport.TensorVariation.Constant
import OAI.AlgebraicGeometry.ZilberPink.Transport.TensorVariation.TensorExcitation

/-!
# Duality in an ordinary tensor presentation

The flag and pairing identities follow by evaluating at a mark with the
identity binary transport. We also compare the actual transports and
integral shifts, so the identities hold for the whole presentation.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink.Transport
open OAI.NumberTheory.Transcendence Groups VariationTuple

variable {O P : VariationTuple} {n m : Type}
    [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]

private theorem presentation_ext {V W : TensorPresentation O n}
    (b : V.B = W.B) (f : ∀ x, V.F x = W.F x)
    (t : ∀ x y (p : O.Route x y), V.tr p = W.tr p)
    (s : ∀ x y (e : O.Same x y), V.shift e = W.shift e) : V = W := by
  have hf := funext f
  have ht : @V.tr = @W.tr := by funext x y p; exact t x y p
  have hs : @V.shift = @W.shift := by funext x y e; exact s x y e
  cases V
  cases W
  congr

private def fibre (V : TensorPresentation O n) (x : O.Mark) : Smooth n :=
  ⟨V.F x, V.B, 1⟩

private theorem fibre_regular (V : TensorPresentation O n) (x : O.Mark) :
    (fibre V x).Regular := ⟨V.positive x, 1, map_one _⟩

theorem presentation_dual_dual (V : TensorPresentation O n) : V.dual.dual = V := by
  refine presentation_ext ?_ (fun x => ?_) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  · exact congrArg Smooth.B (Smooth.dual_dual (fibre V O.cp))
  · exact congrArg Smooth.F (Smooth.dual_dual (fibre V x))

theorem presentation_dual_tensor (V : TensorPresentation O n) (W : TensorPresentation P m) :
    (V.tensor W).dual = V.dual.tensor W.dual := by
  have h (x : O.Mark) (y : P.Mark) := Smooth.dual_tensor (fibre V x) (fibre W y)
    (fibre_regular V x) (fibre_regular W y)
  refine presentation_ext ?_ (fun x => ?_)
    (fun _ _ _ => glDual_glTens ..) (fun _ _ _ => glDual_glTens ..)
  · exact congrArg Smooth.B (h O.cp P.cp)
  · exact congrArg Smooth.F (h x.l x.r)

theorem presentation_dual_unit (n : Type) [DecidableEq n] [Fintype n] :
    (TensorPresentation.unit VariationTuple.empty n).dual =
      TensorPresentation.unit VariationTuple.empty n := by
  refine presentation_ext ?_ (fun _ => ?_)
    (fun _ _ _ => map_one glDual) (fun _ _ _ => map_one glDual)
  · exact congrArg Smooth.B Smooth.dual_unit
  · exact congrArg Smooth.F Smooth.dual_unit

theorem presentation_dual_front {d : ℕ} {f : SeedFamily n} (r : f.Ready d) (a b : Arc f.B) :
    (r.front a b).dual = r.back a b := by
  rw [SeedFamily.Ready.front, presentation_dual_tensor, presentation_dual_dual]

theorem presentation_dual_back {d : ℕ} {f : SeedFamily n} (r : f.Ready d) (a b : Arc f.B) :
    (r.back a b).dual = r.front a b := by
  rw [← presentation_dual_front, presentation_dual_dual]

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

import SectionConjecture.AbelianVarieties.Cube.Algebra
import OAI.NumberTheory.ShaAV.Statement.AbVar
import Mathlib.AlgebraicGeometry.Group.Smooth

/-!
# Abelian varieties satisfy the hypotheses of the theorem of the cube

* An abelian variety `A` over a field `k` (`SAV.AbVar`: proper, geometrically integral group
  scheme) is smooth (Mathlib's `smooth_of_grpObj`) and geometrically connected.
* Its base change `bc A` to an algebraic closure of `k` is a proper smooth geometrically
  connected commutative group over an algebraically closed field, so the theorem of the
  cube (`SectionConjecture.AV.CubeAlgebra`) applies to it.
-/

open CategoryTheory Limits AlgebraicGeometry SAV
open scoped MonObj

namespace SectionConjecture.AV.AbVarBC

variable {k : Type} [Field k] (A : AbVar k)

instance grpObj_mk : GrpObj (Over.mk A.sch.hom) := inferInstanceAs (GrpObj A.sch)

instance isCommMonObj_mk : IsCommMonObj (Over.mk A.sch.hom) :=
  inferInstanceAs (IsCommMonObj A.sch)

instance smooth : Smooth A.sch.hom := smooth_of_grpObj A.sch.hom

instance geometricallyConnected : GeometricallyConnected A.sch.hom :=
  ⟨fun _ _ y _ fst snd h => by
    have := GeometricallyIrreducible.geometrically_irreducibleSpace (f := A.sch.hom) y fst snd h
    infer_instance⟩

/-- The structure map of an algebraic closure of `k`. -/
noncomputable abbrev bcMap (k : Type) [Field k] :
    Spec (.of (AlgebraicClosure k)) ⟶ Spec (.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k)))

/-- The base change of `A` to an algebraic closure of `k`. -/
noncomputable abbrev bc : Over (Spec (.of (AlgebraicClosure k))) :=
  Over.mk (pullback.snd A.sch.hom (bcMap k))

noncomputable instance : GrpObj (bc A) := Over.grpObjMkPullbackSnd

instance : IsCommMonObj (bc A) := Over.isCommMonObj_mk_pullbackSnd

instance : IsProper (bc A).hom := by
  change IsProper (pullback.snd A.sch.hom (bcMap k))
  infer_instance

instance : Smooth (bc A).hom := by
  change Smooth (pullback.snd A.sch.hom (bcMap k))
  infer_instance

instance : GeometricallyConnected (bc A).hom := by
  change GeometricallyConnected (pullback.snd A.sch.hom (bcMap k))
  infer_instance

end SectionConjecture.AV.AbVarBC

import OAI.NumberTheory.ShaAV.Statement.AbVar
import TauCeti.AlgebraicGeometry.AbelianVariety.TangentSpace
import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Basic

/-!
# Bridge between openai/math's `SAV.AbVar` and TauCeti's `AbelianVariety`

Both structures bundle a proper, geometrically integral group object over `Spec k`. TauCeti's
version has the larger API: dimension, homomorphisms, base change, isogenies, products and the
tangent space (with `finrank_tangentSpace_eq_dim`). openai/math's version carries Mordell–Weil,
Selmer groups and finiteness of Sha. The two conversions below are mutually inverse.
-/

namespace SectionConjecture

open AlgebraicGeometry

variable {k : Type} [Field k]

/-- An openai/math abelian variety as a TauCeti abelian variety. -/
def _root_.SAV.AbVar.toTC (A : SAV.AbVar k) : TauCeti.AlgebraicGeometry.AbelianVariety k where
  toOver := A.sch
  grpObj := A.group
  isProper := A.proper
  geometricallyIntegral := A.integral

/-- A TauCeti abelian variety as an openai/math abelian variety. -/
def ofTC (A : TauCeti.AlgebraicGeometry.AbelianVariety k) : SAV.AbVar k where
  sch := A.toOver

@[simp] theorem ofTC_toTC (A : SAV.AbVar k) : ofTC A.toTC = A := rfl

@[simp] theorem toTC_ofTC (A : TauCeti.AlgebraicGeometry.AbelianVariety k) :
    (ofTC A).toTC = A := rfl

/-- The dimension of an openai/math abelian variety, via TauCeti. -/
noncomputable abbrev _root_.SAV.AbVar.dim (A : SAV.AbVar k) : WithBot ℕ∞ := A.toTC.dim

end SectionConjecture

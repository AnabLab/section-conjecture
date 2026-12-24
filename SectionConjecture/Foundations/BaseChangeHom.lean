import SectionConjecture.Foundations.AbVarBaseChange
import SectionConjecture.Foundations.AbVarProduct
import SectionConjecture.Foundations.LogHom

/-!
# Base change of homomorphisms of abelian varieties

A homomorphism `h : A → B` of abelian varieties over `K` gives a homomorphism `h_k : A_k → B_k`
over a field extension `k/K`, the pullback of `h` along `Spec k → Spec K` (`baseChangeHom`).
Under the identification `A_k(L) = A(L)` of the points over a `k`-algebra `L`
(`baseChangePointEquiv`), `h_k` acts on points as `h` (`baseChangePointEquiv_homPoint`).

Used for the norms `π_* : J_n → J_b` of the descended tower, pulled back to the original field
(draft §5, cuttest.tex l.64–70).
-/

open CategoryTheory AlgebraicGeometry Limits SAV
open scoped MonObj CategoryTheory.Obj

namespace SectionConjecture.AV

noncomputable section

variable {K k : Type} [Field K] [Field k] [Algebra K k] {A B : AbVar K} (h : A.sch ⟶ B.sch)

/-- The base change `h_k : A_k → B_k` of a morphism `h : A → B` along a field extension `k/K`. -/
def baseChangeHom : (A.baseChange k).sch ⟶ (B.baseChange k).sch :=
  (Over.pullback (baseMap K k)).map h

instance isMonHom_baseChangeHom [IsMonHom h] : IsMonHom (baseChangeHom (k := k) h) :=
  inferInstanceAs (IsMonHom ((Over.pullback (baseMap K k)).map h))

/-- The base change of a homomorphism acts on points as the homomorphism. -/
theorem baseChangePointEquiv_homPoint [IsMonHom h] (L : Type) [CommRing L] [Algebra K L]
    [Algebra k L] [IsScalarTower K k L] (x : (A.baseChange k).Point L) :
    baseChangePointEquiv B L (homPoint (baseChangeHom (k := k) h) L x) =
      homPoint h L (baseChangePointEquiv A L x) := by
  apply Additive.toMul.injective
  apply Over.OverMorphism.ext
  rw [baseChangePointEquiv_left]
  change ((Additive.toMul x).left ≫ (baseChangeHom (k := k) h).left) ≫
      pullback.fst B.sch.hom (baseMap K k) =
    (Additive.toMul (baseChangePointEquiv A L x)).left ≫ h.left
  rw [baseChangePointEquiv_left]
  have key : (baseChangeHom (k := k) h).left ≫ pullback.fst B.sch.hom (baseMap K k) =
      pullback.fst A.sch.hom (baseMap K k) ≫ h.left :=
    pullback.lift_fst _ _ _
  exact (Category.assoc _ _ _).trans ((congrArg _ key).trans (Category.assoc _ _ _).symm)

end

end SectionConjecture.AV

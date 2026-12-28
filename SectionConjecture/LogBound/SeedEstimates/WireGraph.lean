import OAI.AlgebraicGeometry.ZilberPink.Grid.Wire.Products

/-!
# Reading the ordered finite relation on the measured wires

Trmark 298–318 and basischange 70–105. The relation is named by a
finite instruction. Its reading on a measured wire may use another
presentation of the two underlying types.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds
open Nonstandard Grid Wire
open DigitWindows (PairedData)

section
variable [M : World]

/-- The same homomorphism in possibly different presentations. -/
def SameHom {U V A B : Wire} (f : Hom U V) (g : Hom A B) : Prop :=
  ☆(HEq ⬡f ⬡g)

/-- The ordinary relation, read on the specified input and output wires. -/
def WireGraph {U V : Wire} (g : ★(U.W → V.W → Prop))
    {A B : Wire} (R : A.E → B.E → Prop) : Prop :=
  ∃ h : ★(A.W → B.W → Prop),
    ☆((⟨⬡A,⬡B,⬡h⟩ : Σ X Y : PairedData, X.W → Y.W → Prop) = ⟨⬡U,⬡V,⬡g⟩) ∧
    ∀ x y, R x y ↔ ☆(h x y)

end

class GraphKit (M : World) : Prop where
  reset : ∀ {A U : Wire} (f : Hom U U) (F : Hom A A), A = U → SameHom F f →
      WireGraph (U := U.prod U) (V := U)
        ☆(fun (z : U.W × U.W) (r : U.W) => z.1 = r ∧ z.2 = f r)
        (A := A.prod A) (B := A)
        (fun z r => Hom.fst _ _ z = r ∧ Hom.snd _ _ z = F r)
  row : ∀ {U V W A B C : Wire} (g : ★(U.W → V.W → Prop))
      (R : A.E → B.E → Prop) (f : Hom V W) (F : Hom B C),
      WireGraph g R → C = W → SameHom F f →
      WireGraph (U := U.prod W) (V := W)
        ☆(fun (z : U.W × W.W) (r : W.W) => ∃ v, g z.1 v ∧ f v + z.2 = r)
        (A := A.prod C) (B := C)
        (fun z r => ∃ v, R (Hom.fst _ _ z) v ∧ F v + Hom.snd _ _ z = r)
  col : ∀ {U V W A B C : Wire} (g : ★(U.W → V.W → Prop))
      (R : A.E → B.E → Prop) (f : Hom W V) (F : Hom C B),
      WireGraph g R → C = W → SameHom F f →
      WireGraph (U := W.prod U) (V := W)
        ☆(fun (z : W.W × U.W) (r : W.W) => z.1 = r ∧ g z.2 (f r))
        (A := C.prod A) (B := C)
        (fun z r => Hom.fst _ _ z = r ∧ R (Hom.snd _ _ z) (F r))
  sum : ∀ {U V T W Z A B C D E : Wire} (g : ★(U.W → V.W → Prop))
      (k : ★(T.W → W.W → Prop)) (R : A.E → B.E → Prop) (S : C.E → D.E → Prop)
      (f : Hom (V.prod W) Z) (F : Hom (B.prod D) E),
      WireGraph g R → WireGraph k S → E = Z → SameHom F f →
      WireGraph (U := U.prod T) (V := Z)
        ☆(fun (z : U.W × T.W) (r : Z.W) => ∃ v w, g z.1 v ∧ k z.2 w ∧ f (v, w) = r)
        (A := A.prod C) (B := E)
        (fun z r => ∃ v w, R (Hom.fst _ _ z) v ∧ S (Hom.snd _ _ z) w ∧ F (pair v w) = r)
  /-- Recover the relation on the prescribed maps of the issued page. -/
  presents : ∀ {U V A B C : Wire} (g : ★(U.W → V.W → Prop)) (R : A.E → B.E → Prop)
      (q : Hom U C) (i : Hom V C) (p : Hom A C) (j : Hom B C),
      WireGraph g R → ☆(∀ x y, g x y ↔ q x = i y) → SameHom p q → SameHom j i →
      ∀ x y, R x y ↔ p x = j y

theorem GraphKit.event : ∀ᵂ M, GraphKit M := by
  eventually M =>
  constructor
  · rintro A _ f F rfl hf
    refine ⟨☆(fun (z : A.W × A.W) (r : A.W) => z.1 = r ∧ z.2 = F r), ?_, ?_⟩
    · unfold SameHom at hf
      transfer +merge [hf]
      cases hf
      rfl
    · intro x y
      transfer +merge
      rfl
  · rintro U V W A B C g R f F ⟨h, he, hr⟩ rfl hf
    refine ⟨☆(fun (z : A.W × C.W) (r : C.W) => ∃ v, h z.1 v ∧ F v + z.2 = r), ?_, ?_⟩
    · unfold SameHom at hf
      transfer +merge [he,hf]
      cases he
      cases hf
      rfl
    · intro x y
      simp only [hr]
      transfer +merge
      rfl
  · rintro U V W A B C g R f F ⟨h, he, hr⟩ rfl hf
    refine ⟨☆(fun (z : C.W × A.W) (r : C.W) => z.1 = r ∧ h z.2 (F r)), ?_, ?_⟩
    · unfold SameHom at hf
      transfer +merge [he,hf]
      cases he
      cases hf
      rfl
    · intro x y
      simp only [hr]
      transfer +merge
      rfl
  · rintro U V T W Z A B C D E g k R S f F ⟨h, he, hr⟩ ⟨j, je, js⟩ rfl hf
    refine ⟨☆(fun (z : A.W × C.W) (r : E.W) => ∃ v w, h z.1 v ∧ j z.2 w ∧ F (v, w) = r), ?_, ?_⟩
    · unfold SameHom at hf
      transfer +merge [he,je,hf]
      cases he
      cases je
      cases hf
      rfl
    · intro x y
      simp only [hr, js]
      transfer +merge
      rfl
  · rintro U V A B C g R q i p j ⟨h, he, hr⟩ hg hp hj x y
    rw [hr]
    unfold SameHom at hp hj
    transfer +merge [he,hg,hp,hj]
    cases he
    cases hp
    cases hj
    exact hg _ _

end SectionConjecture.LogBound.SeedEstimates.CircleSeed

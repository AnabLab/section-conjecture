import SectionConjecture.LogBound.PlaneAnchor.AffineForms
import SectionConjecture.LogBound.PlaneAnchor.PlaneDifferential
import SectionConjecture.LogBound.PlaneAnchor.CentralFamily

/-!
# Relative representatives on the affine normalization

The source of the incidence map stays fixed on passing to the affine
part. In particular the comparison of columns below retains the
boundary cochain. The tree attachment P supplies the reference value
for every attachment to the line.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative.IncidenceSpread

open AlgebraicGeometry CategoryTheory Matrix MvPolynomial LimitWeight LinkFrame
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies
open Cell SFT Geo LogFam PlaneTest PeriodBounds.FlagInterpolation

variable {H : Hall} {I : IncidenceSpread H}
  {o a B : Type} [Fintype B] [Fintype o] [Fintype a]
  [DecidableEq B] [DecidableEq o] [DecidableEq a]

local notation "T" => SFT.base (Sp H.A)
local notation "G" => ((o ⊕ a) ⊕ Unit)
local notation "N" => (G ⊕ B ⊕ G)

/-- Keep the inverse image of the entire finite plane on the curve.
The identifications use the actual projection and the same labels. -/
structure AffinePart (Y : I.Face o a B) where
  V : SchFT H.A
  [aff : IsAffine V.X]
  [smooth : Smooth V.π]
  dim : ∀ t, V.π.rdim t = 1
  j : V ⟶ I.C
  [opn : IsOpenImmersion j.hom]
  x : Γ(V.X, ⊤)
  y : Γ(V.X, ⊤)
  chart : ∀ s (u : V.pt (H.seat (H.loc s))),
    PSpace.Rep (Y.view s ((j ≫ I.c ≫ I.π).an _ u)) ![u.val.evalΓ y, 1, u.val.evalΓ x]
  cover : ∀ s (u : I.C.pt (H.seat (H.loc s))) (z : Fin 2 → ℂ),
    PSpace.Rep (Y.view s ((I.c ≫ I.π).an _ u)) ![z 1, 1, z 0] →
    ∃ v, j.an (H.seat (H.loc s)) v = u
  r : Bool → (I.O ⟶ V)
  b : I.A ⟶ V
  Q : T ⟶ V
  P : T ⟶ V
  hr : ∀ t, r t ≫ j = I.r t
  hb : b ≫ j = I.b
  hQ : Q ≫ j = I.Q
  hP : P ≫ j = I.P
  g : ((single I.O).plus (single I.A)).plus (single T) ⟶ single V
  signed : g = Cell.plus.desc (Cell.plus.desc
    (singleMap (r true) - singleMap (r false))
    (singleMap b - singleMap (I.k ≫ I.t ≫ P))) (singleMap Q - singleMap P)
  sq : (𝟙 _) ≫ I.cone = g ≫ singleMap j

variable {Y : I.Face o a B}

/-- A class of the original cone, represented on the affine curve by
P dx + Q dy with boundary value zero on every signed incidence. -/
def AffinePart.Represents (U : AffinePart Y) (P Q : MvPolynomial (Fin 2) H.A)
    (z : (Cell.cone I.cone).HN 1) : Prop :=
  let w := planeEval U.V U.x U.y P • (rd (Sp.adj U.V.π)).dx₁ U.x +
    planeEval U.V U.x U.y Q • (rd (Sp.adj U.V.π)).dx₁ U.y
  let α := (cohSingleIso (NΓ H.A) U.V).inv.f 1 ((toNΓ U.V).f 1 w)
  let a := (Cell.eCone (NΓ H.A) U.g 1).symm (Cx.fiber.mk α 0)
  ((Cell.cone U.g).coh (NΓ H.A)).Cycle a ∧
    pullN 1 (coneMap U.g I.cone (𝟙 _) (singleMap U.j) U.sq) z =
      ((Cell.cone U.g).cohNat (Ninto H.A)).H 1 (((Cell.cone U.g).coh (NΓ H.A)).cl a)

end SectionConjecture.LogBound.PlaneAnchor.Relative.IncidenceSpread

namespace SectionConjecture.LogBound.PlaneAnchor.Relative.IncidenceSpread

open AlgebraicGeometry CategoryTheory Matrix MvPolynomial LimitWeight LinkFrame
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies
open Cell SFT Geo PlaneTest PeriodBounds.FlagInterpolation

variable {H : Hall} {I : IncidenceSpread H}
  {o a B : Type} [Fintype B] [Fintype o] [Fintype a]
  [DecidableEq B] [DecidableEq o] [DecidableEq a]
  {Y : I.Face o a B}

local notation "G" => ((o ⊕ a) ⊕ Unit)
local notation "N" => (G ⊕ B ⊕ G)

/-- An adapted basis of the simultaneous residue kernel, with affine
representatives. These columns are chosen before comparison with the
de Rham basis of the incidence cone. -/
structure Numerators (Y : I.Face o a B) (κ : Type) [Fintype κ] where
  W : Matrix (((o ⊕ a) ⊕ Unit) ⊕ B ⊕ ((o ⊕ a) ⊕ Unit)) κ H.A
  P : κ → MvPolynomial (Fin 2) H.A
  Q : κ → MvPolynomial (Fin 2) H.A
  D : κ → MvPolynomial (Fin 2) H.A
  low : Set κ
  vanish : ∀ s i k, Y.residue s i ((W.map (H.eval s)).col k) = 0
  span : ∀ s v, (∀ i, Y.residue s i v = 0) → ∃ y, W.map (H.eval s) *ᵥ y = v
  inj : ∀ s, Function.Injective (W.map (H.eval s)).mulVec
  adapted : ∀ s v, W.map (H.eval s) *ᵥ v ∈ std (regularDegrees Y.low) 1 ↔
    ∀ k, k ∉ low → v k = 0
  eqn : ∀ s k,
    (∑ l, MvPolynomial.C (H.eval s (W l k)) * Y.col s l) =
      MvPolynomial.map (H.eval s) (P k) * pderiv 1 (Y.f s) -
      MvPolynomial.map (H.eval s) (Q k) * pderiv 0 (Y.f s) +
      MvPolynomial.map (H.eval s) (D k) * Y.f s
  line : ∀ s k (z : ℂ), eval ![z, 0] (MvPolynomial.map (H.eval s) (P k)) = 0

/-- Realize the same basis by proper classes whose affine restriction
has boundary zero. On low columns the full class must belong to F¹. -/
structure Realizes (M : I.Marked) (U : AffinePart Y) {κ : Type} [Fintype κ]
    (W : Numerators Y κ) (T : Matrix M.c κ H.A) : Prop where
  rep : ∀ k, U.Represents (W.P k) (W.Q k) (M.D.equivFun.symm (T.col k))
  low : ∀ s k, k ∈ W.low →
    (M.C₀.P s).val *ᵥ (T.map (H.eval s)).col k ∈ (M.C₀.fiber s).F 1

end SectionConjecture.LogBound.PlaneAnchor.Relative.IncidenceSpread

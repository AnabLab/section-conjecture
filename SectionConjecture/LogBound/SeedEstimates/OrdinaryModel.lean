import SectionConjecture.LogBound.SeedEstimates.OrdinaryCategory
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.Basic
import OAI.NumberTheory.Transcendence.Shared.Rank

/-!
# From ordinary Laurent realizations to the forcing category

Step 4 of #2721, trperiod 1129–1155. The six hypotheses in
`LaurentLaws` concern actual Laurent plans on refinements. Central
generation uses the original `Stage.GenK` constructors, including their
prescribed order of specialization, images and inverse images.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Transport
open scoped LaurentSeries

variable {K : IntermediateField ℚ ℂ} {P : Desk K → Prop} [Tangent.Current]
  [IsDirectedOrder (Subtype P)] {ok : Inputs P} {I : Type} [DecidableEq I] [Fintype I]

/-- The remaining closure obligations for a given choice of permitted inputs.
The unit is required only at the initial desk. All arrows are ordinary panel
arrows on refinements, including their prescribed generic matrices. -/
structure LaurentLaws (ok : Inputs P) (d : Subtype P) : Prop where
  unit : Realizes ok (Object.unit d) (ModuleFlag.jump 0)
  plus {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
      {X : Object P I} {Y : Object P J} {F G} :
    Realizes ok X F → Realizes ok Y G → Realizes ok (X.plus Y) (F.plus G)
  map {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
      {X : Object P I} {Y : Object P J} {f F} :
    X.Map Y f → Function.Surjective f.mulVec → Realizes ok X F →
      Realizes ok Y (F.map (castL f))
  comap {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
      {X : Object P I} {Y : Object P J} {f G} :
    X.Map Y f → Function.Injective f.mulVec → Realizes ok Y G →
      Realizes ok X (G.comap (castL f))
  tensor {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J] [Fintype J]
      {X : Object P I} {Y : Object P J} {F G} :
    Realizes ok X F → Realizes ok Y G → Realizes ok (X.tensor Y) (F.tensor G)
  dual {I : Type} [DecidableEq I] [Fintype I] {X : Object P I} {F} :
    Realizes ok X F → Realizes ok X.dual (dualF F)

/-- The generated Laurent flags are good even before proving closure of
the actual plans. Only their seeds carry a goodness hypothesis. -/
theorem genL_good {X : Object P I} {F} (h : (stage ok).GenL X F) : F.Good :=
  Stage.GenL.rec (C := stage ok) (motive := @fun _ _ _ _ G _ => G.Good)
    (fun seed => seed.1)
    (fun _ _ f g => f.plus g)
    (fun _ inj _ g => g.comap ((injective_mulVec_map_iff ..).mpr inj))
    (fun _ surj _ f => f.map ((surjective_mulVec_map_iff ..).mpr surj)) h

/-- Specialization and all subsequent central operations preserve goodness. -/
theorem genK_good {X : Object P I} {F} (h : (stage ok).GenK X F) : F.Good :=
  Stage.GenK.rec (C := stage ok) (motive := @fun _ _ _ _ G _ => G.Good)
    (fun h => (genL_good h).sp)
    (fun _ _ f g => f.plus g)
    (fun _ inj _ g => g.comap inj)
    (fun _ surj _ f => f.map surj) h

/-- Laurent closure lets one recover an actual plan from generated syntax. -/
theorem LaurentLaws.genL_iff {d : Subtype P} (h : LaurentLaws ok d)
    (X : Object P I) (F : ModuleFlag K⸨X⸩ I) :
    (stage ok).GenL X F ↔ Realizes ok X F :=
  ⟨Stage.GenL.rec (C := stage ok) (motive := @fun _ _ _ Y G _ => Realizes ok Y G)
    (fun s => s)
    (fun _ _ f g => h.plus f g)
    (fun a inj _ g => h.comap a inj g)
    (fun a surj _ f => h.map a surj f), fun f => .seed f⟩

/-- Use the same objects, de Rham matrices and two realizability predicates
throughout the forcing argument. -/
def category (d : Subtype P) (h : LaurentLaws ok d) : FlagCategory.{1} K where
  Obj := Object P
  unit := Object.unit d
  sum X Y := X.plus Y
  tensor X Y := X.tensor Y
  dual X := X.dual
  Map X Y := X.Map Y
  LR X := Realizes ok X
  CR X := (stage ok).GenK X
  map_id X := Object.map_id X
  map_comp g f := Object.map_comp g f
  map_sub f g := Object.map_sub f g
  map_fst X Y := Object.map_fst X Y
  map_snd X Y := Object.map_snd X Y
  map_inl X Y := Object.map_inl X Y
  map_inr X Y := Object.map_inr X Y
  map_tens Z f := Object.map_tens Z f
  map_unitor X := Object.map_unitor d X
  map_ev X := Object.map_ev d X
  lr_unit := h.unit
  lr_tensor f g := h.tensor f g
  lr_dual f := h.dual f
  lr_good f := f.1
  lr_plus f g := h.plus f g
  lr_map f e a := h.map f e a
  lr_comap f i b := h.comap f i b
  cr_good g := genK_good g
  cr_plus f g := .plus f g
  cr_map f e a := .map f e a
  cr_comap f i b := .comap f i b
  cr_sp f := .sp (.seed f)

/-- The identity equivalence keeps every structural comparison in the
original coordinates of the fixed panels. -/
def model (d : Subtype P) (h : LaurentLaws ok d) : Model ok where
  C := category d h
  obj {I} [DecidableEq I] [Fintype I] := Equiv.refl (Object P I)
  maps _ _ _ := Iff.rfl
  laurent _ _ := Iff.rfl
  central _ _ := Iff.rfl
  unit D := (Object.unit_on d D).1
  sum D X Y := (Object.plus_on D X Y).1
  tensor D X Y := (Object.tensor_on D X Y).1
  dual D X := (Object.dual_on D X).1

end

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

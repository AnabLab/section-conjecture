import SectionConjecture.LogBound.TorusCharts.MarkingSpread
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Two distinct endpoints for the relative systems

Trperiod 1038–1046 and 1098–1108. In positive dimension add one
test zᵢ − 1 to the generic list before choosing the torsion centre.
It separates the torus endpoints. Since the chart at zero is
normalized, it also excludes zero on the vector extension.
-/

set_option autoImplicit false

open SAV

namespace SectionConjecture.LogBound.TorusCharts

noncomputable section

open AV Vertical Vertical.Family Division MvPolynomial GenericData

private theorem etale_injective {A E : Type} [CommRing A] [IsDomain A]
    [CommRing E] [Nontrivial E] {φ : A →+* E} (h : φ.Etale) :
    Function.Injective φ := by
  let := φ.toAlgebra
  have : Algebra.Etale A E := h
  exact FaithfulSMul.algebraMap_injective A E

variable {k : Type} [Field k] {G : AbVar k} {n : ℕ}

/-- No scalar coordinate can be identically one on an occupied
étale chart. Evaluate the generic coordinate in the polynomial ring
at zero to distinguish it from the constant polynomial. -/
theorem ScalarOpen.coordinate_ne_one {V : Family G n} (U : ScalarOpen V)
    {T : V.B k} (a : U.At T) (i : Fin (n + (model G).dim)) : U.z i ≠ 1 := by
  have : Nontrivial (Localization.Away U.h) :=
    (U.atCentre a).centre.toRingHom.domain_nontrivial
  intro h
  have eq : (X i : MvPolynomial (Fin (n + (model G).dim)) k) = 1 :=
    etale_injective U.etale (by simp [h])
  have := congrArg (eval (fun _ => (0 : k))) eq
  simp at this

/-- A test coming from the base becomes a unit already on that
base, by faithful flatness of the finite free spread. -/
theorem GenericData.Reading.unit_on_base
    {R S E K Ω I : Type} [CommRing R] [CommRing S] [CommRing E] [Algebra S E]
    [Module.Free S E] [Nontrivial E] [Field K] [Field Ω] [Algebra K Ω]
    {ρ : R →+* K} {x : I → Ω} {q : R →+* S} {e : E →+* markingField K x}
    {tests : Set (MvPolynomial I R)}
    (v : Reading ρ x ((algebraMap S E).comp q) e tests)
    (inj : Function.Injective ρ) {r : R} (t : C r ∈ tests) (hr : r ≠ 0) :
    IsUnit (q r) := by
  have h : generic ρ x (C r) ≠ 0 := by
    rw [generic, eval₂Hom_C, RingHom.comp_apply]
    exact (map_ne_zero (algebraMap K Ω)).mpr ((map_ne_zero_iff _ inj).mpr hr)
  have hv := v.unit _ t h
  rw [eval₂Hom_C, RingHom.comp_apply] at hv
  exact isUnit_of_map_unit (algebraMap S E) _ hv

variable {V : Universal G n} {U : ScalarOpen V.family} {N : ℕ}
    {K L : Type} [Field K] [Field L] [Algebra (MvPolynomial (Fin n) U.C.R) K]
    [Algebra K L] (B : Centre U N K L) {i : Fin (n + (model G).dim)}

/-- One unit on the chart separates the torus endpoints at the centre. -/
theorem Centre.coordinate_ne_one (h : IsUnit ((B.chart.y i).val - 1)) :
    evaluate B.chart.χ (B.chart.t.values B.T) (U.z i) ≠ 1 := by
  have hv := (h.map B.chart.centre).ne_zero
  rw [map_sub, map_one, sub_ne_zero] at hv
  intro e
  exact hv ((Fractions.lift_apply B.chart.h _ (isUnit_iff_ne_zero.mpr B.chart.regular)
    (U.z i)).trans e)

/-- The torsion point is different from the zero section. -/
theorem Centre.ne_zero (a : U.At 0) (one : evaluate a.χ (U.t.values 0) (U.z i) = 1)
    (h : IsUnit ((B.chart.y i).val - 1)) : B.T ≠ 0 := by
  intro e
  have eχ : B.chart.χ = a.χ := U.C.point_injective <|
    B.chart.point.trans ((congrArg (V.family.π k) e).trans a.point.symm)
  apply B.coordinate_ne_one h
  change evaluate B.chart.χ (U.t.values B.T) (U.z i) = 1
  rw [eχ]
  exact (congrArg (fun x => evaluate a.χ (U.t.values x) (U.z i)) e).trans one

/-- On any translated open the same test gives disjoint torus
sections over the entire base, before choosing a lift. -/
theorem Centre.translated_unit {O : OriginChart G} {s : V.family.Normalized O}
    (P : B.chart.Pullback s) (h : IsUnit ((B.chart.y i).val - 1)) :
    IsUnit ((P.values.coord i).val - 1) := by
  have hu := h.map P.ψ
  rw [map_sub, map_one] at hu
  exact hu

/-- Specialize at any point of the translated open, including
zero, and after any extension of the coefficient field. -/
theorem Centre.translated_ne_one {O : OriginChart G} {s : V.family.Normalized O}
    (P : B.chart.Pullback s) (h : IsUnit ((B.chart.y i).val - 1))
    {F : Type} [Field F] [Algebra k F] (χ : O.R →ₐ[k] F) (hχ : IsUnit (χ P.values.den)) :
    P.values.atPoint χ hχ i ≠ 1 := by
  have hv := ((B.translated_unit P h).map (Fractions.lift P.values.den χ hχ)).ne_zero
  rw [map_sub, map_one, sub_ne_zero] at hv
  exact hv

section Test

local notation "R" => MvPolynomial (Fin n) U.C.R

variable [IsFractionRing (MvPolynomial (Fin n) U.C.R) K]
    {I Ω : Type} [Field Ω] [Algebra K Ω] {x : I → Ω}
    {tests : Set (MvPolynomial I (MvPolynomial (Fin n) U.C.R))}

/-- Apply this with the reading returned by `Setup.marking_spread`
for the enlarged list. Its conclusion holds on the base chart of
the very same model and pulls back through every path choice. -/
theorem Centre.separate (B : Centre U N K (markingField K x))
    (v : GenericData.Reading (algebraMap R K) x
      ((algebraMap (Localization.Away (U.h * B.M.b)) (AdjoinRoot B.M.p)).comp
        (algebraMap R (Localization.Away (U.h * B.M.b)))) B.M.e tests)
    (a : U.At 0) (one : evaluate a.χ (U.t.values 0) (U.z i) = 1)
    (test : C (U.z i - 1) ∈ tests) :
    IsUnit ((B.chart.y i).val - 1) ∧ B.T ≠ 0 := by
  have hfree : Module.Free (Localization.Away (U.h * B.M.b)) (AdjoinRoot B.M.p) := B.M.free
  have hdom : IsDomain (AdjoinRoot B.M.p) := B.M.domain
  have hu := GenericData.Reading.unit_on_base v (IsFractionRing.injective R K) test
    (sub_ne_zero.mpr (U.coordinate_ne_one a i))
  rw [map_sub, map_one] at hu
  exact ⟨hu, B.ne_zero a one hu⟩

end Test
end
end SectionConjecture.LogBound.TorusCharts

namespace SectionConjecture.LogBound.TorusSelection

noncomputable section

open SAV AV Vertical TorusCharts MvPolynomial GenericData
open OAI.NumberTheory.Transcendence
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared

attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Algebra.IsAlgebraic ℚ k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {X : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {c₀ : Counterexample G X m y} {c : c₀.Coordinates} {o : c₀.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {l : o.Charts f.π.toProjector}
  {U : ScalarOpen l.φ.W.family}

local notation "R" => MvPolynomial (Fin f.π.a) U.C.R

variable {K Ω I : Type} [Field K] [CharZero K]
    [Algebra (MvPolynomial (Fin f.π.a) U.C.R) K]
    [IsFractionRing (MvPolynomial (Fin f.π.a) U.C.R) K]
    [Field Ω] [Algebra K Ω] [Finite I] (x : I → Ω)
    (tests : Set (MvPolynomial I (MvPolynomial (Fin f.π.a) U.C.R)))

local notation "L" => markingField K x
local notation "ρ" => algebraMap (MvPolynomial (Fin f.π.a) U.C.R) K

/-- Keep the original list and all fixed paths, adding a test for one
coordinate of the chart from `scalar_open` before taking torsion.
The new unit lives on the translated base, so it works at every lift. -/
theorem Setup.separated_spread (e : Setup l) (a : U.At 0)
    (one : ∀ i, evaluate a.χ (U.t.values 0) (U.z i) = 1)
    (hx : ∀ i, IsAlgebraic K (x i)) (ht : tests.Finite) :
    ∀ i, ∃ (B : Centre U (2 * p) K L) (v : GenericData.Reading ρ x (baseMap x B) B.M.e tests),
      B.T ≠ 0 ∧ IsUnit ((B.chart.y i).val - 1) ∧
      Nonempty B.Fibre ∧ Nat.card B.Fibre = Module.finrank K L ∧
      ∀ {J A H : Type} [Finite J] [Fintype A] [Fintype H] (D : B.Paths J A H)
        (σ : k →+* ℂ) (w : J → MvPolynomial I R),
        (∀ z : B.Fibre, ∀ j ∉ D.move, v.atMap z.toRingHom (w j) = D.fixed z j) →
        ∃ r : D.OnCover l.sectionAtZero (fun g : e.Y => g.val) σ,
          (∀ j ∉ D.move, r.w j = v.atMap (RingHom.id _) (w j)) ∧
          IsUnit ((r.P.values.coord i).val - 1) ∧ r.P.values.atOrigin i ≠ 1 := by
  intro i
  let q : MvPolynomial I R := C (U.z i - 1)
  obtain ⟨B, v, hB, card, _, paths⟩ := e.marking_spread x (insert q tests) a hx (ht.insert q)
  obtain ⟨hu, hT⟩ := B.separate v a (one i) (Set.mem_insert q tests)
  let v' : GenericData.Reading ρ x (baseMap x B) B.M.e tests :=
    { v with unit := fun f hf => v.unit f (Set.mem_insert_of_mem _ hf) }
  refine ⟨B, v', hT, hu, hB, card, ?_⟩
  intro J A H _ _ _ D σ w hw
  obtain ⟨r, fixed, _⟩ := paths D σ w hw
  exact ⟨r, fixed, B.translated_unit r.P hu,
    B.translated_ne_one r.P hu _ (isUnit_iff_ne_zero.mpr r.P.values.regular)⟩

end
end SectionConjecture.LogBound.TorusSelection

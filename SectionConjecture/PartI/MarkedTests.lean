import SectionConjecture.PartI.MarkField
import SectionConjecture.PartI.GraphConstants
import SectionConjecture.PartI.PushPoint
import SectionConjecture.PartI.PointSection

/-!
# Simultaneous tests for a finite set of exceptional loci

An individual comparison produces two marked maps to an abelian variety.
Use one Galois field for finitely many sets of coefficients, one common
embedding at a split place and one product of the abelian varieties.
The witnesses of inequality can be at different places.
-/

namespace SectionConjecture

variable (K F : Type) [Field K] [Field F] [Algebra K F]

/-- Restriction to the constants on the arithmetic fundamental group. Its kernel is the
geometric fundamental group. -/
noncomputable def pi1Res : Pi1 K F →* GK K F :=
  QuotientGroup.lift (inertiaKernel K F) (res K F) inertiaKernel_le_ker_res

end SectionConjecture

open CategoryTheory AlgebraicGeometry SAV
open scoped MonObj MonoidalCategory

namespace SectionConjecture.PartI

open Filter IsDedekindDomain
open OAI.NumberTheory.Transcendence.Arith.Local (Qpbar)
open scoped _root_.NumberField

section Target

variable {L : Type} [Field L] [NumberField L]

/-- A map from a marked factor of the product of curves to the common abelian
variety in draft §8, `sec:joint`. A constant map gives the second side of a
point condition. In a graph condition the two maps are based Abel maps
after identification of the curves. -/
structure MarkedMap (A : SAV.AbVar L) where
  /-- Function field of the factor over the common field of definition. -/
  F : Type
  /-- The field structure of the factor. -/
  [field : Field F]
  /-- The factor is defined over the common field. -/
  [alg : Algebra L F]
  /-- Comparison of algebraic closures. -/
  φ : AlgebraicClosure L ≃ₐ[L] Kbar L F
  /-- The representative of the abelian section. -/
  f : GK L F → Pi1 L F
  /-- Continuity of the representative. -/
  cont : Continuous f
  /-- Restriction to constants. -/
  res : ∀ g, pi1Res L F (f g) = g
  /-- Multiplicativity modulo the closed geometric commutator. -/
  ab : ∀ g h, f (g * h) * (f g * f h)⁻¹ ∈
    (⁅(pi1Res L F).ker, (pi1Res L F).ker⁆ : Subgroup (Pi1 L F)).topologicalClosure
  /-- The generic value of the map on this factor. -/
  a : A.Point F

attribute [local instance] MarkedMap.field MarkedMap.alg MarkedPlace.alg MarkedPlace.tower

namespace MarkedMap

variable {A : SAV.AbVar L} (B : MarkedMap A)

/-- Evaluate at the generic point in the fixed algebraic closure. -/
noncomputable def generic : A.Point (Ω B.F) :=
  A.map (IsScalarTower.toAlgHom L B.F (Ω B.F)) B.a

/-- The local value at a mark of the specified factor of the product in §8. -/
def HasValue (w : HeightOneSpectrum (𝓞 L)) (x : A.Point (SAV.Place.finite w).Completion) : Prop :=
  ∃ Z : MarkedPlace B.φ B.f (SAV.Place.finite w),
    PointKummer.reduce A Z.r B.generic = A.toGeom (SAV.Place.finite w).Completion x

/-- Postcompose the generic value of a marked factor with a morphism of its target.
Draft §8, `sec:joint`. -/
noncomputable abbrev push {A' : SAV.AbVar L} (g : A.sch ⟶ A'.sch) : MarkedMap A' where
  F := B.F
  field := B.field
  alg := B.alg
  φ := B.φ
  f := B.f
  cont := B.cont
  res := B.res
  ab := B.ab
  a := AV.pushPoint g B.a

omit [NumberField L] in
/-- Evaluation at the generic point commutes with the target morphism. -/
theorem push_generic {A' : SAV.AbVar L} (g : A.sch ⟶ A'.sch) :
    (B.push g).generic = AV.pushPoint g B.generic :=
  AV.map_pushPoint g (IsScalarTower.toAlgHom L B.F (Ω B.F)) B.a

/-- Local values are functorial in the target, at the same mark (draft §8, `sec:joint`). -/
theorem HasValue.push {A' : SAV.AbVar L} {M : MarkedMap A} {w : HeightOneSpectrum (𝓞 L)}
    {x : A.Point (SAV.Place.finite w).Completion} (h : M.HasValue w x)
    (g : A.sch ⟶ A'.sch) : (M.push g).HasValue w (AV.pushPoint g x) := by
  obtain ⟨Z, hZ⟩ := h
  refine ⟨Z, ?_⟩
  calc PointKummer.reduce A' Z.r (M.push g).generic
      = PointKummer.reduce A' Z.r (AV.pushPoint g M.generic) :=
        congrArg (PointKummer.reduce A' Z.r) (M.push_generic g)
    _ = AV.pushPoint g (PointKummer.reduce A Z.r M.generic) :=
        PointKummer.reduce_pushPoint g Z.r M.generic
    _ = AV.pushPoint g (A.toGeom (SAV.Place.finite w).Completion x) :=
        congrArg (AV.pushPoint g) hZ
    _ = A'.toGeom (SAV.Place.finite w).Completion (AV.pushPoint g x) :=
        (AV.map_pushPoint g (SAV.toClosure L (SAV.Place.finite w).Completion) x).symm

end MarkedMap

/-- **One target for finitely many pairs of marked maps** (draft §8, proof of Lemma 8.1,
`lem:avoid`). Pad by zero into the product of the targets. Equal values stay equal, and
unequal values stay unequal since the padding is injective on completed points. -/
theorem exists_marked_common_target {I : Type} [Finite I] (A : I → SAV.AbVar L)
    (B C : ∀ i, MarkedMap (A i)) :
    ∃ (P : SAV.AbVar L) (B' C' : I → MarkedMap P),
      (∀ i, (∃ w x y, (B i).HasValue w x ∧ (C i).HasValue w y ∧ x ≠ y) →
        ∃ w x y, (B' i).HasValue w x ∧ (C' i).HasValue w y ∧ x ≠ y) ∧
      ∀ i w, (∃ z, (B i).HasValue w z ∧ (C i).HasValue w z) →
        ∃ z, (B' i).HasValue w z ∧ (C' i).HasValue w z := by
  obtain ⟨P, s, hs⟩ := AV.exists_common_target A
  refine ⟨P, fun i ↦ (B i).push (s i), fun i ↦ (C i).push (s i), ?_, ?_⟩
  · rintro i ⟨w, x, y, hx, hy, hxy⟩
    exact ⟨w, AV.pushPoint (s i) x, AV.pushPoint (s i) y, hx.push (s i), hy.push (s i),
      (hs i (SAV.Place.finite w).Completion).ne hxy⟩
  · rintro i w ⟨z, hx, hy⟩
    exact ⟨AV.pushPoint (s i) z, hx.push (s i), hy.push (s i)⟩

end Target

variable {K F : Type} [Field K] [NumberField K] [Field F] [Algebra K F]

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

/-- **Combination of the separated conditions** (draft §8, `lem:graph`, first paragraph).
Over one Galois field `L`, treat each condition with its own target. The relation `E` records
the embeddings compatible with a fixed comparison of algebraic closures at a place of `L`.
One such embedding serves all the conditions, and the targets embed in their product. -/
theorem exists_marked_maps_of_targets
    (φ : AlgebraicClosure K ≃ₐ[K] Kbar K F) (f : GK K F → Pi1 K F)
    {I : Type} [Finite I] (D : I → MarkCondition K F)
    (L : Type) [kL : Field L] [nL : NumberField L] [gL : IsGalois ℚ L]
    (E : ∀ p : Nat.Primes, HeightOneSpectrum (𝓞 L) → (Kbar K F →+* Qpbar p) → Prop)
    (hE : ∀ᶠ p : Nat.Primes in cofinite, Odd p.val →
      ∀ w : HeightOneSpectrum (𝓞 L), ‖(p.val : (SAV.Place.finite w).Completion)‖ < 1 →
        Nonempty ((SAV.Place.finite w).Completion ≃+* ℚ_[p.val]) →
          ∃ e : Kbar K F →+* Qpbar p, SplitsConjugates p e ∧ E p w e)
    (h : ∀ i, ∃ (A : SAV.AbVar L) (B C : MarkedMap A),
      (∃ w x y, B.HasValue w x ∧ C.HasValue w y ∧ x ≠ y) ∧
      ∀ᶠ p : Nat.Primes in cofinite, Odd p.val →
        ∀ w : HeightOneSpectrum (𝓞 L), ‖(p.val : (SAV.Place.finite w).Completion)‖ < 1 →
          Nonempty ((SAV.Place.finite w).Completion ≃+* ℚ_[p.val]) →
            ∀ e : Kbar K F →+* Qpbar p, SplitsConjugates p e → E p w e →
              (D i).Holds φ f p e → ∃ z, B.HasValue w z ∧ C.HasValue w z) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsGalois ℚ L)
      (A : SAV.AbVar L) (B C : I → MarkedMap A),
      (∀ i, ∃ w x y, (B i).HasValue w x ∧ (C i).HasValue w y ∧ x ≠ y) ∧
      ∀ᶠ p : Nat.Primes in cofinite, Odd p.val →
        ∀ w : HeightOneSpectrum (𝓞 L), ‖(p.val : (SAV.Place.finite w).Completion)‖ < 1 →
          Nonempty ((SAV.Place.finite w).Completion ≃+* ℚ_[p.val]) →
            ∃ e : Kbar K F →+* Qpbar p, SplitsConjugates p e ∧
              ∀ i, (D i).Holds φ f p e → ∃ z, (B i).HasValue w z ∧ (C i).HasValue w z := by
  choose A B C hne heq using h
  obtain ⟨P, B', C', hne', heq'⟩ := exists_marked_common_target A B C
  refine ⟨L, kL, nL, gL, P, B', C', fun i ↦ hne' i (hne i), ?_⟩
  filter_upwards [hE, Filter.eventually_all.mpr heq] with p hp hq
  intro ho w hw hsplit
  obtain ⟨e, he, hew⟩ := hp ho w hw hsplit
  exact ⟨e, he, fun i hi ↦ heq' i w (hq i ho w hw hsplit e he hew hi)⟩

section Comparisons

variable (φ : AlgebraicClosure K ≃ₐ[K] Kbar K F) (f : GK K F → Pi1 K F)

/-- The outcome `P` of comparing two marks, or a mark and a fixed point, at
one embedding (draft §8, `lem:graph`). All the graphs in a comparison have
the prescribed values on constants. -/
def MarkCondition.Comparison (p : Nat.Primes) (e : Kbar K F →+* Qpbar p) (P : Prop) :
    MarkCondition K F → Prop
  | .point τ W =>
    ∃ G ∈ markedResidueGraphs φ f p, (∀ a : Kbar K F, ((a : Ω F), e (τ a)) ∈ G) ∧
      (P ↔ ∀ x ∈ geomField K F, x ∈ W ↔ ∃ z, (x, z) ∈ G)
  | .graph τ σ =>
    ∃ G ∈ markedResidueGraphs φ f p, ∃ H ∈ markedResidueGraphs φ f p,
      (∀ a : Kbar K F, ((a : Ω F), e (τ a)) ∈ G) ∧
      (∀ a : Kbar K F, ((a : Ω F), e (τ (restrictKbar σ a))) ∈ H) ∧
      (P ↔ (Prod.map σ id) ⁻¹' G = H)

/-- A condition that holds gives a matching pair at the same embedding. -/
theorem MarkCondition.comparison_of_holds {p : Nat.Primes} {e : Kbar K F →+* Qpbar p}
    {D : MarkCondition K F} (h : D.Holds φ f p e) : D.Comparison φ f p e True := by
  cases D with
  | point τ W =>
    obtain ⟨G, hg, he, h⟩ := h
    exact ⟨G, hg, he, iff_of_true trivial h⟩
  | graph τ σ =>
    obtain ⟨G, hg, he, h⟩ := h
    exact ⟨G, hg, _, h, he, fun a ↦ he (restrictKbar σ a), iff_of_true trivial rfl⟩

end Comparisons

/-- The two maps testing one exceptional condition over a field of
definition (draft Lemma 8.2). A comparison at an odd prime induces two
local values. Their equality detects the comparison, including for
places where the values differ. -/
def MarkCondition.HasTestOver (φ : AlgebraicClosure K ≃ₐ[K] Kbar K F)
    (f : GK K F → Pi1 K F) (D : MarkCondition K F)
    {L : Type} [Field L] [NumberField L] (i : L →+* Kbar K F) : Prop :=
  ∃ (A : SAV.AbVar L) (B C : MarkedMap A),
    ∀ (p : Nat.Primes), Odd p.val → ∀ w : HeightOneSpectrum (𝓞 L),
      ‖(p.val : (SAV.Place.finite w).Completion)‖ < 1 → ∀ e : Kbar K F →+* Qpbar p,
        CompatibleLocalEmbedding i p w e → ∀ P : Prop, D.Comparison φ f p e P →
          ∃ x y, B.HasValue w x ∧ C.HasValue w y ∧ (x = y ↔ P)

/-- The finite set of coefficients needed for an individual test.
The field of definition is allowed to grow after choosing this set. -/
def MarkCondition.HasTest (φ : AlgebraicClosure K ≃ₐ[K] Kbar K F)
    (f : GK K F → Pi1 K F) (D : MarkCondition K F) : Prop :=
  ∃ S : Set (Kbar K F), S.Finite ∧
    ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (jK : K →+* L)
      (i : L →+* Kbar K F), (∀ a : K, i (jK a) = algebraMap K (Kbar K F) a) →
        (∀ x ∈ S, ∃ t : L, i t = x) → D.HasTestOver φ f i

/-- Choose a common finite Galois field for the tests. A failed
comparison gives unequal values at the induced finite place. At a split
place the same embedding works for all tests. Combine their targets by
the product construction of draft Lemma 8.1. -/
theorem exists_marked_maps_of_tests
    (φ : AlgebraicClosure K ≃ₐ[K] Kbar K F) (f : GK K F → Pi1 K F)
    {I : Type} [Finite I] (D : I → MarkCondition K F)
    (htest : ∀ j, (D j).HasTest φ f)
    (hne : ∀ j, ∃ (p : Nat.Primes) (_ : Odd p.val) (e : Kbar K F →+* Qpbar p),
      (D j).Comparison φ f p e False) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsGalois ℚ L)
      (A : SAV.AbVar L) (B C : I → MarkedMap A),
      (∀ j, ∃ w x y, (B j).HasValue w x ∧ (C j).HasValue w y ∧ x ≠ y) ∧
      ∀ᶠ p : Nat.Primes in cofinite, Odd p.val →
        ∀ w : HeightOneSpectrum (𝓞 L), ‖(p.val : (SAV.Place.finite w).Completion)‖ < 1 →
          Nonempty ((SAV.Place.finite w).Completion ≃+* ℚ_[p.val]) →
            ∃ e : Kbar K F →+* Qpbar p, SplitsConjugates p e ∧
              ∀ j, (D j).Holds φ f p e → ∃ z, (B j).HasValue w z ∧ (C j).HasValue w z := by
  unfold MarkCondition.HasTest at htest
  choose S hS h using htest
  obtain ⟨L, kL, nL, gL, jK, i, hi, hL⟩ :=
    exists_common_galois_field (⋃ j, S j) (Set.finite_iUnion hS)
  refine exists_marked_maps_of_targets φ f D L (CompatibleLocalEmbedding i) ?_ ?_
  · exact Eventually.of_forall fun p _ w hw ⟨χ⟩ ↦
      exists_split_compatibleLocalEmbedding jK i hi p w hw χ
  · intro j
    obtain ⟨A, B, C, hbc⟩ := h j L jK i hi fun x hx ↦ hL x (Set.mem_iUnion.mpr ⟨j, hx⟩)
    refine ⟨A, B, C, ?_, ?_⟩
    · obtain ⟨p, hp, e, he⟩ := hne j
      obtain ⟨w, hw, hw'⟩ := exists_compatibleLocalEmbedding i p e
      obtain ⟨x, y, hx, hy, hxy⟩ := hbc p hp w hw e hw' False he
      exact ⟨w, x, y, hx, hy, hxy.mp⟩
    · refine Eventually.of_forall fun p hp w hw _ e _ hw' hhold ↦ ?_
      obtain ⟨x, y, hx, hy, hxy⟩ :=
        hbc p hp w hw e hw' True (MarkCondition.comparison_of_holds φ f hhold)
      exact ⟨x, hx, (hxy.mpr trivial).symm ▸ hy⟩

end SectionConjecture.PartI

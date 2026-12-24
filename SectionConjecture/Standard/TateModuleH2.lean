import SectionConjecture.Standard.CohomologyDetection
import SectionConjecture.Standard.LocalKummer
import TauCeti.NumberTheory.ClassFieldTheory.FiniteCohomology
import TauCeti.RepresentationTheory.Homological.ContCohomology.RestrictScalars

/-!
# Finite levels of the Tate module in continuous cohomology

We keep the discrete topology on each torsion group. Restriction of scalars to ℤ makes the
transition maps into morphisms of representations over a common ring. This lets us assemble
compatible homogeneous cochains without choosing a basis for the Tate module.
-/

open TauCeti SAV CategoryTheory ContCohomology

noncomputable section

namespace SectionConjecture.Standard.TateLevels

variable {k : Type} [Field k] (A : AbVar k) (L : Type) [Field L] [Algebra k L]
  (p : ℕ) [Fact p.Prime] (n : ℕ)

local notation "G" => Field.absoluteGaloisGroup L

/-- The discrete group of geometric points killed by `p^n`. -/
def Level : Type := TateModuleLevel p (A.Point (AlgebraicClosure L)) n

instance : AddCommGroup (Level A L p n) :=
  inferInstanceAs (AddCommGroup (TateModuleLevel p (A.Point (AlgebraicClosure L)) n))

instance : Module (ZMod (p ^ n)) (Level A L p n) :=
  inferInstanceAs (Module (ZMod (p ^ n)) (TateModuleLevel p (A.Point (AlgebraicClosure L)) n))

instance : TopologicalSpace (Level A L p n) := ⊥
instance : DiscreteTopology (Level A L p n) := ⟨rfl⟩

instance : IsTopologicalAddGroup (Level A L p n) where
  continuous_add := continuous_of_discreteTopology
  continuous_neg := continuous_of_discreteTopology

instance : ContinuousSMul (ZMod (p ^ n)) (Level A L p n) := ⟨continuous_of_discreteTopology⟩

private def action (σ : G) : Level A L p n →L[ZMod (p ^ n)] Level A L p n :=
  ⟨(TateModule.levelMap (p := p) (A.act (K := L) σ) n).toZModLinearMap (p ^ n),
    continuous_of_discreteTopology⟩

/-- `A[p^n](L̄)` as a Galois representation over `ℤ/p^n`. -/
def rep : TopRep (ZMod (p ^ n)) G :=
  TopRep.of (ContRepresentation.ofMonoidHom
    { toFun := action A L p n
      map_one' := ContinuousLinearMap.ext fun _ ↦ Subtype.ext (A.act_one (K := L) _)
      map_mul' σ τ := ContinuousLinearMap.ext fun _ ↦ Subtype.ext (A.act_mul (K := L) σ τ _) })

instance [CharZero k] : Finite (rep A L p n) := by
  obtain ⟨r, hr⟩ := AV.tate_card A (AlgebraicClosure L) p
  apply Nat.finite_of_card_ne_zero
  rw [show Nat.card (rep A L p n) = (p ^ n) ^ r from hr n]
  exact pow_ne_zero _ (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)

omit [Fact p.Prime] in
private theorem smooth : IsSmoothDiscrete (ZMod (p ^ n)) (rep A L p n) where
  discreteTopology := inferInstanceAs (DiscreteTopology (Level A L p n))
  stabilizer_isOpen x := by
    have hc : IsLocallyConstant fun σ : G ↦ (rep A L p n).ρ σ x :=
      IsLocallyConstant.desc (fun σ : G ↦ ((rep A L p n).ρ σ x :
        TateModuleLevel p (A.Point (AlgebraicClosure L)) n)) Subtype.val
        (A.continuous_action (K := L) (x : TateModuleLevel p (A.Point (AlgebraicClosure L)) n).val)
        Subtype.val_injective
    exact hc.isOpen_fiber x

/-- The underlying additive representation at level `n`. -/
abbrev levelZ := TopRep.restrictScalarsInt.obj (rep A L p n)

instance [CharZero k] : Finite (levelZ A L p n) :=
  inferInstanceAs (Finite (rep A L p n))

/-- Local `H¹` at each finite level is finite. -/
theorem finite_H1 [CharZero k] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [CharZero L] :
    Finite (continuousCohomology 1 (levelZ A L p n)) := by
  have := ClassFieldTheory.finite_continuousCohomology_of_le_one
    (n := p ^ n) (Nat.cast_ne_zero.2 (pow_ne_zero n (Fact.out : p.Prime).ne_zero))
    (rep A L p n) (smooth A L p n) le_rfl
  exact Finite.of_equiv _ (restrictScalarsIntEquiv (rep A L p n) 1).symm.toEquiv

/-- The underlying additive representation of the Tate module. -/
abbrev tateZ := TopRep.restrictScalarsInt.obj (tateRep A L p)

/-- The projection of the Tate module to its `n`th level. -/
def proj : tateZ A L p ⟶ levelZ A L p n :=
  TopRep.ofHom
    { toLinearMap := (TateModule.proj (p := p) (A := A.Point (AlgebraicClosure L)) n).toIntLinearMap
      cont := by
        let π : TateMod A L p → Level A L p n := TateModule.proj n
        have hπ : IsLocallyConstant π := TateModule.isLocallyConstant_proj n
        exact hπ.continuous
      isIntertwining' _ := ContinuousLinearMap.ext fun _ ↦ rfl }

/-- Multiplication by `p` from level `n+1` to level `n`. -/
def step : levelZ A L p (n + 1) ⟶ levelZ A L p n :=
  TopRep.ofHom
    { toLinearMap := (tateModuleTransition p (A.Point (AlgebraicClosure L)) n).toIntLinearMap
      cont := by
        let : DiscreteTopology (rep A L p (n + 1)) :=
          inferInstanceAs (DiscreteTopology (Level A L p (n + 1)))
        exact continuous_of_discreteTopology
      isIntertwining' σ := ContinuousLinearMap.ext fun x ↦
        Subtype.ext (map_nsmul (A.act (K := L) σ) p _).symm }

/-- Projecting one level higher and applying the transition recovers the projection. -/
theorem proj_step : proj A L p (n + 1) ≫ step A L p n = proj A L p n := by
  ext x
  exact TateModule.proj_succ (x : TateMod A L p) n

private abbrev mapC {Y Z : TopRep ℤ G} (f : Y ⟶ Z) :=
  ContinuousCohomology.cochainsMap (ContinuousMonoidHom.id _) f

/-- A compatible family of continuous homogeneous one-cochains has a continuous lift. -/
theorem lift_cochains (f : ∀ i, (levelZ A L p i).homogeneousCochains.X 1)
    (hs : ∀ i, (mapC L (step A L p i)).f 1 (f (i + 1)) = f i) :
    ∃ g : (tateZ A L p).homogeneousCochains.X 1, ∀ i, (mapC L (proj A L p i)).f 1 g = f i := by
  let F (i : ℕ) : C(G × G, (levelZ A L p i).V) := (f i).val.uncurry
  let g : C(G × G, (tateZ A L p).V) :=
    ⟨fun x ↦ TateModule.mk (fun i ↦ F i x) (fun i ↦
      congrArg (fun c : (levelZ A L p i).homogeneousCochains.X 1 ↦ c.val x.1 x.2) (hs i)),
      TateModule.continuous_iff.mpr fun i ↦ by
        let : DiscreteTopology (levelZ A L p i) := inferInstanceAs (DiscreteTopology (Level A L p i))
        exact (IsLocallyConstant.iff_continuous (F i)).mpr (F i).continuous⟩
  have hmem : g.curry ∈ (tateZ A L p).ρ.coind₁.coind₁.invariants := by
    intro σ
    ext x y
    apply TateModule.ext
    intro i
    exact congrArg (fun c : C(G, C(G, (levelZ A L p i).V)) ↦ c x y) ((f i).property σ)
  exact ⟨⟨g.curry, hmem⟩, fun i ↦ by apply Subtype.ext; ext x y; rfl⟩

/-- A class in continuous `H²(G_L, T_pA)` vanishes if its projections to `A[p^n]` vanish
for all `n`. The finite-level cohomology in degree one lets us choose compatible primitives. -/
theorem eq_zero_of_forall_proj_eq_zero [CharZero k] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [CharZero L] (x : continuousCohomology 2 (tateZ A L p))
    (hx : ∀ i, ContinuousCohomology.coeffMap (proj A L p i) 2 x = 0) : x = 0 := by
  refine eq_zero_of_all_coeffMap_eq_zero_H2 (proj A L p) (step A L p) (proj_step A L p)
    (fun h ↦ TateModule.ext h) (lift_cochains A L p) ?_ x hx
  intro i u
  have := finite_H1 A L p i
  exact finite_homogeneousCochains_primitives (levelZ A L p i) u

end SectionConjecture.Standard.TateLevels

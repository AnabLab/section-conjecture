import SectionConjecture.Foundations.DegreeZeroClass
import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Functoriality
import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.GradedComm
import TauCeti.RepresentationTheory.Homological.ContCohomology.DegreeCast
import TauCeti.RepresentationTheory.Homological.ContCohomology.HomologySequence

/-!
# Cup products, connecting maps and classes of degree zero

Two identities for cup products in the continuous cohomology of a compact group:

* `delta_cup_left`: `δ x ⌣ y = δ (x ⌣ y)` in every bidegree, for compatible pairings of two short
  exact sequences of discrete modules with a fixed module (J. Neukirch, A. Schmidt, K. Wingberg,
  *Cohomology of Number Fields*, 2nd ed., Springer, 2008, (1.4.3)). TauCeti has this
  for the explicit model in total degree at most two, and `HochschildSerreCup.delta_cup_one_two` is
  the case of bidegree `(1, 2)`;
* `degreeZeroClass_cup`: the cup product with the class of an invariant vector on the left is the
  map induced by pairing with that vector.

In both, the two sides live in degrees that are equal but not definitionally so, and
`TauCeti.ContinuousCohomology.degreeCast` transports between them.
-/

namespace SectionConjecture.Standard

open CategoryTheory TauCeti TauCeti.ContCohomology _root_.ContinuousCohomology
open TauCeti.ContinuousCohomology (coeffMap degreeCast degreeZeroClass cocyclesDegreeCast)

section Delta

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {A₁ B₁ C₁ A₂ B₂ C₂ Y : Type}
  [AddCommGroup A₁] [TopologicalSpace A₁] [DiscreteTopology A₁] [DistribMulAction G A₁]
  [AddCommGroup B₁] [TopologicalSpace B₁] [DiscreteTopology B₁] [DistribMulAction G B₁]
  [ContinuousSMul G B₁]
  [AddCommGroup C₁] [TopologicalSpace C₁] [DiscreteTopology C₁] [DistribMulAction G C₁]
  [AddCommGroup A₂] [TopologicalSpace A₂] [DiscreteTopology A₂] [DistribMulAction G A₂]
  [AddCommGroup B₂] [TopologicalSpace B₂] [DiscreteTopology B₂] [DistribMulAction G B₂]
  [ContinuousSMul G B₂]
  [AddCommGroup C₂] [TopologicalSpace C₂] [DiscreteTopology C₂] [DistribMulAction G C₂]
  [AddCommGroup Y] [TopologicalSpace Y] [DiscreteTopology Y] [DistribMulAction G Y]
  (S₁ : DiscreteShortExact G A₁ B₁ C₁) (S₂ : DiscreteShortExact G A₂ B₂ C₂)
  (PA : TopPairing (ofDiscreteModule ℤ G A₁) (ofDiscreteModule ℤ G Y) (ofDiscreteModule ℤ G A₂))
  (PB : TopPairing (ofDiscreteModule ℤ G B₁) (ofDiscreteModule ℤ G Y) (ofDiscreteModule ℤ G B₂))
  (PC : TopPairing (ofDiscreteModule ℤ G C₁) (ofDiscreteModule ℤ G Y) (ofDiscreteModule ℤ G C₂))

/-- A cocycle with values in the quotient lifts to a cochain whose differential represents the image
of its class under the connecting map. -/
private theorem exists_lift_delta (m : ℕ) (z : cocycles (ofDiscreteModule ℤ G C₁) m) :
    ∃ (ℓ : (TopRep.homogeneousCochains (ofDiscreteModule ℤ G B₁)).X m)
      (zA : cocycles (ofDiscreteModule ℤ G A₁) (m + 1)),
      (S₁.continuousCochainsShortExact.g.f m).hom ℓ =
        (TopRep.homogeneousCochains (ofDiscreteModule ℤ G C₁)).iCycles m z ∧
      (S₁.continuousCochainsShortExact.f.f (m + 1)).hom
          ((TopRep.homogeneousCochains (ofDiscreteModule ℤ G A₁)).iCycles (m + 1) zA) =
        (S₁.continuousCochainsShortExact.X₂.d m (m + 1)).hom ℓ ∧
      S₁.delta m (π (ofDiscreteModule ℤ G C₁) m z) = π (ofDiscreteModule ℤ G A₁) (m + 1) zA := by
  obtain ⟨ℓ, hℓ⟩ := S₁.continuousCochainsShortExact_g_surjective m
    ((TopRep.homogeneousCochains (ofDiscreteModule ℤ G C₁)).iCycles m z)
  have hgd : (S₁.continuousCochainsShortExact.g.f (m + 1)).hom
      ((S₁.continuousCochainsShortExact.X₂.d m (m + 1)).hom ℓ) = 0 := by
    have h := ConcreteCategory.congr_hom (S₁.continuousCochainsShortExact.g.comm m (m + 1)) ℓ
    simp only [ConcreteCategory.comp_apply] at h
    rw [← h, hℓ]
    exact (TopRep.homogeneousCochains (ofDiscreteModule ℤ G C₁)).d_iCycles_apply (m + 1) z
  obtain ⟨a, ha⟩ := (S₁.continuousCochainsShortExact_exact (m + 1) _).1 hgd
  have hda : (S₁.continuousCochainsShortExact.X₁.d (m + 1) (m + 2)).hom a = 0 := by
    apply S₁.continuousCochainsShortExact_f_injective (m + 2)
    have h := ConcreteCategory.congr_hom
      (S₁.continuousCochainsShortExact.f.comm (m + 1) (m + 2)) a
    simp only [ConcreteCategory.comp_apply] at h
    rw [map_zero, ← h, ha]
    have h2 := ConcreteCategory.congr_hom
      (S₁.continuousCochainsShortExact.X₂.d_comp_d m (m + 1) (m + 2)) ℓ
    simpa only [ConcreteCategory.comp_apply, TopModuleCat.hom_zero_apply] using h2
  let zA : cocycles (ofDiscreteModule ℤ G A₁) (m + 1) :=
    (TopRep.homogeneousCochains (ofDiscreteModule ℤ G A₁)).cyclesMkOfEq a (m + 2)
      (CochainComplex.next ℕ (m + 1)) hda
  have hzA : (TopRep.homogeneousCochains (ofDiscreteModule ℤ G A₁)).iCycles (m + 1) zA = a :=
    HomologicalComplex.iCycles_cyclesMkOfEq _ _ _ _ _
  have hd : (S₁.continuousCochainsShortExact.f.f (m + 1)).hom
      ((TopRep.homogeneousCochains (ofDiscreteModule ℤ G A₁)).iCycles (m + 1) zA) =
      (S₁.continuousCochainsShortExact.X₂.d m (m + 1)).hom ℓ := by
    rw [hzA]
    exact ha
  exact ⟨ℓ, zA, hℓ, hd, S₁.delta_apply m z ℓ hℓ zA hd⟩

omit [CompactSpace G] in
/-- The identity of the coefficients induces the identity on cochains. -/
private theorem cochainsMap_id_apply (n : ℕ)
    (v : (TopRep.homogeneousCochains (ofDiscreteModule ℤ G Y)).X n) :
    ((cochainsMap (ContinuousMonoidHom.id G) (𝟙 (ofDiscreteModule ℤ G Y))).f n).hom v = v := by
  rw [cochainsMap_id]
  rfl

omit [CompactSpace G] [ContinuousSMul G B₂] in
/-- The inclusion of a short exact sequence commutes with the transport of degrees. -/
private theorem incl_XIsoOfEq {j k : ℕ} (hk : j = k)
    (w : (TopRep.homogeneousCochains (ofDiscreteModule ℤ G A₂)).X j) :
    (S₂.continuousCochainsShortExact.f.f k).hom
        (((TopRep.homogeneousCochains (ofDiscreteModule ℤ G A₂)).XIsoOfEq hk).hom w) =
      ((TopRep.homogeneousCochains (ofDiscreteModule ℤ G B₂)).XIsoOfEq hk).hom
        ((S₂.continuousCochainsShortExact.f.f j).hom w) := by
  subst hk
  rfl

/-- **Connecting maps and cup products in the first variable** (NSW, (1.4.3)). Let
`0 → A₁ → B₁ → C₁ → 0` and `0 → A₂ → B₂ → C₂ → 0` be short exact sequences of discrete
`G`-modules, with pairings `A₁ × Y → A₂`, `B₁ × Y → B₂` and `C₁ × Y → C₂` compatible with the
maps of the sequences. Then `δ x ⌣ y = δ (x ⌣ y)` for `x ∈ Hᵐ(G, C₁)` and `y ∈ Hⁿ(G, Y)`, with no
sign. On cochains: lift a cocycle `z` representing `x` to `ℓ`, so that `d ℓ` represents `δ x`; then
`ℓ ⌣ y` lifts `z ⌣ y`, and `d (ℓ ⌣ y) = d ℓ ⌣ y` by the Leibniz rule. -/
theorem delta_cup_left (hincl : ∀ a y, S₂.incl (PA.bil a y) = PB.bil (S₁.incl a) y)
    (hproj : ∀ b y, S₂.proj (PB.bil b y) = PC.bil (S₁.proj b) y) (m n : ℕ)
    (x : continuousCohomology m (ofDiscreteModule ℤ G C₁))
    (y : continuousCohomology n (ofDiscreteModule ℤ G Y)) :
    PA.cup (m + 1) n (S₁.delta m x) y =
      (degreeCast (ofDiscreteModule ℤ G A₂) (Nat.add_right_comm m n 1)).hom
        (S₂.delta (m + n) (PC.cup m n x y)) := by
  obtain ⟨z, rfl⟩ := (TopRep.homogeneousCochains (ofDiscreteModule ℤ G C₁)).homologyπ_surjective m x
  obtain ⟨b, rfl⟩ := (TopRep.homogeneousCochains (ofDiscreteModule ℤ G Y)).homologyπ_surjective n y
  obtain ⟨ℓ, zA, hℓ, hd, hδ₁⟩ := exists_lift_delta S₁ m z
  have hdeg : m + 1 + n = m + n + 1 := Nat.add_right_comm m 1 n
  let β := (TopRep.homogeneousCochains (ofDiscreteModule ℤ G Y)).iCycles n b
  -- the connecting map of `S₂` on `z ⌣ b`, lifted to `ℓ ⌣ b`
  have hx₂ : (S₂.continuousCochainsShortExact.g.f (m + n)).hom (PB.cupCochain m n ℓ β) =
      (TopRep.homogeneousCochains (ofDiscreteModule ℤ G C₂)).iCycles (m + n)
        (PC.cupCocycles m n z b) := by
    refine Eq.trans ?_ (PC.iCycles_cupCocycles m n z b).symm
    exact (PB.cupCochain_cochainsMap PC (ContinuousMonoidHom.id G)
      S₁.toShortComplex.g (𝟙 _) S₂.toShortComplex.g hproj m n ℓ β).trans
        (congrArg₂ (fun u v ↦ PC.cupCochain m n u v) hℓ (cochainsMap_id_apply n β))
  have hx₁ : (S₂.continuousCochainsShortExact.f.f (m + n + 1)).hom
      ((TopRep.homogeneousCochains (ofDiscreteModule ℤ G A₂)).iCycles (m + n + 1)
        (cocyclesDegreeCast hdeg (PA.cupCocycles (m + 1) n zA b))) =
      (S₂.continuousCochainsShortExact.X₂.d (m + n) (m + n + 1)).hom
        (PB.cupCochain m n ℓ β) := by
    rw [TauCeti.ContinuousCohomology.iCycles_cocyclesDegreeCast, TopPairing.iCycles_cupCocycles]
    have hl := PB.cupCochain_leibniz m n ℓ β
    rw [(TopRep.homogeneousCochains (ofDiscreteModule ℤ G Y)).d_iCycles_apply, map_zero,
      smul_zero, add_zero] at hl
    refine Eq.trans ?_ hl.symm
    refine (incl_XIsoOfEq S₂ hdeg _).trans (congrArg _ ?_)
    exact (PA.cupCochain_cochainsMap PB (ContinuousMonoidHom.id G)
      S₁.toShortComplex.f (𝟙 _) S₂.toShortComplex.f hincl (m + 1) n _ β).trans
        (congrArg₂ (fun u v ↦ PB.cupCochain (m + 1) n u v) hd (cochainsMap_id_apply n β))
  have hδ₂ := S₂.delta_apply (m + n) (PC.cupCocycles m n z b) _ hx₂ _ hx₁
  rw [TauCeti.ContinuousCohomology.π_cocyclesDegreeCast] at hδ₂
  refine (congrArg (fun v ↦ PA.cup (m + 1) n v (π _ n b)) hδ₁).trans ?_
  refine Eq.trans ?_ (congrArg _ ((congrArg _ (PC.cup_π m n z b)).trans hδ₂)).symm
  rw [TopPairing.cup_π, ← ConcreteCategory.comp_apply,
    TauCeti.ContinuousCohomology.degreeCast_hom_comp_degreeCast_hom]
  simp

end Delta

section Zero

variable {k : Type} [CommRing k] [TopologicalSpace k]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {X Y Z : TopRep.{0} k G}

/-- **The cup product with the class of an invariant vector** `u` on the left is the map induced by
`y ↦ P u y`. The right-hand side is transported from degree `n` to the degree `0 + n` of the cup
product. -/
theorem degreeZeroClass_cup (P : TopPairing X Y Z) (n : ℕ) (u : X.V)
    (hu : ∀ g : G, X.ρ g u = u) (y : continuousCohomology n Y) :
    P.cup 0 n (degreeZeroClass X u hu) y =
      (degreeCast Z (Nat.zero_add n).symm).hom
        (coeffMap (X := Y) (Y := Z)
          (Foundations.ContinuousCoinduction.pairingHom (MonoidHom.id G) P u hu) n y) := by
  rw [P.cup_zero_eq_flip]
  exact congrArg _ (Foundations.cup_degreeZeroClass P.flip n y u hu)

end Zero

end SectionConjecture.Standard

import OAI.NumberTheory.Transcendence.Geo.Deligne.BaseChange
import SectionConjecture.LogBound.PeriodBoxes.CoverBounds

/-!
# Trace estimates at every embedding of the coefficient fields

Proof-GroundFields §4 and trmark 437–448. For a finite extension,
the inverse image of the rational origin consists of the origin of
the base change. Project the complement of the given open down the
finite map and remove that image. On the smaller ground open the
composite cover is finite. All the conjugate sheets are then covered
by the same estimate, with no selection of an embedding.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PeriodBoxes.Cut
noncomputable section

open SAV AlgebraicGeometry OAI.NumberTheory.Transcendence CategoryTheory
open Vertical Trace

variable {F : Type} [Field F] {A : AbVar F}

private theorem fibre {K : Type} [Field K] {f : F →+* K}
    {G : AGp (Sp K)} (a : AGp.Cart (Sp.map f) G (model A))
    (x : G.alg.X) (hx : a.alg.hom x = (0 : (model A).ratPt).val.support) :
    x = (0 : G.ratPt).val.support := by
  let i := SFT.Cart.base (Sp.map f)
  let z := (model A).alg.sectionEquiv (0 : (model A).ratPt)
  let t := i.liftMap a.alg z
  have hr : Set.range t.hom = a.alg.hom ⁻¹' Set.range z.hom :=
    SnPair.range_pullback (i.comm_liftMap a.alg z).pb
  have hu (y : G.alg.X) (hy : a.alg.hom y = (0 : (model A).ratPt).val.support) :
      y = t.hom (IsLocalRing.closedPoint K) := by
    have h : y ∈ Set.range t.hom := hr.symm ▸
      (show a.alg.hom y ∈ Set.range z.hom from ⟨IsLocalRing.closedPoint F, hy.symm⟩)
    obtain ⟨p, rfl⟩ := h
    exact congrArg t.hom (Subsingleton.elim _ _)
  refine (hu x hx).trans (hu _ ?_).symm
  rw [← Scheme.pt.support_pt, ← a.pt_val rfl, map_zero, AGp.support_zero_pt]

private theorem finite_projection {K : Type} [Field K] {f : F →+* K} (hf : f.Finite)
    {G : AGp (Sp K)} (a : AGp.Cart (Sp.map f) G (model A)) :
    IsFinite a.alg.hom :=
  MorphismProperty.of_isPullback a.alg.pb.flip
    (show IsFinite (Sp.map f) from (IsFinite.SpecMap_iff (CommRingCat.ofHom f)).mpr hf)

/-- Shrink on the ground model before fixing a complex embedding. -/
theorem shrink {K : Type} [Field K] {f : F →+* K} (hf : f.Finite)
    {G : AGp (Sp K)} (a : AGp.Cart (Sp.map f) G (model A))
    (W : G.alg.X.Opens) (hW : (0 : G.ratPt).val.support ∈ W) :
    ∃ U : (model A).alg.X.Opens, (0 : (model A).ratPt).val.support ∈ U ∧
      a.alg.hom ⁻¹ᵁ U ≤ W := by
  have := finite_projection hf a
  let U : (model A).alg.X.Opens := ⟨(a.alg.hom '' (W : Set G.alg.X)ᶜ)ᶜ,
    (a.alg.hom.isClosedMap _ W.isOpen.isClosed_compl).isOpen_compl⟩
  refine ⟨U, ?_, ?_⟩
  · rintro ⟨x, hx, he⟩
    exact hx ((fibre a x he).symm ▸ hW)
  · intro x hx
    by_contra h
    exact hx ⟨x, h, rfl⟩

variable [Algebra F ℂ] {g : ℕ} (q : Origin A g) (hg : 0 < g) {ι : Type*} [Fintype ι]

/-- A single trace domain and growth bound work on every sheet over
every extension of the ground embedding. Different indices may use
different finite coefficient fields. -/
theorem conjugates {K : ι → Type} [∀ i, Field (K i)] {f : ∀ i, F →+* K i}
    (hf : ∀ i, (f i).Finite) {G : ∀ i, AGp (Sp (K i))}
    (a : ∀ i, AGp.Cart (Sp.map (f i)) (G i) (model A))
    (W : ∀ i, (G i).alg.X.Opens)
    (hW : ∀ i, (0 : (G i).ratPt).val.support ∈ W i)
    {Y : ι → Scheme.{0}} (π : ∀ i, Y i ⟶ (G i).alg.X)
    (hπ : ∀ i U, IsAffineOpen U → U ≤ W i → ((π i).app U).hom.Finite)
    (w : ∀ i, (Y i).Raw) (hw : ∀ i, (Y i).RegOn (π i ⁻¹ᵁ W i) (w i)) :
    ∃ (V : ι → Cut A), (∀ i, (a i).alg.hom ⁻¹ᵁ (V i).locus ≤ W i) ∧
      ∃ C > (0 : ℝ), ∀ (c : Coordinates A (2 * g)) (L : ℝ), 0 ≤ L →
        ∀ z ∈ ((divisors q V hg).sections c).region.domain L,
        ∀ i (y : (Y i).pt ℂ), (a i).alg.hom.pt ((π i).pt y) =
          ((model A).exp (base F ℂ) (q.lie z)).val →
          ‖y.eval (w i)‖ ≤ Real.exp (C * (1 + L)) := by
  choose U hU hUW using fun i => shrink (hf i) (a i) (W i) (hW i)
  let r (i : ι) := π i ≫ (a i).alg.hom
  have hr (i : ι) (T) (ht : IsAffineOpen T) (hi : T ≤ U i) : ((r i).app T).hom.Finite := by
    have := finite_projection (hf i) (a i)
    have h : (a i).alg.hom ⁻¹ᵁ T ≤ W i := fun x hx => hUW i (hi hx)
    exact (hπ i _ (ht.preimage _) h).comp ((a i).alg.hom.finite_app T ht)
  have hw' (i : ι) : (Y i).RegOn (r i ⁻¹ᵁ U i) (w i) :=
    fun x hx => hw i x (hUW i hx)
  obtain ⟨V, hV, h⟩ := simultaneous q hg U hU r hr w hw'
  exact ⟨V, fun i x hx => hUW i (hV i hx), h⟩

end
end SectionConjecture.LogBound.PeriodBoxes.Cut

import SectionConjecture.Standard.InfinitesimalLifting.Scaling
import SectionConjecture.Standard.InfinitesimalLifting.Pushout
import Mathlib.AlgebraicGeometry.AffineTransitionLimit

/-!
# Adjusting a lift on a principal open

A pair of lifts that agree on a square-zero closed subscheme gives a morphism
out of the pushout. Local finite presentation descends this morphism to a finite
stage of the scaling system. Evaluating at the two projections and their affine
combinations gives the prescribed adjustments on the intersection.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace SectionConjecture.Standard.Infinitesimal

variable {R S A B C : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B] [CommRing C]

variable {q : R →+* S} {v : A →+* B} {α : R →+* A} {x : R}

open AlgebraicGeometry

namespace Clearing

variable (d : Clearing q v α x)

/-- The diagonal maps into all the stages of the scaling system. -/
def diag (q : R →+* S) : R →+* pairs q q :=
  pairHom (RingHom.id _) (RingHom.id _) fun _ ↦ rfl

/-- The diagonal in the graph ring after passing to the limit. -/
def graphDiag (v : A →+* B) (α : R →+* A) : R →+* pairs (v.comp α) v :=
  pairHom (RingHom.id _) α fun _ ↦ rfl

/-- Scaling acts trivially on the diagonal. -/
theorem scale_diag (q : R →+* S) (hsq : ∀ a b, q a = 0 → q b = 0 → a * b = 0) (t : R) :
    (scale q hsq t).comp (diag q) = diag q := by
  ext1 z
  apply pairs_ext
  · rfl
  · rw [RingHom.comp_apply, scale_right]
    change z + t * (z - z) = z
    ring

/-- Each stage has the same diagonal in the graph ring. -/
theorem leg_diag (n : ℕ) : (d.leg n).comp (diag q) = graphDiag v α := by
  ext1 z
  apply pairs_ext
  · rfl
  · rw [RingHom.comp_apply, leg_right]
    change α z + _ * α (z - z) = α z
    simp

/-- Finite presentation descends a morphism from the graph ring to a finite stage.
Here the base morphism is kept fixed at every stage. -/
theorem exists_stage (d : Clearing q v α x) {X Y : Scheme} (f : X ⟶ Y)
    [LocallyOfFinitePresentation f] (b : Spec (.of R) ⟶ Y)
    (a : Spec (.of (pairs (v.comp α) v)) ⟶ X)
    (ha : a ≫ f = Spec.map (CommRingCat.ofHom (graphDiag v α)) ≫ b) :
    ∃ (n : ℕ) (g : Spec (.of (pairs q q)) ⟶ X),
      Spec.map (CommRingCat.ofHom (d.leg n)) ≫ g = a ∧
        g ≫ f = Spec.map (CommRingCat.ofHom (diag q)) ≫ b := by
  let D := d.system.op ⋙ Scheme.Spec
  let c : Cone D := Scheme.Spec.mapCone d.systemCocone.op
  let hc : IsLimit c := isLimitOfPreserves Scheme.Spec d.systemColimit.op
  let t : D ⟶ (Functor.const _).obj Y :=
    { app i := Spec.map (CommRingCat.ofHom (diag q)) ≫ b
      naturality := fun i j h ↦ by
        change Spec.map (CommRingCat.ofHom (scale q d.sq (x ^ (i.unop - j.unop)))) ≫
          Spec.map (CommRingCat.ofHom (diag q)) ≫ b =
            (Spec.map (CommRingCat.ofHom (diag q)) ≫ b) ≫ 𝟙 Y
        rw [Category.comp_id, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, scale_diag] }
  have ht : c.π ≫ t = (Functor.const _).map (a ≫ f) := by
    apply NatTrans.ext
    funext i
    change Spec.map (CommRingCat.ofHom (d.leg i.unop)) ≫
      Spec.map (CommRingCat.ofHom (diag q)) ≫ b = a ≫ f
    rw [ha, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, leg_diag]
  have : ∀ i, CompactSpace (D.obj i) := fun i ↦
    inferInstanceAs (CompactSpace (Spec (CommRingCat.of (pairs q q))))
  have : ∀ i, QuasiSeparatedSpace (D.obj i) := fun i ↦
    inferInstanceAs (QuasiSeparatedSpace (Spec (CommRingCat.of (pairs q q))))
  have : ∀ {i j} (h : i ⟶ j), IsAffineHom (D.map h) := by
    intro i j h
    change IsAffineHom (Spec.map (CommRingCat.ofHom (scale q d.sq (x ^ (i.unop - j.unop)))))
    infer_instance
  obtain ⟨i, g, hg, hgf⟩ :=
    Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation D t f c hc a ht
  exact ⟨i.unop, g, hg, hgf⟩

end Clearing

/-- The pullback ring of a square-zero extension and an arbitrary homomorphism
represents the corresponding pushout of affine schemes. -/
theorem pushout_pairs (u : R →+* B) (v : A →+* B) (hv : Function.Surjective v)
    (hv₂ : ∀ a b, v a = 0 → v b = 0 → a * b = 0) :
    IsPushout (Spec.map (CommRingCat.ofHom u)) (Spec.map (CommRingCat.ofHom v))
      (Spec.map (CommRingCat.ofHom (left u v))) (Spec.map (CommRingCat.ofHom (right u v))) :=
  isPushout_specMap_of_ringPullback _ _ _ _ (RingHom.ext (agree u v))
    (existsUnique_pair u v) hv hv₂

/-- Two lifts with common reduction combine into a map from the doubled affine scheme. -/
theorem exists_pairMap (v : A →+* B) (hv : Function.Surjective v)
    (hv₂ : ∀ a b, v a = 0 → v b = 0 → a * b = 0)
    {X : Scheme} (l m : Spec (.of A) ⟶ X)
    (h : Spec.map (CommRingCat.ofHom v) ≫ l = Spec.map (CommRingCat.ofHom v) ≫ m) :
    ∃ M : Spec (.of (pairs v v)) ⟶ X,
      Spec.map (CommRingCat.ofHom (left v v)) ≫ M = l ∧
      Spec.map (CommRingCat.ofHom (right v v)) ≫ M = m := by
  have po := pushout_pairs v v hv hv₂
  exact ⟨po.desc l m h, po.inl_desc _ _ _, po.inr_desc _ _ _⟩

/-- Localize the remaining unlocalized coordinate of the graph ring. -/
def graphMap (v : A →+* B) (α : R →+* A) :
    pairs (v.comp α) v →+* pairs v v :=
  pairHom (α.comp (left (v.comp α) v)) (right (v.comp α) v)
    (fun z ↦ agree (v.comp α) v z)

/-- Multiplication by the denominator recovers interpolation before localization. -/
theorem graphMap_mix (d : Clearing q v α x) (c : R) (n : ℕ) :
    (mix v d.sq' (α c * α x ^ n)).comp ((graphMap v α).comp (d.leg n)) =
      α.comp (mix q d.sq c) := by
  ext1 z
  change α (left (v.comp α) v (d.leg n z)) + α c * α x ^ n *
    (right (v.comp α) v (d.leg n z) - α (left (v.comp α) v (d.leg n z))) =
    α (left q q z + c * (right q q z - left q q z))
  rw [d.leg_right, d.leg_left, add_sub_cancel_left, map_add, map_mul, mul_assoc (α c),
    ← mul_assoc (α x ^ n), d.cancel_pow, one_mul]

/-- Evaluation on the diagonal is independent of the interpolation parameter. -/
theorem mix_diag (q : R →+* S) (hsq : ∀ a b, q a = 0 → q b = 0 → a * b = 0) (c : R) :
    (mix q hsq c).comp (Clearing.diag q) = RingHom.id R := by
  ext1 z
  change z + c * (z - z) = z
  ring

/-- A lift can be adjusted over a principal open by any multiple of a sufficiently
high power of its defining element, without changing its reduction or its base map.
This is the denominator-clearing step of the infinitesimal lifting criterion. -/
theorem exists_adjust (d : Clearing q v α x) (hv : Function.Surjective v)
    {X Y : Scheme} (f : X ⟶ Y) [LocallyOfFinitePresentation f] (b : Spec (.of R) ⟶ Y)
    (l : Spec (.of R) ⟶ X) (hl : l ≫ f = b)
    (M : Spec (.of (pairs v v)) ⟶ X)
    (hml : Spec.map (CommRingCat.ofHom (left v v)) ≫ M = Spec.map (CommRingCat.ofHom α) ≫ l)
    (hmr : Spec.map (CommRingCat.ofHom (right v v)) ≫ M ≫ f = Spec.map (CommRingCat.ofHom α) ≫ b) :
    ∃ n : ℕ, ∀ c : R, ∃ l' : Spec (.of R) ⟶ X,
      Spec.map (CommRingCat.ofHom q) ≫ l' = Spec.map (CommRingCat.ofHom q) ≫ l ∧
      l' ≫ f = b ∧ Spec.map (CommRingCat.ofHom α) ≫ l' =
        Spec.map (CommRingCat.ofHom (mix v d.sq' (α c * α x ^ n))) ≫ M := by
  let m := Spec.map (CommRingCat.ofHom (right v v)) ≫ M
  have po := pushout_pairs v v hv d.sq'
  have pg := pushout_pairs (v.comp α) v hv d.sq'
  have h : Spec.map (CommRingCat.ofHom (v.comp α)) ≫ l =
      Spec.map (CommRingCat.ofHom v) ≫ m := by
    rw [CommRingCat.ofHom_comp, Spec.map_comp_assoc, ← hml, ← Category.assoc, po.w]
    exact Category.assoc _ _ _
  let a := pg.desc l m h
  have ha₁ : Spec.map (CommRingCat.ofHom (left (v.comp α) v)) ≫ a = l :=
    pg.inl_desc _ _ _
  have ha₂ : Spec.map (CommRingCat.ofHom (right (v.comp α) v)) ≫ a = m :=
    pg.inr_desc _ _ _
  have ha : a ≫ f = Spec.map (CommRingCat.ofHom (Clearing.graphDiag v α)) ≫ b := by
    apply pg.hom_ext
    · rw [← Category.assoc, ha₁, hl, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]
      change b = Spec.map (𝟙 (CommRingCat.of R)) ≫ b
      rw [Spec.map_id, Category.id_comp]
    · rw [← Category.assoc, ha₂, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]
      exact (Category.assoc _ _ _).trans hmr
  have hM : Spec.map (CommRingCat.ofHom (graphMap v α)) ≫ a = M := by
    apply po.hom_ext
    · rw [← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, hml]
      change Spec.map (CommRingCat.ofHom (α.comp (left (v.comp α) v))) ≫ a = _
      rw [CommRingCat.ofHom_comp, Spec.map_comp_assoc, ha₁]
    · rw [← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]
      exact ha₂
  obtain ⟨n, g, hg, hgf⟩ := d.exists_stage f b a ha
  have hlg : Spec.map (CommRingCat.ofHom (left q q)) ≫ g = l := by
    rw [← ha₁, ← hg, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]
    rfl
  refine ⟨n, fun c ↦ ⟨Spec.map (CommRingCat.ofHom (mix q d.sq c)) ≫ g, ?_, ?_, ?_⟩⟩
  · rw [← hlg, ← Spec.map_comp_assoc, ← Spec.map_comp_assoc,
      ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp,
      show q.comp (mix q d.sq c) = q.comp (left q q) from RingHom.ext (mix_eq q d.sq c)]
  · rw [Category.assoc, hgf, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, mix_diag]
    change Spec.map (𝟙 (CommRingCat.of R)) ≫ b = b
    rw [Spec.map_id, Category.id_comp]
  · rw [← hM, ← hg, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp,
      ← graphMap_mix d c n, CommRingCat.ofHom_comp, Spec.map_comp_assoc,
      CommRingCat.ofHom_comp, Spec.map_comp_assoc]

end SectionConjecture.Standard.Infinitesimal

import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import OAI.NumberTheory.ShaAV.Pow.Affine
import SectionConjecture.Standard.InfinitesimalLifting.Gluing
import SectionConjecture.Standard.InfinitesimalLifting.Localization
import SectionConjecture.Standard.InfinitesimalLifting.Adjustment

/-!
# Infinitesimal lifting for smooth morphisms: local lifts and gluing

The two steps of the proof that a smooth morphism `f : X → Y` is formally smooth (Stacks
Project, Tag 02H6, proof of Lemma 37.11.7). Let `Spec D' → Spec D` be a first-order thickening
of affine schemes, given by a surjection `g : D → D'` whose kernel has square zero.

* Local lifts exist: every point of `Spec D` lies in a basic open `D(r)` over which the lifting
  problem is solved, because `a` maps `D(g r)` into an affine open of `X` lying over an affine
  open of `Y`, and there smoothness of the ring map gives the lift
  (`exists_localLift_of_smooth`).
* Local lifts can be adjusted to agree on overlaps and then glued
  (`exists_lift_of_smooth_of_span`).
-/

open AlgebraicGeometry CategoryTheory SAV.Infinitesimal

namespace SectionConjecture.Standard

variable {D D' : Type} [CommRing D] [CommRing D']

/-- Lifting along a square-zero thickening of rings for a smooth ring map. -/
theorem exists_ringHom_lift_of_smooth {A B : CommRingCat.{0}} (ψ : A ⟶ B) (hψ : ψ.hom.Smooth)
    (g : D →+* D') (hg : Function.Surjective g) (h₂ : ∀ s t, g s = 0 → g t = 0 → s * t = 0)
    (α : B ⟶ .of D') (β : A ⟶ .of D) (h : ψ ≫ α = β ≫ CommRingCat.ofHom g) :
    ∃ φ : B ⟶ .of D, ψ ≫ φ = β ∧ φ ≫ CommRingCat.ofHom g = α := by
  let := ψ.hom.toAlgebra
  let := β.hom.toAlgebra
  let : Algebra A D' := (g.comp β.hom).toAlgebra
  have : Algebra.Smooth A B := hψ
  let gA : D →ₐ[A] D' := { g with commutes' := fun _ => rfl }
  let αA : B →ₐ[A] D' := { α.hom with commutes' := fun x => congr($(h).hom x) }
  have hnil : IsNilpotent (RingHom.ker (gA : D →+* D')) := by
    refine ⟨2, ?_⟩
    rw [sq, Ideal.zero_eq_bot, eq_bot_iff, Ideal.mul_le]
    intro r hr s hs
    rw [Ideal.mem_bot]
    exact h₂ r s (RingHom.mem_ker.mp hr) (RingHom.mem_ker.mp hs)
  let φ := Algebra.FormallySmooth.liftOfSurjective αA gA hg hnil
  refine ⟨CommRingCat.ofHom φ.toRingHom, ?_, ?_⟩
  · ext x
    exact φ.commutes x
  · ext x
    exact Algebra.FormallySmooth.liftOfSurjective_apply αA gA hg hnil x

/-- Infinitesimal lifting when the given point lands in an affine open `U` of `X` lying over an
affine open `V` of `Y` with `Γ(Y, V) → Γ(X, U)` smooth. -/
theorem exists_lift_of_affineOpen {X Y : Scheme.{0}} (f : X ⟶ Y) (g : D →+* D')
    (hg : Function.Surjective g) (h₂ : ∀ s t, g s = 0 → g t = 0 → s * t = 0)
    (a : Spec (.of D') ⟶ X) (b : Spec (.of D) ⟶ Y)
    (h : a ≫ f = Spec.map (CommRingCat.ofHom g) ≫ b) {U : X.Opens} (hU : IsAffineOpen U)
    {V : Y.Opens} (hV : IsAffineOpen V) (e : U ≤ f ⁻¹ᵁ V) (hf : (f.appLE V U e).hom.Smooth)
    (ha : ∀ y, a y ∈ U) :
    ∃ l : Spec (.of D) ⟶ X, Spec.map (CommRingCat.ofHom g) ≫ l = a ∧ l ≫ f = b := by
  have hb : ∀ z, b z ∈ V := by
    intro z
    obtain ⟨y, rfl⟩ := specMap_surjective_of_sq_eq_zero g hg h₂ z
    rw [← Scheme.Hom.comp_apply, ← h, Scheme.Hom.comp_apply]
    exact e (ha y)
  obtain ⟨p, rfl⟩ := affine_exists hU a ha
  obtain ⟨q, rfl⟩ := affine_exists hV b hb
  rw [post_affine _ _ _ hV e, pre_affine] at h
  obtain ⟨φ, h1, h2⟩ := exists_ringHom_lift_of_smooth _ hf g hg h₂ p q (affine_injective _ h)
  exact ⟨affine hU φ, by rw [pre_affine, h2], by rw [post_affine _ _ _ hV e, h1]⟩

/-- **Local lifts.** For a smooth `f`, every point of `Spec D` lies in a basic open `D(r)` over
which the lifting problem has a solution. -/
theorem exists_localLift_of_smooth {X Y : Scheme.{0}} (f : X ⟶ Y) [Smooth f] (g : D →+* D')
    (hg : Function.Surjective g) (h₂ : ∀ s t, g s = 0 → g t = 0 → s * t = 0)
    (a : Spec (.of D') ⟶ X) (b : Spec (.of D) ⟶ Y)
    (h : a ≫ f = Spec.map (CommRingCat.ofHom g) ≫ b) (x : PrimeSpectrum D) :
    ∃ r, r ∉ x.asIdeal ∧ ∃ l : Spec (.of (Localization.Away r)) ⟶ X,
      Spec.map (CommRingCat.ofHom (Localization.awayMap g r)) ≫ l =
        Spec.map (CommRingCat.ofHom (algebraMap D' (Localization.Away (g r)))) ≫ a ∧
      l ≫ f = Spec.map (CommRingCat.ofHom (algebraMap D (Localization.Away r))) ≫ b := by
  obtain ⟨x', rfl⟩ := specMap_surjective_of_sq_eq_zero g hg h₂ x
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f (a x'))) isOpen_univ
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUV⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (show a x' ∈ f ⁻¹ᵁ V from hxV) (f ⁻¹ᵁ V).2
  obtain ⟨_, ⟨s', rfl⟩, hxs, hsub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
      (show x' ∈ ((a ⁻¹ᵁ U : (Spec (.of D')).Opens) : Set (Spec (.of D'))) from hxU)
      (a ⁻¹ᵁ U).2
  obtain ⟨s, rfl⟩ := hg s'
  refine ⟨s, hxs, ?_⟩
  have hcomm : CommRingCat.ofHom g ≫
      CommRingCat.ofHom (algebraMap D' (Localization.Away (g s))) =
      CommRingCat.ofHom (algebraMap D (Localization.Away s)) ≫
        CommRingCat.ofHom (Localization.awayMap g s) := by
    rw [← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    exact congrArg CommRingCat.ofHom (IsLocalization.map_comp _).symm
  refine exists_lift_of_affineOpen f (Localization.awayMap g s)
    (Localization.awayMap_surjective_iff.mpr fun y => ?_) (awayMap_mul_eq_zero g h₂ s) _ _ ?_
    hU hV (fun _ hy => hUV hy) (f.smooth_appLE hV hU _) fun y => ?_
  · obtain ⟨z, rfl⟩ := hg y
    exact ⟨z, 0, by simp⟩
  · rw [Category.assoc, h, ← Spec.map_comp_assoc, hcomm, Spec.map_comp_assoc]
  · rw [Scheme.Hom.comp_apply]
    apply hsub
    exact (PrimeSpectrum.localization_away_comap_range (Localization.Away (g s)) (g s)).le
      ⟨y, rfl⟩

section Patching

open SectionConjecture.Standard.Infinitesimal

private def swap {A B : Type} [CommRing A] [CommRing B] (v : A →+* B) :
    pairs v v →+* pairs v v :=
  pairHom (right v v) (left v v) fun z ↦ (agree v v z).symm

private theorem left_swap {A B : Type} [CommRing A] [CommRing B] (v : A →+* B) :
    (left v v).comp (swap v) = right v v := rfl

private theorem right_swap {A B : Type} [CommRing A] [CommRing B] (v : A →+* B) :
    (right v v).comp (swap v) = left v v := rfl

private theorem mix_swap {A B : Type} [CommRing A] [CommRing B] (v : A →+* B)
    (hv₂ : ∀ a b, v a = 0 → v b = 0 → a * b = 0) (z : A) :
    mix v hv₂ z = (mix v hv₂ (1 - z)).comp (swap v) := by
  ext1 p
  change left v v p + z * (right v v p - left v v p) =
    right v v p + (1 - z) * (left v v p - right v v p)
  ring

private theorem overlap_lift_reduction {X : Scheme} (g : D →+* D')
    (a : Spec (.of D') ⟶ X) (r s t : D) (ht : t = r * s)
    (l : Spec (.of (Localization.Away r)) ⟶ X)
    (hl : Spec.map (CommRingCat.ofHom (Localization.awayMap g r)) ≫ l =
      Spec.map (CommRingCat.ofHom (algebraMap D' (Localization.Away (g r)))) ≫ a) :
    Spec.map (CommRingCat.ofHom (Localization.awayMap g t)) ≫
      Spec.map (CommRingCat.ofHom (toOverlap r s t ht)) ≫ l =
      Spec.map (CommRingCat.ofHom (algebraMap D' (Localization.Away (g t)))) ≫ a := by
  rw [← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, toOverlap_naturality,
    CommRingCat.ofHom_comp, Spec.map_comp_assoc, hl, ← Spec.map_comp_assoc,
    ← CommRingCat.ofHom_comp, toOverlap_comp]

/-- Two local lifts of a square-zero thickening can be adjusted to agree on the overlap
of a two-open cover. This is the gluing step of Stacks Project, Tag 02H6, applied to the
infinitesimal lifting in manuscript §2 (`lem:firstjet`). -/
theorem exists_lift_of_smooth_of_coprime {X Y : Scheme} (f : X ⟶ Y) [Smooth f]
    (g : D →+* D') (hg : Function.Surjective g)
    (h₂ : ∀ u v, g u = 0 → g v = 0 → u * v = 0)
    (a : Spec (.of D') ⟶ X) (b : Spec (.of D) ⟶ Y)
    (_h : a ≫ f = Spec.map (CommRingCat.ofHom g) ≫ b)
    (r s : D) (hrs : IsCoprime r s)
    (hloc₁ : HasLiftAway f g a b r) (hloc₂ : HasLiftAway f g a b s) :
    ∃ l : Spec (.of D) ⟶ X, Spec.map (CommRingCat.ofHom g) ≫ l = a ∧ l ≫ f = b := by
  obtain ⟨l₁, hl₁a, hl₁b⟩ := hloc₁
  obtain ⟨l₂, hl₂a, hl₂b⟩ := hloc₂
  let t := r * s
  let α := toOverlap r s t rfl
  let β := toOverlap s r t (mul_comm r s)
  let v := Localization.awayMap g t
  have hα : α.comp (algebraMap D _) = algebraMap D _ := toOverlap_comp r s t rfl
  have hβ : β.comp (algebraMap D _) = algebraMap D _ := toOverlap_comp s r t (mul_comm r s)
  have hv : Function.Surjective v := Localization.awayMap_surjective_iff.mpr fun y => by
    obtain ⟨z, rfl⟩ := hg y
    exact ⟨z, 0, by simp⟩
  have hv₂ := awayMap_mul_eq_zero g h₂ t
  let m₁ := Spec.map (CommRingCat.ofHom α) ≫ l₁
  let m₂ := Spec.map (CommRingCat.ofHom β) ≫ l₂
  have hred : Spec.map (CommRingCat.ofHom v) ≫ m₁ =
      Spec.map (CommRingCat.ofHom v) ≫ m₂ :=
    (overlap_lift_reduction g a r s t rfl l₁ hl₁a).trans
      (overlap_lift_reduction g a s r t (mul_comm r s) l₂ hl₂a).symm
  obtain ⟨M, hM₁, hM₂⟩ := exists_pairMap v hv hv₂ m₁ m₂ hred
  have hbase : Spec.map (CommRingCat.ofHom β) ≫ l₂ ≫ f =
      Spec.map (CommRingCat.ofHom α) ≫ l₁ ≫ f := by
    rw [hl₂b, hl₁b, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, hβ,
      ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, hα]
  have hM₁b : Spec.map (CommRingCat.ofHom (right v v)) ≫ M ≫ f =
      Spec.map (CommRingCat.ofHom α) ≫
        Spec.map (CommRingCat.ofHom (algebraMap D (Localization.Away r))) ≫ b := by
    rw [← Category.assoc, hM₂]
    change (Spec.map (CommRingCat.ofHom β) ≫ l₂) ≫ f = _
    rw [Category.assoc, hbase, hl₁b]
  obtain ⟨n, hadj₁⟩ := exists_adjust (clearing_away g h₂ rfl α hα) hv f _ l₁ hl₁b M hM₁ hM₁b
  let M' := Spec.map (CommRingCat.ofHom (swap v)) ≫ M
  have hM'₁ : Spec.map (CommRingCat.ofHom (left v v)) ≫ M' = m₂ := by
    dsimp only [M']
    rw [← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, left_swap, hM₂]
  have hM'₂ : Spec.map (CommRingCat.ofHom (right v v)) ≫ M' = m₁ := by
    dsimp only [M']
    rw [← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, right_swap, hM₁]
  have hM₂b : Spec.map (CommRingCat.ofHom (right v v)) ≫ M' ≫ f =
      Spec.map (CommRingCat.ofHom β) ≫
        Spec.map (CommRingCat.ofHom (algebraMap D (Localization.Away s))) ≫ b := by
    rw [← Category.assoc, hM'₂]
    change (Spec.map (CommRingCat.ofHom α) ≫ l₁) ≫ f = _
    rw [Category.assoc, ← hbase, hl₂b]
  obtain ⟨k, hadj₂⟩ := exists_adjust (clearing_away g h₂ (mul_comm r s) β hβ) hv f _ l₂ hl₂b
    M' hM'₁ hM₂b
  obtain ⟨c, d, hcd⟩ := hrs.symm.pow (m := n) (n := k)
  obtain ⟨l₁', hl₁'a, hl₁'b, hl₁'mix⟩ := hadj₁ (algebraMap D (Localization.Away r) c)
  obtain ⟨l₂', hl₂'a, hl₂'b, hl₂'mix⟩ := hadj₂ (algebraMap D (Localization.Away s) d)
  let z := α (algebraMap D (Localization.Away r) c) * α (algebraMap D (Localization.Away r) s) ^ n
  let w := β (algebraMap D (Localization.Away s) d) * β (algebraMap D (Localization.Away s) r) ^ k
  have hsum : z + w = 1 := by
    dsimp only [z, w]
    simp only [← RingHom.comp_apply, hα, hβ]
    simpa only [map_add, map_mul, map_pow, map_one] using
      congrArg (algebraMap D (Localization.Away t)) hcd
  have hw : w = 1 - z := by rw [← hsum]; ring
  have hmix : mix v hv₂ z = (mix v hv₂ w).comp (swap v) := by rw [hw, ← mix_swap]
  have hoverlap : Spec.map (CommRingCat.ofHom α) ≫ l₁' =
      Spec.map (CommRingCat.ofHom β) ≫ l₂' := by
    rw [hl₁'mix, hl₂'mix]
    change Spec.map (CommRingCat.ofHom (mix v hv₂ z)) ≫ M =
      Spec.map (CommRingCat.ofHom (mix v hv₂ w)) ≫ Spec.map (CommRingCat.ofHom (swap v)) ≫ M
    rw [← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, hmix]
  exact exists_lift_of_compatible_pair f g a b r s hrs l₁' l₂'
    (hl₁'a.trans hl₁a) hl₁'b (hl₂'a.trans hl₂a) hl₂'b
    (compatible_of_overlap r s l₁' l₂' hoverlap)

end Patching

/-- **Standard result.** **Local lifts along an affine first-order thickening glue for a smooth
morphism** (Stacks Project, Tag 02H6, proof of Lemma 37.11.7). Let `f : X → Y` be smooth and
`g : D → D'` a surjective ring map whose kernel has square zero, with `a : Spec D' → X` and
`b : Spec D → Y` agreeing on `Spec D'`. If the lifting problem has a solution over each basic
open `D(r)`, `r ∈ s`, and `s` generates the unit ideal, then it has a solution over `Spec D`.

The lifts of `a` over the opens of `Spec D` form a torsor under the quasi-coherent sheaf
`Hom(a^* Ω_{X/Y}, Ker g)` (quasi-coherent as `Ω_{X/Y}` is finite locally free), and a torsor
under a quasi-coherent sheaf on an affine scheme is trivial (Stacks, Tag 02FQ, Cohomology,
Lemma 20.4.3, with Tag 01XB, Cohomology of Schemes, Lemma 30.2.2).

We give an elementary patching argument. Induct on the ideal of elements whose
principal opens admit a lift. On a two-open cover the difference of the two lifts
can be scaled because the kernel squares to zero. Local finite presentation
clears denominators on each side, and a Bézout identity for the resulting powers
gives complementary adjustments. -/
theorem exists_lift_of_smooth_of_span {X Y : Scheme.{0}} (f : X ⟶ Y) [Smooth f]
    (g : D →+* D') (hg : Function.Surjective g) (h₂ : ∀ s t, g s = 0 → g t = 0 → s * t = 0)
    (a : Spec (.of D') ⟶ X) (b : Spec (.of D) ⟶ Y)
    (h : a ≫ f = Spec.map (CommRingCat.ofHom g) ≫ b) (s : Set D) (hs : Ideal.span s = ⊤)
    (hloc : ∀ r ∈ s, ∃ l : Spec (.of (Localization.Away r)) ⟶ X,
      Spec.map (CommRingCat.ofHom (Localization.awayMap g r)) ≫ l =
        Spec.map (CommRingCat.ofHom (algebraMap D' (Localization.Away (g r)))) ≫ a ∧
      l ≫ f = Spec.map (CommRingCat.ofHom (algebraMap D (Localization.Away r))) ≫ b) :
    ∃ l : Spec (.of D) ⟶ X, Spec.map (CommRingCat.ofHom g) ≫ l = a ∧ l ≫ f = b := by
  exact exists_lift_of_smooth_of_span_of_pair f g hg h₂ a b h s hs hloc
    (exists_lift_of_smooth_of_coprime f)

end SectionConjecture.Standard

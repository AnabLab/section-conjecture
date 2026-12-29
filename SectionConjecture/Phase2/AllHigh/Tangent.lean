import SectionConjecture.PartI.CyclicDim
import SectionConjecture.Phase2.AllHigh.ChartMinor
import SectionConjecture.Phase2.AllHigh.IntersectionMinor
import SectionConjecture.Phase2.AllHigh.TranslatedDifferential
import SectionConjecture.Phase2.AllHigh.CountableOpens
import SectionConjecture.Phase2.AllHigh.RankTest
import SectionConjecture.Phase2.AllHigh.DiagonalRanks
import SectionConjecture.Phase2.AllHigh.FlagDirections
import SectionConjecture.Phase2.HighProjection.Differential

/-!
# Tangent positivity on a product of subvarieties

§3 of *The Abelian Zilber–Pink Conjecture* (24 September 2026, `03-tangent.tex`) attaches to a
product `Z = ∏ Z_l` of subvarieties of abelian varieties and to a complex linear map `g` on the
Lie algebra of the ambient product the number `P_Z(g) = ∫_Z (g^* ω)^(dim Z)`
(`eq:tangent-integral`). It is nonnegative, and it is positive if and only if `g` is injective on
the tangent space of `Z` at some smooth point. This file states positivity in the second form, so
no integral is needed. All factors lie in one abelian variety `G`, as in `PrefixSequence.lean`.
-/

open SAV CategoryTheory AlgebraicGeometry
open scoped Topology

namespace SectionConjecture.Phase2.AllHigh

open AV

noncomputable section

variable {k : Type} [Field k] [Algebra k ℂ] {G : AbVar k}

/-- The complex tangent space of the reduced closed subset `Z` at the rational point `z`, moved to
the origin by the translation `p ↦ p - z`. It consists of the tangent vectors of `G` at the origin
which kill every function that is regular near the origin and vanishes on `Z - z` there. A regular
function `s` vanishes at `p` if its germ `s p` is not a unit of the local ring. -/
def tangentSpaceAt (Z : Set G.sch.left) (z : G.Point k) : Submodule ℂ (LieC G) where
  carrier := {v | ∀ s : G.sch.left.Raw,
    (∀ᶠ p in 𝓝 (image (0 : G.Point k)),
      G.sch.left.RegAt p s ∧ (p ∈ (shift z).left '' Z → ¬ IsUnit (s p))) → v.raw s = 0}
  zero_mem' s _ := Scheme.Hom.Tangent.zero_raw s
  add_mem' {v w} hv hw s hs := by
    rw [Scheme.Hom.Tangent.add_raw, hv s hs, hw s hs, add_zero]
  smul_mem' c v hv s hs := by
    rw [Scheme.Hom.Tangent.smul_raw, hv s hs, mul_zero]

/-- A larger set has the larger tangent space. -/
theorem tangentSpaceAt_mono {Z Z' : Set G.sch.left} (h : Z ⊆ Z') (z : G.Point k) :
    tangentSpaceAt Z z ≤ tangentSpaceAt Z' z := fun _ hv s hs =>
  hv s (hs.mono fun _ hp => ⟨hp.1, fun hpZ => hp.2 (Set.image_mono h hpZ)⟩)

/-- The rational point `z` is a smooth point of the reduced irreducible closed subset `Z`: it lies
on `Z`, and the tangent space there has the dimension of `Z`. -/
def IsSmoothPoint (Z : Set G.sch.left) (z : G.Point k) : Prop :=
  image z ∈ Z ∧ (Module.finrank ℂ (tangentSpaceAt Z z) : WithBot ℕ∞) = topologicalKrullDim Z

/-- The linear map `g` is injective on the tangent space of the product `∏ Z l` at some smooth
point. For irreducible closed `Z l` this says that `P_Z(g) > 0` in `eq:tangent-integral` of §3 of
*The Abelian Zilber–Pink Conjecture* (`03-tangent.tex`, lines 137–160). The smooth point may be
taken rational over the algebraically closed field `k`: the smooth points where `g` is injective
on the tangent space form a Zariski open subset of `Z(ℂ)`, and `Z(k)` is dense there. -/
def TangentInjective {s : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E]
    (Z : Fin s → Set G.sch.left) (g : (Fin s → LieC G) →ₗ[ℂ] E) : Prop :=
  ∃ z : Fin s → G.Point k, (∀ l, IsSmoothPoint (Z l) (z l)) ∧
    ∀ v : Fin s → LieC G, (∀ l, v l ∈ tangentSpaceAt (Z l) (z l)) → g v = 0 → v = 0

/-- The differentials of a family of endomorphisms, as a matrix of linear maps. The name keeps
this family folded, so that the kernel need not unfold tangent spaces to compare its values. -/
def lieEntry {s m : ℕ} (F : Fin m → Fin s → Fin s → (G.Point k →+ G.Point k))
    (hF : ∀ a l j, Represented (F a l j)) (a : Fin m) (l j : Fin s) : LieC G →ₗ[ℂ] LieC G :=
  lieMap (hF a l j)

/-- The value of `lieEntry`. -/
theorem lieEntry_eq {s m : ℕ} (F : Fin m → Fin s → Fin s → (G.Point k →+ G.Point k))
    (hF : ∀ a l j, Represented (F a l j)) (a : Fin m) (l j : Fin s) :
    lieEntry F hF a l j = lieMap (hF a l j) := rfl

/-- The action of the real matrix `∑ a, q a • F a` of endomorphisms on the Lie algebra of the
product `G ^ s`. -/
def lieMatrix {s m : ℕ} (F : Fin m → Fin s → Fin s → (G.Point k →+ G.Point k))
    (hF : ∀ a l j, Represented (F a l j)) (q : Fin m → ℝ) :
    (Fin s → LieC G) →ₗ[ℂ] (Fin s → LieC G) :=
  matrixMap (lieEntry F hF) fun a => (q a : ℂ)

/-- The value of `lieMatrix`. -/
theorem lieMatrix_apply {s m : ℕ} (F : Fin m → Fin s → Fin s → (G.Point k →+ G.Point k))
    (hF : ∀ a l j, Represented (F a l j)) (q : Fin m → ℝ) (v : Fin s → LieC G) (l : Fin s) :
    lieMatrix F hF q v l = ∑ a, ∑ j, (q a : ℂ) • lieMap (hF a l j) (v j) := by
  have h : lieMatrix F hF q = matrixMap (lieEntry F hF) fun a => (q a : ℂ) := rfl
  rw [h, matrixMap_apply]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => ?_
  rw [lieEntry_eq]

/-- Positivity of `P_Z(∑ a, q a • F a)` for every subproduct `Z = ∏ Z l` of the parents `Y l`
through the marked points `y l`. This is the conclusion of the first part of `prop:tangent`
(`03-tangent.tex`, lines 408–430) for one index and one real homomorphism. -/
def TangentPositive {s m : ℕ} (Y : Fin s → Set G.sch.left)
    (F : Fin m → Fin s → Fin s → (G.Point k →+ G.Point k))
    (hF : ∀ a l j, Represented (F a l j)) (y : Fin s → G.Point k) (q : Fin m → ℝ) : Prop :=
  ∀ Z : Fin s → Set G.sch.left,
    (∀ l, IsClosed (Z l) ∧ IsIrreducible (Z l) ∧ image (y l) ∈ Z l ∧ Z l ⊆ Y l) →
      TangentInjective Z (lieMatrix F hF q)

open HighProjection Module

/-- A diagonal change of coordinates by nonzero scalars preserves the product tangent
space. One can also restrict the target to the range (§3, `lem:ax-product`). -/
theorem TangentInjective.of_scaled_range {s : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E]
    {Z : Fin s → Set G.sch.left} {g : (Fin s → LieC G) →ₗ[ℂ] E} {r : Fin s → ℂ}
    (hr : ∀ i, r i ≠ 0)
    (h : TangentInjective Z (g.comp (factorScale r)).rangeRestrict) : TangentInjective Z g := by
  obtain ⟨z, hz, hinj⟩ := h
  refine ⟨z, hz, fun x hx hzero ↦ ?_⟩
  let y (i : Fin s) := (r i)⁻¹ • x i
  have he : factorScale r y = x := funext fun i ↦ smul_inv_smul₀ (hr i) (x i)
  have hy : y = 0 := by
    refine hinj y (fun i ↦ (tangentSpaceAt (Z i) (z i)).smul_mem _ (hx i)) (Subtype.ext ?_)
    change g (factorScale r y) = 0
    rw [he, hzero]
  exact he.symm.trans (by rw [hy, map_zero])

end

/-! ### The steps over `ℂ`

The first two steps of the proof of `lem:ax-product` take place on a complex abelian variety `A`:
the choice of a very general smooth point, and the theorem of Ax at that point. They do not use
the field `k` of the section above. -/

open HighProjection Module

/-- Generic rank for one endomorphism on a single irreducible factor, §3 of
*The Abelian Zilber–Pink Conjecture* (24 September 2026), proof of `lem:ax-product`
(`03-tangent.tex`, lines 218–222). This needs further decomposition.

Apply generic smoothness to the map from the smooth locus of `Z` to the smooth locus
of its image, in characteristic zero. Translation identifies the differential with
`lieEnd f`, so its kernel on the tangent space has dimension the relative dimension. -/
theorem exists_open_endomorphism_rank {A : AbVar ℂ} {Z : Set A.sch.left} (hZ : IsClosed Z)
    (hZi : IsIrreducible Z) (f : endRing A) :
    ∃ U : Set Z, IsOpen U ∧ U.Nonempty ∧
      ∀ (z : A.Point ℂ) (hz : image z ∈ Z), (⟨image z, hz⟩ : Z) ∈ U →
        IsSmoothPoint Z z ∧ finrank ℂ (tangentSpaceAt Z z ⊓ LinearMap.ker (lieEnd f) :
          Submodule ℂ (LieC A)) + dimN (act (rep f) '' Z) ≤ dimN Z := by
  sorry

section TangentTests

variable {A : AbVar ℂ}

/-- A local equation for a subset near a point of the ambient scheme. -/
private def IsEquation (Z : Set A.sch.left) (p : A.sch.left) (t : A.sch.left.Raw) : Prop :=
  ∀ᶠ q in 𝓝 p, A.sch.left.RegAt q t ∧ (q ∈ Z → ¬ IsUnit (t q))

private theorem IsEquation.map {Z Y : Set A.sch.left} {p q : A.sch.left}
    {t : A.sch.left.Raw} (ht : IsEquation Z p t) (f : A.sch.left ⟶ A.sch.left)
    (hp : f q = p) (h : Set.MapsTo f Y Z) : IsEquation Y q (f.rawMap t) := by
  subst p
  refine (f.continuous.continuousAt.eventually ht).mono fun x hx => ?_
  exact ⟨hx.1.map f x, fun hy hu =>
    hx.2 (h hy) ((isUnit_map_iff (f.mapOs x) (t (f x))).mp hu)⟩

/-- Differentiate a fixed local function at a varying point using translation. -/
private noncomputable def translatedTest (x : A.Point ℂ) (t : A.sch.left.Raw) : LieC A →ₗ[ℂ] ℂ where
  toFun v := v.raw ((shift (-x)).left.rawMap t)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem IsEquation.kills {Z : Set A.sch.left} {x : A.Point ℂ} {t : A.sch.left.Raw}
    (ht : IsEquation Z (image x) t) (v : LieC A) (hv : v ∈ tangentSpaceAt Z x) :
    translatedTest x t v = 0 := by
  apply hv ((shift (-x)).left.rawMap t)
  refine ht.map (shift (-x)).left (by rw [shift_image, zero_sub, neg_neg]) ?_
  rintro _ ⟨y, hy, rfl⟩
  rwa [shift_shift_neg_apply]

/-- At each point, local equations on the original variety already test membership
in the translated tangent space. -/
private theorem mem_tangent_iff (Z : Set A.sch.left) (x : A.Point ℂ) (v : LieC A) :
    v ∈ tangentSpaceAt Z x ↔
      ∀ t : {t : A.sch.left.Raw // IsEquation Z (image x) t}, translatedTest x t.val v = 0 := by
  refine ⟨fun hv t => t.property.kills v hv, fun h s hs => ?_⟩
  have he : IsEquation ((shift x).left '' Z) (image (0 : A.Point ℂ)) s := hs
  have hf : IsEquation Z (image x) ((shift x).left.rawMap s) :=
    he.map (shift x).left (by rw [shift_image, sub_self]) (Set.mapsTo_image _ _)
  have hc : (shift (-x)).left ≫ (shift x).left = 𝟙 A.sch.left := by
    have hu := shift_comp_shift_neg (-x)
    rw [neg_neg] at hu
    exact congrArg Over.Hom.left hu
  have hd := h ⟨_, hf⟩
  change v.raw ((shift (-x)).left.rawMap ((shift x).left.rawMap s)) = 0 at hd
  rw [← RingHom.comp_apply, ← Scheme.Hom.comp_rawMap, hc, Scheme.Hom.id_rawMap,
    RingHom.id_apply] at hd
  exact hd

end TangentTests

/-- For any fixed subspace, the dimension of its intersection with the tangent space cannot
increase near a given point. This is the rank specialization step of §3, `lem:ax-product`
(`03-tangent.tex`, lines 218–222). A nonzero minor of finitely many local equations tested
on fixed directions in the Lie algebra stays nonzero on an affine neighbourhood. -/
theorem exists_open_tangent_intersection {A : AbVar ℂ} {Z : Set A.sch.left}
    {z : A.Point ℂ} (hz : image z ∈ Z) (W : Submodule ℂ (LieC A)) :
    ∃ U : Set Z, IsOpen U ∧ (⟨image z, hz⟩ : Z) ∈ U ∧
      ∀ (x : A.Point ℂ) (hx : image x ∈ Z), (⟨image x, hx⟩ : Z) ∈ U →
        finrank ℂ (tangentSpaceAt Z x ⊓ W : Submodule ℂ (LieC A)) ≤
          finrank ℂ (tangentSpaceAt Z z ⊓ W : Submodule ℂ (LieC A)) := by
  classical
  obtain ⟨C, f, rfl⟩ := exists_chart z
  let z := C.point f
  let ι := {t : A.sch.left.Raw // IsEquation Z (image z) t}
  obtain ⟨n, u, v, hdet, test⟩ := exists_intersection_minor (tangentSpaceAt Z z) W
    (fun t : ι => translatedTest z t.val) (mem_tangent_iff Z z)
  let d (x : A.Point ℂ) (i j : Fin n) := translatedTest x (u i).val (v j)
  have he (i : Fin n) : IsEquation Z (image z) (u i).val := (u i).property
  choose b hb hread using fun i j : Fin n =>
    C.exists_regAt_translated_raw f (v j) (u i).val (Filter.Eventually.self_of_nhds (he i)).1
  obtain ⟨U, ho, hu, hd⟩ :=
    exists_open_chart_det C f b d hb (fun e i j => hread i j e) hdet
  have hnear : ∀ᶠ p in 𝓝 (image z), ∀ i, IsEquation Z p (u i).val :=
    Filter.eventually_all.mpr fun i => eventually_eventually_nhds.mpr (he i)
  obtain ⟨V, hv, hV, hzV⟩ := mem_nhds_iff.mp hnear
  refine ⟨Subtype.val ⁻¹' (U ∩ V), (ho.inter hV).preimage continuous_subtype_val,
    ⟨hu, hzV⟩, fun x _ hx => ?_⟩
  apply test (tangentSpaceAt Z x) (fun i => translatedTest x (u i).val) _ (hd x hx.1)
  exact fun i w hw => (hv hx.2 i).kills w hw

/-- On one factor meet an extra nonempty open along with the generic ranks of all
endomorphisms. The identity endomorphism already supplies smoothness. -/
private theorem exists_general_in_open {A : AbVar ℂ} {Z : Set A.sch.left} (hZ : IsClosed Z)
    (hZi : IsIrreducible Z) (U : Set Z) (ho : IsOpen U) (hne : U.Nonempty) :
    ∃ (z : A.Point ℂ) (hz : image z ∈ Z), (⟨image z, hz⟩ : Z) ∈ U ∧ IsSmoothPoint Z z ∧
      ∀ f : endRing A, finrank ℂ (tangentSpaceAt Z z ⊓ LinearMap.ker (lieEnd f) :
        Submodule ℂ (LieC A)) + dimN (act (rep f) '' Z) ≤ dimN Z := by
  let : Countable (endRing A) := countable_endRing A
  choose V hV hn hv using exists_open_endomorphism_rank hZ hZi
  let family : Option (endRing A) → Set Z := fun i => i.elim U V
  have hopen : ∀ i, IsOpen (family i) := by
    rintro (_ | f)
    · exact ho
    · exact hV f
  have hnonempty : ∀ i, (family i).Nonempty := by
    rintro (_ | f)
    · exact hne
    · exact hn f
  obtain ⟨z, hz, h⟩ := exists_point_mem_countable_opens hZ hZi family hopen hnonempty
  exact ⟨z, hz, h none, (hv 1 z hz (h (some 1))).1, fun f => (hv f z hz (h (some f))).2⟩

/-- A very general smooth complex point of a product of irreducible closed subsets, §3 of
*The Abelian Zilber–Pink Conjecture* (24 September 2026), proof of `lem:ax-product`
(`03-tangent.tex`, lines 218–222).

First maximize the rank among all smooth tuples. Varying one factor, a bound on the
intersection of its tangent space with a single fixed subspace suffices to keep the rank
maximal. Meet that open condition together with the endomorphism conditions on this
factor. Iterating over the factors preserves the earlier choices. -/
theorem exists_very_general_point {s : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E]
    {A : AbVar ℂ} (Z : Fin s → Set A.sch.left) (hZ : ∀ l, IsClosed (Z l))
    (hZi : ∀ l, IsIrreducible (Z l)) (g : (Fin s → LieC A) →ₗ[ℂ] E) :
    ∃ w : Fin s → A.Point ℂ, (∀ l, IsSmoothPoint (Z l) (w l)) ∧
      (∀ w' : Fin s → A.Point ℂ, (∀ l, IsSmoothPoint (Z l) (w' l)) →
        finrank ℂ ((Submodule.pi Set.univ fun l => tangentSpaceAt (Z l) (w' l)).map g) ≤
          finrank ℂ ((Submodule.pi Set.univ fun l => tangentSpaceAt (Z l) (w l)).map g)) ∧
      ∀ l, ∀ f : endRing A,
        finrank ℂ (tangentSpaceAt (Z l) (w l) ⊓ LinearMap.ker (lieEnd f) :
          Submodule ℂ (LieC A)) + dimN (act (rep f) '' Z l) ≤ dimN (Z l) := by
  classical
  let T (w : Fin s → A.Point ℂ) (i : Fin s) := tangentSpaceAt (Z i) (w i)
  let r (w : Fin s → A.Point ℂ) := finrank ℂ ((Submodule.pi Set.univ (T w)).map g)
  let S : Set (Fin s → A.Point ℂ) := {w | ∀ i, IsSmoothPoint (Z i) (w i)}
  let good (i : Fin s) (x : A.Point ℂ) := ∀ f : endRing A,
    finrank ℂ (tangentSpaceAt (Z i) x ⊓ LinearMap.ker (lieEnd f) : Submodule ℂ (LieC A)) +
      dimN (act (rep f) '' Z i) ≤ dimN (Z i)
  have hS : S.Nonempty := by
    have hex (i : Fin s) : ∃ x, IsSmoothPoint (Z i) x := by
      have hne : (Set.univ : Set (Z i)).Nonempty :=
        ⟨⟨(hZi i).nonempty.choose, (hZi i).nonempty.choose_spec⟩, Set.mem_univ _⟩
      obtain ⟨x, _, _, hx, _⟩ := exists_general_in_open (hZ i) (hZi i) _ isOpen_univ hne
      exact ⟨x, hx⟩
    choose w hw using hex
    exact ⟨w, hw⟩
  have hb : ∃ N, ∀ n ∈ r '' S, n ≤ N := by
    refine ⟨finrank ℂ (Fin s → LieC A), ?_⟩
    rintro _ ⟨w, _, rfl⟩
    exact (Submodule.finrank_map_le g _).trans (Submodule.finrank_le _)
  have hmax {w} (hw : w ∈ S) : r w ≤ sSup (r '' S) :=
    le_csSup hb (Set.mem_image_of_mem r hw)
  -- Impose the countable family of conditions on one new factor without losing rank.
  have step (I : Finset (Fin s)) :
      ∃ w ∈ S, r w = sSup (r '' S) ∧ ∀ i ∈ I, good i (w i) := by
    induction I using Finset.induction_on with
    | empty =>
      obtain ⟨w, hw, he⟩ := Nat.sSup_mem (hS.image r) hb
      exact ⟨w, hw, he, by simp⟩
    | @insert j I hj ih =>
      obtain ⟨w, hw, he, hgood⟩ := ih
      obtain ⟨W, test⟩ := exists_rank_test (T w) g j
      obtain ⟨U, hop, hu, bound⟩ :=
        exists_open_tangent_intersection (hw j).1 W
      obtain ⟨x, hxZ, hxU, hx, hxgood⟩ :=
        exists_general_in_open (hZ j) (hZi j) U hop ⟨_, hu⟩
      let v := Function.update w j x
      have vj : v j = x := Function.update_self j x w
      have vi (i : Fin s) (hi : i ≠ j) : v i = w i := Function.update_of_ne hi x w
      have hv : v ∈ S := by
        intro i
        by_cases hi : i = j
        · rw [hi, vj]
          exact hx
        · rw [vi i hi]
          exact hw i
      have hle : r w ≤ r v := by
        apply test (T v)
        · exact fun i hi => by simp only [T, vi i hi]
        · have e := (hv j).2.trans (hw j).2.symm
          exact_mod_cast e
        · exact (congrArg (fun y => finrank ℂ (tangentSpaceAt (Z j) y ⊓ W :
            Submodule ℂ (LieC A))) vj).trans_le (bound x hxZ hxU)
      refine ⟨v, hv, (hmax hv).antisymm (he.symm.trans_le hle), ?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · rw [vj]
        exact hxgood
      · rw [vi i (ne_of_mem_of_not_mem hi hj)]
        exact hgood i hi
  obtain ⟨w, hw, he, hgood⟩ := step Finset.univ
  exact ⟨w, hw, fun w' hw' => (hmax hw').trans_eq he.symm, fun i => hgood i (Finset.mem_univ i)⟩

/-- The theorem of Ax at a smooth complex point where `g` has maximal rank, §3 of *The Abelian
Zilber–Pink Conjecture* (24 September 2026), proof of `lem:ax-product`,
`eq:ax-tangent-before-degeneration` (`03-tangent.tex`, lines 223–258 and 390–396). This needs
further decomposition.

By `hmax` and lower semicontinuity, the rank of `g` on the tangent spaces is constant near `w`.
So the points of `∏ Z l` near `w` where `g` vanishes on a local logarithm centred at `w` form a
complex manifold germ `J`, of dimension `dim ∏ Z l` minus that rank. By `hw` and `hker` it has
positive dimension. Let `V` be the Zariski closure of `J` and `w + C` the smallest coset of an
abelian subvariety containing `V`. The theorem of Ax gives `dim V ≥ rank (g on Lie C) + dim J`.
Since `V ⊆ ∏ Z l ∩ (w + C)` contains `w`, the tangent space at `w` meets `Lie C` in dimension at
least `dim V`. By complete reducibility `C` is the image of an endomorphism `φ` of `A ^ s`, and
`Lie C` is the column space of the matrix `X i l = pr_l ∘ φ ∘ ι_i`.

The theorem of Ax is used in the form of Habegger–Pila, *O-minimality and certain atypical
intersections*, Theorem 5.3, after J. Ax, *Some topics in differential algebraic geometry I*,
Amer. J. Math. 94 (1972). Let `U` be a complex subspace of the Lie algebra, `K` an irreducible
analytic subset of an open neighbourhood of `z` in `z + U`, and `B` the Zariski closure of
`exp K`. Then `B` is irreducible and `dim ⟨B⟩ - dim B ≤ dim U - dim K`, where `⟨B⟩` is the
smallest coset of an abelian subvariety containing `B`. No dependency has it. When this lemma is
decomposed it should become a `**Standard result.**` under `SectionConjecture/Standard/`; that
needs the exponential map of a complex abelian variety, which the project does not have yet. -/
theorem exists_ax_direction {s : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E]
    {A : AbVar ℂ} (Z : Fin s → Set A.sch.left) (hZ : ∀ l, IsClosed (Z l))
    (hZi : ∀ l, IsIrreducible (Z l)) (g : (Fin s → LieC A) →ₗ[ℂ] E) (w : Fin s → A.Point ℂ)
    (hw : ∀ l, IsSmoothPoint (Z l) (w l))
    (hmax : ∀ w' : Fin s → A.Point ℂ, (∀ l, IsSmoothPoint (Z l) (w' l)) →
      finrank ℂ ((Submodule.pi Set.univ fun l => tangentSpaceAt (Z l) (w' l)).map g) ≤
        finrank ℂ ((Submodule.pi Set.univ fun l => tangentSpaceAt (Z l) (w l)).map g))
    (hker : ¬ ∀ v : Fin s → LieC A, (∀ l, v l ∈ tangentSpaceAt (Z l) (w l)) → g v = 0 → v = 0) :
    ∃ X : Fin s → Fin s → endRing A,
      let S := columnSpace (differentialAction A) X
      finrank ℂ (S.map g) < finrank ℂ (S ⊓ Submodule.pi Set.univ
        (fun l => tangentSpaceAt (Z l) (w l)) : Submodule ℂ (Fin s → LieC A)) := by
  sorry

noncomputable section

variable {k : Type} [Field k] [Algebra k ℂ] {G : AbVar k}

/-- Descent from the complex abelian variety `G.baseChange ℂ` to `G`, §3 of *The Abelian
Zilber–Pink Conjecture* (24 September 2026), `Uniform positivity for the sequence`
(`03-tangent.tex`, lines 390–396). This needs further decomposition.

Apply `hC` to the inverse images of the `Z l`, which are closed and irreducible of the same
dimension (`irreducible_preimage_baseChange`, `dim_preimage_baseChange`), and to `g` composed with
the identification of the Lie algebras (`Scheme.Hom.bijective_dPt_of_isPullback`). Injectivity on
the smooth tangent spaces is a Zariski open condition and the `k`-points are dense, so `g` is
injective at no smooth complex point either. This step is not in the source: it is needed because
`TangentInjective` asks for `k`-points. Base change preserves the tangent spaces at the `k`-points
(`image_baseChange_point`, `shift_baseChange_apply`) and the dimensions of images
(`range_baseChange_endomorphism`). Homomorphisms of abelian varieties are unchanged by
algebraically closed field extension, so every endomorphism of `G.baseChange ℂ` comes from one of
`G` with the same differential (`exists_endomorphism_of_baseChange`, `baseChangeHom`). Transport
the subspaces along the identification of the Lie algebras and the matrix along that of the
endomorphisms. -/
theorem exists_ax_tangent_of_baseChange [IsAlgClosed k] {s : ℕ} {E : Type*} [AddCommGroup E]
    [Module ℂ E] (Z : Fin s → Set G.sch.left) (hZ : ∀ l, IsClosed (Z l))
    (hZi : ∀ l, IsIrreducible (Z l)) (g : (Fin s → LieC G) →ₗ[ℂ] E)
    (hg : ¬ TangentInjective Z g)
    (hC : ∀ Z' : Fin s → Set (G.baseChange ℂ).sch.left, (∀ l, IsClosed (Z' l)) →
      (∀ l, IsIrreducible (Z' l)) → ∀ g' : (Fin s → LieC (G.baseChange ℂ)) →ₗ[ℂ] E,
      ¬ TangentInjective Z' g' →
      ∃ (T : Fin s → Submodule ℂ (LieC (G.baseChange ℂ)))
        (X : Fin s → Fin s → endRing (G.baseChange ℂ)),
        (∀ l, ∀ f : endRing (G.baseChange ℂ),
          finrank ℂ (T l ⊓ LinearMap.ker (lieEnd f) : Submodule ℂ (LieC (G.baseChange ℂ))) +
            dimN (act (rep f) '' Z' l) ≤ dimN (Z' l)) ∧
        let S := columnSpace (differentialAction (G.baseChange ℂ)) X
        finrank ℂ (S.map g') < finrank ℂ (S ⊓ Submodule.pi Set.univ T :
          Submodule ℂ (Fin s → LieC (G.baseChange ℂ)))) :
    ∃ (T : Fin s → Submodule ℂ (LieC G)) (X : Fin s → Fin s → endRing G),
      (∀ l, ∀ f : endRing G,
        finrank ℂ (T l ⊓ LinearMap.ker (lieEnd f) : Submodule ℂ (LieC G)) +
          dimN (act (rep f) '' Z l) ≤ dimN (Z l)) ∧
      let S := columnSpace (differentialAction G) X
      finrank ℂ (S.map g) < finrank ℂ (S ⊓ Submodule.pi Set.univ T :
        Submodule ℂ (Fin s → LieC G)) := by
  sorry

/-- The input from the theorem of Ax before degeneration, §3 of *The Abelian Zilber–Pink
Conjecture* (24 September 2026), `lem:ax-product`, `eq:ax-tangent-before-degeneration`
(`03-tangent.tex`, lines 214–258 and 388–398). It follows from `exists_very_general_point`,
`exists_ax_direction` and `exists_ax_tangent_of_baseChange`.

Injectivity on smooth tangent spaces is Zariski open by the minors of the bundle map.
By density of the `k`-points and base change of tangent spaces, failure on `k`-points implies
failure on the complex product. Take `T l` at a very general smooth complex point, translated
to the origin. One can impose generic rank for every represented endomorphism on each
factor, since these form a countable family. In characteristic zero generic smoothness on
the smooth loci gives differential rank equal to the dimension of the image, which is
unchanged by base extension. This gives the kernel bounds below.

In a logarithmic chart a positive-dimensional analytic germ in the fiber of `g` gives the
abelian direction `C*` by the theorem of Ax (Habegger–Pila, *O-minimality and certain atypical
intersections*, Theorem 5.3). The last inequality is the tangent bound for `S = Lie(C*)`.
By complete reducibility and clearing denominators, `C*` is the image of an endomorphism
`φ` of the ambient product. Rigidity of homomorphisms under algebraically closed field
extension descends `φ` to `k`. For `X i j = pr_j ∘ φ ∘ ι_i`, the image of the differential
is the sum of the images of the `s` columns. -/
theorem exists_ax_tangent [IsAlgClosed k] {s : ℕ} {E : Type*} [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] (Z : Fin s → Set G.sch.left) (hZ : ∀ l, IsClosed (Z l))
    (hZi : ∀ l, IsIrreducible (Z l)) (g : (Fin s → LieC G) →ₗ[ℂ] E)
    (hg : ¬ TangentInjective Z g) :
    ∃ (T : Fin s → Submodule ℂ (LieC G)) (X : Fin s → Fin s → endRing G),
      (∀ l, ∀ f : endRing G,
        finrank ℂ (T l ⊓ LinearMap.ker (lieEnd f) : Submodule ℂ (LieC G)) +
          dimN (act (rep f) '' Z l) ≤ dimN (Z l)) ∧
      let S := columnSpace (differentialAction G) X
      finrank ℂ (S.map g) < finrank ℂ (S ⊓ Submodule.pi Set.univ T :
        Submodule ℂ (Fin s → LieC G)) := by
  refine exists_ax_tangent_of_baseChange Z hZ hZi g hg fun Z' hZ' hZi' g' hg' => ?_
  obtain ⟨w, hw, hmax, hbd⟩ := exists_very_general_point Z' hZ' hZi' g'
  obtain ⟨X, hX⟩ := exists_ax_direction Z' hZ' hZi' g' w hw hmax fun h => hg' ⟨w, hw, h⟩
  exact ⟨fun l => tangentSpaceAt (Z' l) (w l), X, hbd, hX⟩

/-- **Product tangent obstruction**, §3, `lem:ax-product` (`03-tangent.tex`, lines 178–303), of
*The Abelian Zilber–Pink Conjecture* (24 September 2026), for rational points and factors in one
abelian variety `G` over an algebraically closed field `k ⊆ ℂ`.

Let `Z = ∏ Z l` be a product of irreducible closed subsets and `g` a complex linear map on
`Lie (G ^ s)` which is injective on the tangent space at no smooth point of `Z`, that is
`P_Z(g) = 0`. Then there are abelian subvarieties `C l` such that at every point `y` of `Z` the
local dimensions of the fibers `Z l ∩ (y l + C l)` add up to more than the rank of `g` on
`⨁ Lie (C l)`. The `C l` are given with endomorphisms `B l` whose images they are; these exist by
complete reducibility and are defined over `k` (lines 388–398). The local dimension at `y l` is the
dimension of a component `K l` of the fiber through `y l`.

Proof in the source: scale the factors so that the ranks on all abelian subvarieties are maximal,
apply the theorem of Ax (J. Ax, *Some topics in differential algebraic geometry I*, Amer. J. Math.
94 (1972); Habegger–Pila, *O-minimality and certain atypical intersections*, Theorem 5.3) to a
fiber of `g` near a very general point, and degenerate the resulting abelian subvariety to a
product along a one-parameter group of scalings. Here it suffices to maximize the ranks
along that same path. The analytic input is isolated in `exists_ax_tangent`. -/
theorem exists_product_obstruction [IsAlgClosed k] {s : ℕ} {E : Type*} [AddCommGroup E]
    [Module ℂ E] (Z : Fin s → Set G.sch.left) (hZ : ∀ l, IsClosed (Z l))
    (hZi : ∀ l, IsIrreducible (Z l)) (g : (Fin s → LieC G) →ₗ[ℂ] E)
    (hg : ¬ TangentInjective Z g) :
    ∃ (C : Fin s → Subvariety G) (B : Fin s → (G.Point k →+ G.Point k))
      (hB : ∀ l, Represented (B l)), (∀ l p, p ∈ (C l).points ↔ ∃ t, B l t = p) ∧
      ∀ y : Fin s → G.Point k, (∀ l, image (y l) ∈ Z l) →
        ∃ K : Fin s → Set G.sch.left,
          (∀ l, IsClosed (K l) ∧ IsIrreducible (K l) ∧ image (y l) ∈ K l ∧
            K l ⊆ Z l ∩ (shift (y l)).left ⁻¹' (C l).carrier) ∧
          (Module.finrank ℂ ((Submodule.pi Set.univ fun l =>
            LinearMap.range (lieMap (hB l))).map g) : WithBot ℕ∞) <
              ∑ l, topologicalKrullDim (K l) := by
  have : CharZero k := by
    refine ⟨fun m n h ↦ Nat.cast_injective (R := ℂ) ?_⟩
    simpa only [map_natCast] using congrArg (algebraMap k ℂ) h
  have := countable_endRing G
  let A (X : Fin s → Fin s → endRing G) := columnSpace (differentialAction G) X
  obtain ⟨t, ht, hmax⟩ := exists_simultaneous_scale g (Set.range A) (Set.countable_range A)
  let r (i : Fin s) : ℂ := (t : ℂ) ^ i.val
  let h := g.comp (factorScale r)
  have hr (i : Fin s) : r i ≠ 0 := pow_ne_zero _ (by exact_mod_cast ht)
  have hh : ¬ TangentInjective Z h.rangeRestrict :=
    fun hi ↦ hg (TangentInjective.of_scaled_range hr hi)
  obtain ⟨T, X, hT, hax⟩ := exists_ax_tangent Z hZ hZi h.rangeRestrict hh
  let S := A X
  change finrank ℂ (S.map h.rangeRestrict) <
    finrank ℂ (S ⊓ Submodule.pi Set.univ T : Submodule ℂ (Fin s → LieC G)) at hax
  rw [finrank_map_rangeRestrict] at hax
  have hlim : finrank ℂ ((Submodule.pi Set.univ (flagFactor S)).map g) ≤
      finrank ℂ (S.map h) := by
    refine finrank_map_flagFactor_le g S _ ?_
    unfold h
    rw [Submodule.map_comp]
    exact hmax S ⟨X, rfl⟩
  have hlt := hlim.trans_lt (hax.trans_le (finrank_inf_flagFactor_le S T))
  choose b hb using exists_flag_endomorphism X
  have he : flagFactor S = fun j ↦ LinearMap.range (lieEnd (b j)) := funext hb
  rw [he] at hlt
  choose C hC using fun j ↦ exists_endRing_image (b j)
  refine ⟨C, fun j ↦ hom (b j), fun j ↦ rep (b j), hC, fun y hy ↦ ?_⟩
  choose K hK hdim using fun j ↦
    exists_coset_piece (hZ j) (hZi j) (T j) (hT j) (b j) (C j) (hC j) (y j) (hy j)
  refine ⟨K, hK, lt_of_lt_of_le ?_ (Finset.sum_le_sum fun j _ ↦ hdim j)⟩
  change (finrank ℂ ((Submodule.pi Set.univ fun j ↦ LinearMap.range (lieEnd (b j))).map g) :
      WithBot ℕ∞) < _
  rw [← Nat.cast_sum]
  exact_mod_cast hlt

end

end SectionConjecture.Phase2.AllHigh

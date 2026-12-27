import SectionConjecture.Standard.ClassFormation
import SectionConjecture.Standard.DeltaCup
import SectionConjecture.Standard.InternalHomExact
import TauCeti.Topology.Algebra.GroupAction.InternalHom.Basic
import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Graded
import TauCeti.RepresentationTheory.Homological.ContCohomology.Functoriality

/-!
# `Ext` into a divisible module as cohomology of the internal hom

Let `G` be a profinite group, `A` a finite discrete `G`-module killed by `n`, and `B` a discrete
`G`-module on which multiplication by `n` is surjective. Then `Ext^q_ℤ(A, B) = 0` for `q ≥ 1`, so
`Ext^r_G(A, B)` is the cohomology `H^r(G, Hom(A, B))` of the internal hom
(J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., Chapter 0, Example 0.8). This file proves
that identification (`exists_ext_equiv_internalHom`), together with its naturality in `B` and its
compatibility with Yoneda products. It is piece C-1 of the split of
`exists_ext_dual_ideles_equiv_cup` proposed on issue #2380.

## Proof

The proof is an induction on the degree and doesn't use the spectral sequence. Embed `B` into the
module `I = C(G, D)` of `injCoindShortExact`, with quotient `Q`. Then `I` and `Q` are divisible by
`n` (for `n ≠ 0`), so `0 → Hom(A, B) → Hom(A, I) → Hom(A, Q) → 0` is exact
(`internalHomShortExact`). The module `I` is injective, so `Ext^r(A, I) = 0` for `r ≥ 1`, and
`Hom(A, I)` is coinduced, so it has no higher cohomology. Hence both `Ext^{r+1}(A, B)` and
`H^{r+1}(G, Hom(A, B))` are the cokernels of the maps from degree `r` of `I` to degree `r` of `Q`.
In degree zero both sides are `Hom_G(A, B)`. Naturality and the compatibility with products pass
from degree `r` to degree `r + 1`, because the connecting maps are natural and commute with
products (`delta_cup_left`).

## Main definitions

* `evalTopPairing`: the evaluation pairing `A × Hom(A, B) → B` of coefficient objects.
* `internalHomPostcomp`: the map `Hom(A, B) → Hom(A, B')` given by `f : B → B'`.
-/

namespace SectionConjecture.Standard

open CategoryTheory Abelian TauCeti TauCeti.ContCohomology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The evaluation pairing `A × Hom(A, B) → B`, `(a, φ) ↦ φ a`, of discrete `G`-modules. -/
noncomputable def evalTopPairing (A B : Type) [AddCommGroup A] [TopologicalSpace A]
    [DiscreteTopology A] [DistribMulAction G A] [AddCommGroup B] [TopologicalSpace B]
    [DiscreteTopology B] [DistribMulAction G B] :
    TopPairing (ofDiscreteModule ℤ G A) (ofDiscreteModule ℤ G (InternalHom G A B))
      (ofDiscreteModule ℤ G B) :=
  ofDiscreteModulePairing (InternalHom.evalPairing G).flip InternalHom.evalPairing_flip_equivariant

/-- The map `Hom(A, B) → Hom(A, B')` of internal homs given by an equivariant `f : B → B'`, as a
morphism of coefficient objects. -/
noncomputable def internalHomPostcomp (A : Type) [AddCommGroup A] [DistribMulAction G A]
    {B B' : Type} [AddCommGroup B] [DistribMulAction G B] [AddCommGroup B'] [DistribMulAction G B']
    (f : B →+[G] B') :
    ofDiscreteModule ℤ G (InternalHom G A B) ⟶ ofDiscreteModule ℤ G (InternalHom G A B') :=
  ofDiscreteModuleMap (InternalHom.postcomp G f (M := A)).toAddMonoidHom.toIntLinearMap
    fun g φ ↦ map_smul (InternalHom.postcomp G f (M := A)) g φ

namespace ExtInternalHom

open DiscreteMod
open TauCeti.ContinuousCohomology (coeffMap degreeCast degreeZeroClass)

section Divisible

/-- An injective abelian group is divisible. -/
private lemma exists_nsmul_eq_injHull (M : Type) [AddCommGroup M] {n : ℕ} (hn : n ≠ 0)
    (d : InjHull M) : ∃ d₀, n • d₀ = d := by
  obtain ⟨k, hk⟩ := InjHull.exists_extend (M := M) (zmultiplesHom ℤ (n : ℤ))
    (fun a b h ↦ by simpa [hn] using h) (zmultiplesHom (InjHull M) d)
  refine ⟨k 1, ?_⟩
  have h := hk 1
  rw [zmultiplesHom_apply, zmultiplesHom_apply, one_zsmul, one_zsmul] at h
  rw [← map_nsmul, nsmul_eq_mul, mul_one, h]

omit [IsTopologicalGroup G] in
/-- The module `C(G, D)` of an injective abelian group `D` is divisible. -/
private lemma exists_nsmul_eq_injCoind (M : Type) [AddCommGroup M] {n : ℕ} (hn : n ≠ 0)
    (f : InjCoind G M) : ∃ f₀, n • f₀ = f := by
  choose σ hσ using exists_nsmul_eq_injHull M hn
  exact ⟨InjCoind.mk (fun g ↦ σ (f g)) ((DiscreteCoind.isLocallyConstant f).comp σ),
    DiscreteCoind.ext fun g ↦ hσ (f g)⟩

/-- The quotient `C(G, D) ⧸ M` is divisible. -/
private lemma exists_nsmul_eq_injCoindQuotient (M : Type) [AddCommGroup M] [TopologicalSpace M]
    [DiscreteTopology M] [DistribMulAction G M] [ContinuousSMul G M] {n : ℕ} (hn : n ≠ 0)
    (q : InjCoindQuotient G M) : ∃ q₀, n • q₀ = q := by
  obtain ⟨f, rfl⟩ := (injCoindShortExact G M).proj_surjective q
  obtain ⟨f₀, rfl⟩ := exists_nsmul_eq_injCoind M hn f
  exact ⟨_, (map_nsmul _ _ _).symm⟩

/-- The quotient `C(G, D) ⧸ M` is divisible by every `n ≠ 0`. -/
lemma exists_nsmul_injCoindQuotient_eq (M : Type) [AddCommGroup M] [TopologicalSpace M]
    [DiscreteTopology M] [DistribMulAction G M] [ContinuousSMul G M] {n : ℕ} (hn : n ≠ 0)
    (q : InjCoindQuotient G M) : ∃ q₀, n • q₀ = q :=
  exists_nsmul_eq_injCoindQuotient M hn q

end Divisible

/-- Two surjections with the same kernel have isomorphic targets. -/
private lemma exists_addEquiv_of_ker_eq {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y]
    [AddCommGroup Z] (p : X →+ Y) (q : X →+ Z) (hp : Function.Surjective p)
    (hq : Function.Surjective q) (h : ∀ x, p x = 0 ↔ q x = 0) :
    ∃ e : Y ≃+ Z, ∀ x, e (p x) = q x := by
  have hker : p.ker = q.ker := by ext x; exact h x
  refine ⟨((QuotientAddGroup.quotientKerEquivOfSurjective p hp).symm.trans
    (QuotientAddGroup.quotientAddEquivOfEq hker)).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective q hq), fun x ↦ ?_⟩
  have hx : (QuotientAddGroup.quotientKerEquivOfSurjective p hp).symm (p x) =
      (x : X ⧸ p.ker) := by
    rw [AddEquiv.symm_apply_eq]
    rfl
  rw [AddEquiv.trans_apply, AddEquiv.trans_apply, hx]
  rfl

section Invariants

variable {M : Type} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
  [DistribMulAction G M] [ContinuousSMul G M]

omit [IsTopologicalGroup G] in
/-- A morphism out of `ℤ` is determined by its value at `1`. -/
private lemma evalOne_injective {f g : trivialZ G ⟶ of G M} (h : evalOne f = evalOne g) :
    f = g := by
  refine (smooth G).ι.map_injective (Rep.hom_ext (DFunLike.ext _ _ fun n ↦ ?_))
  have hn : n = n.down • (ULift.up 1 : ULift.{0} ℤ) := ULift.ext _ _ (by simp)
  rw [hn]
  exact (map_zsmul f.hom.hom _ _).trans
    ((congrArg (n.down • ·) h).trans (map_zsmul g.hom.hom _ _).symm)

omit [IsTopologicalGroup G] in
/-- Every invariant is the value at `1` of a morphism out of `ℤ`. -/
private lemma exists_evalOne_eq (u : M) (hu : ∀ g : G, g • u = u) :
    ∃ f : trivialZ G ⟶ of G M, evalOne f = u := by
  obtain ⟨f, hf⟩ := exists_hom_eq (A := (trivialZ G).obj) (B := (of G M).obj)
    ((zmultiplesHom M u).comp AddEquiv.ulift.toAddMonoidHom) (fun g n ↦ by
      change n.down • u = g • (n.down • u)
      rw [smul_comm, hu])
  exact ⟨ObjectProperty.homMk f, (hf (ULift.up 1)).trans (one_zsmul u)⟩

end Invariants

section Zero

variable {A B B' : Type} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
  [DistribMulAction G A] [ContinuousSMul G A] [Finite A] [AddCommGroup B] [TopologicalSpace B]
  [DiscreteTopology B] [DistribMulAction G B] [ContinuousSMul G B] [AddCommGroup B']
  [TopologicalSpace B'] [DiscreteTopology B'] [DistribMulAction G B'] [ContinuousSMul G B']

/-- The equivariant map `A → B` given by a morphism `ℤ → Hom(A, B)`. -/
private def invHom (g : trivialZ G ⟶ of G (InternalHom G A B)) : A →+[G] B :=
  { (evalOne g : InternalHom G A B).toAddMonoidHom with
    map_smul' := InternalHom.mem_fixedPoints_iff.mp (evalOne_invariant g) }

/-- `Hom_G(ℤ, Hom(A, B)) = Hom_G(A, B)`. -/
private noncomputable def homEquiv :
    (trivialZ G ⟶ of G (InternalHom G A B)) ≃+ (of G A ⟶ of G B) :=
  AddEquiv.ofBijective (AddMonoidHom.mk' (fun g ↦ ofHom (invHom g)) fun _ _ ↦ rfl) <| by
    constructor
    · intro g g' h
      refine evalOne_injective (InternalHom.ext (AddMonoidHom.ext fun a ↦ ?_))
      exact congrArg (fun k : of G A ⟶ of G B ↦ k.hom.hom a) h
    · intro k
      let φ : A →+ B := AddMonoidHom.mk' (fun a ↦ k.hom.hom a) (map_add k.hom.hom)
      obtain ⟨g, hg⟩ := exists_evalOne_eq (InternalHom.of G φ)
        (InternalHom.mem_fixedPoints_iff.mpr fun g a ↦ Rep.hom_comm_apply k.hom g a)
      refine ⟨g, (smooth G).ι.map_injective (Rep.hom_ext (DFunLike.ext _ _ fun a ↦ ?_))⟩
      exact congrArg (fun ψ : InternalHom G A B ↦ ψ.toAddMonoidHom a) hg

private lemma homEquiv_apply (g : trivialZ G ⟶ of G (InternalHom G A B)) :
    homEquiv g = ofHom (invHom g) := rfl

end Zero

section Shift

variable {A B I Q : Type} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
  [DistribMulAction G A] [ContinuousSMul G A] [AddCommGroup B] [TopologicalSpace B]
  [DiscreteTopology B] [DistribMulAction G B] [ContinuousSMul G B] [AddCommGroup I]
  [TopologicalSpace I] [DiscreteTopology I] [DistribMulAction G I] [ContinuousSMul G I]
  [AddCommGroup Q] [TopologicalSpace Q] [DiscreteTopology Q] [DistribMulAction G Q]
  [ContinuousSMul G Q]

/-- The connecting map `Extʳ(A, Q) → Extʳ⁺¹(A, B)` of a short exact sequence. -/
private noncomputable def extDelta (A : Type) [AddCommGroup A] [TopologicalSpace A]
    [DiscreteTopology A] [DistribMulAction G A] [ContinuousSMul G A]
    (S : DiscreteShortExact G B I Q) (r : ℕ) :
    Ext (of G A) (of G Q) r →+ Ext (of G A) (of G B) (r + 1) :=
  (shortExact_shortComplexOf S).extClass.postcomp (of G A) rfl

private lemma extDelta_apply (S : DiscreteShortExact G B I Q) {r : ℕ}
    (e : Ext (of G A) (of G Q) r) :
    extDelta A S r e = e.comp (shortExact_shortComplexOf S).extClass rfl := rfl

private lemma extDelta_surjective (S : DiscreteShortExact G B I Q) [hI : Injective (of G I)]
    (r : ℕ) : Function.Surjective (extDelta A S r) := fun x ↦
  have : Injective (shortComplexOf S).X₂ := hI
  Ext.covariant_sequence_exact₁ _ (shortExact_shortComplexOf S) x (Ext.eq_zero_of_injective _) rfl

private lemma extDelta_eq_zero_iff (S : DiscreteShortExact G B I Q) {r : ℕ}
    (e : Ext (of G A) (of G Q) r) :
    extDelta A S r e = 0 ↔ ∃ x : Ext (of G A) (of G I) r,
      x.comp (Ext.mk₀ (ofHom { S.proj with map_smul' := S.proj_equivariant })) (add_zero r) =
        e := by
  refine ⟨Ext.covariant_sequence_exact₃ _ (shortExact_shortComplexOf S) e rfl, ?_⟩
  rintro ⟨x, rfl⟩
  exact (Ext.comp_assoc_of_second_deg_zero x (Ext.mk₀ (shortComplexOf S).g)
    (shortExact_shortComplexOf S).extClass rfl).trans
      ((congrArg (fun y ↦ x.comp y rfl) (shortExact_shortComplexOf S).comp_extClass).trans
        (Ext.comp_zero _ _ _ _ _))

/-- The connecting maps of `Ext(A, -)` are natural in the short exact sequence. -/
private lemma extDelta_naturality {B' I' Q' : Type} [AddCommGroup B'] [TopologicalSpace B']
    [DiscreteTopology B'] [DistribMulAction G B'] [ContinuousSMul G B'] [AddCommGroup I']
    [TopologicalSpace I'] [DiscreteTopology I'] [DistribMulAction G I'] [ContinuousSMul G I']
    [AddCommGroup Q'] [TopologicalSpace Q'] [DiscreteTopology Q'] [DistribMulAction G Q']
    [ContinuousSMul G Q'] (S : DiscreteShortExact G B I Q) (S' : DiscreteShortExact G B' I' Q')
    (fB : B →+[G] B') (fI : I →+[G] I') (fQ : Q →+[G] Q')
    (hincl : ∀ b, fI (S.incl b) = S'.incl (fB b)) (hproj : ∀ x, fQ (S.proj x) = S'.proj (fI x))
    {r : ℕ} (e : Ext (of G A) (of G Q) r) :
    (extDelta A S r e).comp (Ext.mk₀ (ofHom fB)) (add_zero (r + 1)) =
      extDelta A S' r (e.comp (Ext.mk₀ (ofHom fQ)) (add_zero r)) := by
  let ψ : shortComplexOf S ⟶ shortComplexOf S' :=
    ShortComplex.homMk (ofHom fB) (ofHom fI) (ofHom fQ)
      ((smooth G).ι.map_injective (by ext a; exact (hincl a).symm))
      ((smooth G).ι.map_injective (by ext b; exact (hproj b).symm))
  have h := (shortExact_shortComplexOf S).extClass_naturality (shortExact_shortComplexOf S') ψ
  refine (Ext.comp_assoc_of_third_deg_zero e (shortExact_shortComplexOf S).extClass
    (Ext.mk₀ ψ.τ₁) rfl).trans ((congrArg (fun y ↦ e.comp y rfl) h).trans ?_)
  exact (Ext.comp_assoc_of_second_deg_zero e (Ext.mk₀ ψ.τ₃)
    (shortExact_shortComplexOf S').extClass rfl).symm

end Shift

variable [CompactSpace G] [TotallyDisconnectedSpace G]

/-- The comparison `Extʳ(A, B) ≃+ Hʳ(G, Hom(A, B))` in the single degree `r`, for all `B` divisible
by `n`, natural in `B` and compatible with products. -/
private structure Stage (c : ExtComparison G) (A : Type) [AddCommGroup A] [TopologicalSpace A]
    [DiscreteTopology A] [DistribMulAction G A] [ContinuousSMul G A] [Finite A] (n r : ℕ) where
  /-- The identification `Extʳ(A, B) ≃+ Hʳ(G, Hom(A, B))`. -/
  iso (B : Type) [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B] [DistribMulAction G B]
    [ContinuousSMul G B] (hB : ∀ b : B, ∃ b₀, n • b₀ = b) :
    Ext (of G A) (of G B) r ≃+ continuousCohomology r (ofDiscreteModule ℤ G (InternalHom G A B))
  /-- Naturality in `B`. -/
  iso_comp_mk₀ (B B' : Type) [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B]
    [DistribMulAction G B] [ContinuousSMul G B] [AddCommGroup B'] [TopologicalSpace B']
    [DiscreteTopology B'] [DistribMulAction G B'] [ContinuousSMul G B']
    (hB : ∀ b : B, ∃ b₀, n • b₀ = b) (hB' : ∀ b : B', ∃ b₀, n • b₀ = b) (f : B →+[G] B')
    (w : Ext (of G A) (of G B) r) :
    iso B' hB' (w.comp (Ext.mk₀ (ofHom f)) (add_zero r)) =
      (coeffMap (internalHomPostcomp A f) r).hom (iso B hB w)
  /-- Compatibility with products. -/
  iso_comp (B : Type) [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B]
    [DistribMulAction G B] [ContinuousSMul G B] (hB : ∀ b : B, ∃ b₀, n • b₀ = b) (s : ℕ)
    (z : Ext (trivialZ G) (of G A) s) (w : Ext (of G A) (of G B) r) :
    c.iso (r + s) B (z.comp w (add_comm s r)) =
      (evalTopPairing A B).flip.cup r s (iso B hB w) (c.iso s A z)

variable (c : ExtComparison G) {A : Type} [AddCommGroup A] [TopologicalSpace A]
  [DiscreteTopology A] [DistribMulAction G A] [ContinuousSMul G A]

omit [TotallyDisconnectedSpace G] in
/-- A comparison commutes with the transport of degrees. -/
private lemma iso_cast {M : Type} [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    [DistribMulAction G M] [ContinuousSMul G M] {N : DiscreteMod G} {i j k l : ℕ}
    (e : Ext (trivialZ G) N i) (e' : Ext N (of G M) j) (hk : i + j = k) (hl : i + j = l)
    (h : k = l) :
    c.iso l M (e.comp e' hl) =
      (degreeCast (ofDiscreteModule ℤ G M) h).hom (c.iso k M (e.comp e' hk)) := by
  subst h
  simp

variable [Finite A]

omit [TotallyDisconnectedSpace G] in
/-- The comparison in degree zero: `Hom_G(A, B) = Hom_G(ℤ, Hom(A, B))`, followed by `c`. -/
private lemma exists_stage_zero (n : ℕ) : ∃ t : Stage c A n 0, ∀ (B : Type) [AddCommGroup B]
    [TopologicalSpace B] [DiscreteTopology B] [DistribMulAction G B] [ContinuousSMul G B]
    (hB : ∀ b : B, ∃ b₀, n • b₀ = b) (f : A →+[G] B), t.iso B hB (Ext.mk₀ (ofHom f)) =
      degreeZeroClass (ofDiscreteModule ℤ G (InternalHom G A B)) (InternalHom.of G f.toAddMonoidHom)
        (InternalHom.mem_fixedPoints_iff.mpr fun g a ↦ map_smul f g a) := by
  let iso (B : Type) [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B]
      [DistribMulAction G B] [ContinuousSMul G B] :
      Ext (of G A) (of G B) 0 ≃+
        continuousCohomology 0 (ofDiscreteModule ℤ G (InternalHom G A B)) :=
    Ext.addEquiv₀.trans (homEquiv.symm.trans
      (Ext.addEquiv₀.symm.trans (c.iso 0 (InternalHom G A B))))
  have hiso (B : Type) [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B]
      [DistribMulAction G B] [ContinuousSMul G B] (g : trivialZ G ⟶ of G (InternalHom G A B)) :
      iso B (Ext.mk₀ (ofHom (invHom g))) = c.iso 0 _ (Ext.mk₀ g) := by
    have h1 : Ext.addEquiv₀ (Ext.mk₀ (ofHom (invHom g))) = homEquiv g :=
      Ext.addEquiv₀.apply_symm_apply (ofHom (invHom g))
    simp only [iso, AddEquiv.trans_apply]
    rw [h1, AddEquiv.symm_apply_apply]
    rfl
  have hsurj (B : Type) [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B]
      [DistribMulAction G B] [ContinuousSMul G B] (w : Ext (of G A) (of G B) 0) :
      ∃ g : trivialZ G ⟶ of G (InternalHom G A B), Ext.mk₀ (ofHom (invHom g)) = w := by
    obtain ⟨k, rfl⟩ := (Ext.mk₀_bijective _ _).2 w
    obtain ⟨g, rfl⟩ := homEquiv.surjective k
    exact ⟨g, rfl⟩
  refine ⟨⟨fun B _ _ _ _ _ _ ↦ iso B, ?_, ?_⟩, ?_⟩
  · intro B B' _ _ _ _ _ _ _ _ _ _ _ _ f w
    obtain ⟨g, rfl⟩ := hsurj B w
    have h1 : ofHom (invHom g) ≫ ofHom f =
        ofHom (invHom (g ≫ ofHom (InternalHom.postcomp G f (M := A)))) := rfl
    rw [Ext.mk₀_comp_mk₀, h1, hiso, hiso, ← Ext.mk₀_comp_mk₀]
    exact c.iso_comp_mk₀ _ _ (InternalHom.postcomp G f (M := A)) 0 (Ext.mk₀ g)
  · intro B _ _ _ _ _ _ s z w
    obtain ⟨g, rfl⟩ := hsurj B w
    rw [hiso, c.iso_mk₀]
    refine Eq.trans ?_ (degreeZeroClass_cup (evalTopPairing A B).flip s (evalOne g)
      (evalOne_invariant g) (c.iso s A z)).symm
    rw [iso_cast c z _ (add_zero s) _ (zero_add s).symm, c.iso_comp_mk₀]
    rfl
  · intro B _ _ _ _ _ _ f
    obtain ⟨g, hg⟩ := exists_evalOne_eq (InternalHom.of G f.toAddMonoidHom)
      (InternalHom.mem_fixedPoints_iff.mpr fun g a ↦ map_smul f g a)
    have hf : f = invHom g := DistribMulActionHom.ext fun a ↦
      congrArg (fun ψ : InternalHom G A B ↦ ψ.toAddMonoidHom a) hg.symm
    subst hf
    exact (hiso B g).trans (c.iso_mk₀ _ g)

omit [TotallyDisconnectedSpace G] in
/-- The comparison in degree zero. -/
private lemma nonempty_stage_zero (n : ℕ) : Nonempty (Stage c A n 0) :=
  (exists_stage_zero c n).nonempty

omit [TotallyDisconnectedSpace G] in
/-- The dimension shift for a single module `B`. -/
private lemma exists_iso_succ {n r : ℕ} (hn : n ≠ 0) (hA : ∀ a : A, n • a = 0)
    (t : Stage c A n r) (B : Type) [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B]
    [DistribMulAction G B] [ContinuousSMul G B] (hB : ∀ b : B, ∃ b₀, n • b₀ = b) :
    ∃ e : Ext (of G A) (of G B) (r + 1) ≃+
        continuousCohomology (r + 1) (ofDiscreteModule ℤ G (InternalHom G A B)),
      ∀ w : Ext (of G A) (of G (InjCoindQuotient G B)) r,
        e (extDelta A (injCoindShortExact G B) r w) =
          ((internalHomShortExact (injCoindShortExact G B) hA hB).delta r).hom
            (t.iso _ (exists_nsmul_eq_injCoindQuotient B hn) w) := by
  let S := injCoindShortExact G B
  let T := internalHomShortExact S hA hB
  have hI := exists_nsmul_eq_injCoind (G := G) B hn
  have hQ := exists_nsmul_eq_injCoindQuotient (G := G) B hn
  let δ : continuousCohomology r (ofDiscreteModule ℤ G (InternalHom G A (InjCoindQuotient G B))) →+
      continuousCohomology (r + 1) (ofDiscreteModule ℤ G (InternalHom G A B)) :=
    (T.delta r).hom.toLinearMap.toAddMonoidHom
  have := subsingleton_continuousCohomology_internalHom_discreteCoind G A (InjHull B) r
  have hproj (x : Ext (of G A) (of G (InjCoind G B)) r) :=
    t.iso_comp_mk₀ _ _ hI hQ { S.proj with map_smul' := S.proj_equivariant } x
  refine exists_addEquiv_of_ker_eq (extDelta A S r) (δ.comp (t.iso _ hQ).toAddMonoidHom)
    (extDelta_surjective S r) ?_ fun w ↦ ?_
  · rw [AddMonoidHom.coe_comp]
    exact Function.Surjective.comp (g := δ)
      (fun y ↦ (T.longExact_exact₁ r y).1 (Subsingleton.elim _ _)) (t.iso _ hQ).surjective
  · rw [extDelta_eq_zero_iff]
    refine Iff.trans ?_ (T.longExact_exact₃ r (t.iso _ hQ w)).symm
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨t.iso _ hI x, (hproj x).symm⟩
    · rintro ⟨y, hy⟩
      obtain ⟨x, rfl⟩ := (t.iso _ hI).surjective y
      exact ⟨x, (t.iso _ hQ).injective ((hproj x).trans hy)⟩

omit [TotallyDisconnectedSpace G] in
/-- **The dimension shift.** A comparison in degree `r` induces one in degree `r + 1`. -/
private lemma exists_stage_succ {n r : ℕ} (hn : n ≠ 0) (hA : ∀ a : A, n • a = 0)
    (t : Stage c A n r) : ∃ t' : Stage c A n (r + 1), ∀ (B : Type) [AddCommGroup B]
      [TopologicalSpace B] [DiscreteTopology B] [DistribMulAction G B] [ContinuousSMul G B]
      (hB : ∀ b : B, ∃ b₀, n • b₀ = b) (w : Ext (of G A) (of G (InjCoindQuotient G B)) r),
      t'.iso B hB (extDelta A (injCoindShortExact G B) r w) =
        ((internalHomShortExact (injCoindShortExact G B) hA hB).delta r).hom
          (t.iso _ (exists_nsmul_eq_injCoindQuotient B hn) w) := by
  choose iso hiso using exists_iso_succ c hn hA t
  refine ⟨⟨iso, ?_, ?_⟩, hiso⟩
  · intro B B' _ _ _ _ _ _ _ _ _ _ hB hB' f w
    let S := injCoindShortExact G B
    let S' := injCoindShortExact G B'
    obtain ⟨w, rfl⟩ := extDelta_surjective S r w
    obtain ⟨fI, fQ, hI, hQ, hincl, hproj⟩ := exists_extend_injCoindShortExact S
      (ContinuousMonoidHom.id G) f.toAddMonoidHom (fun g a ↦ map_smul f g a)
    let gI : InjCoind G B →+[G] InjCoind G B' := { fI with map_smul' := hI }
    let gQ : InjCoindQuotient G B →+[G] InjCoindQuotient G B' := { fQ with map_smul' := hQ }
    rw [extDelta_naturality S S' f gI gQ hincl hproj, hiso, hiso, t.iso_comp_mk₀ _ _
      (exists_nsmul_eq_injCoindQuotient B hn)]
    have h := ConcreteCategory.congr_hom ((internalHomShortExact S hA hB).delta_naturality
      (internalHomShortExact S' hA hB') (InternalHom.postcomp G f (M := A))
      (InternalHom.postcomp G gI (M := A)) (InternalHom.postcomp G gQ (M := A))
      (fun φ ↦ InternalHom.ext (AddMonoidHom.ext fun a ↦ hincl _))
      (fun φ ↦ InternalHom.ext (AddMonoidHom.ext fun a ↦ hproj _)) r)
      (t.iso _ (exists_nsmul_eq_injCoindQuotient B hn) w)
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h
    exact h.symm
  · intro B _ _ _ _ _ hB s z w
    let S := injCoindShortExact G B
    obtain ⟨w, rfl⟩ := extDelta_surjective S r w
    rw [hiso, delta_cup_left (internalHomShortExact S hA hB) S (evalTopPairing A B).flip
      (evalTopPairing A (InjCoind G B)).flip (evalTopPairing A (InjCoindQuotient G B)).flip
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl), ← t.iso_comp, ← c.iso_comp_extClass, extDelta_apply]
    have h : r + s + 1 = r + 1 + s := Nat.add_right_comm r s 1
    refine Eq.trans ?_ (iso_cast c (z.comp w (add_comm s r)) (shortExact_shortComplexOf S).extClass
      rfl h h)
    exact congrArg _ (Ext.comp_assoc _ _ _ _ _ (by lia)).symm

omit [TotallyDisconnectedSpace G] in
/-- A comparison in degree `r` induces one in degree `r + 1`. -/
private lemma nonempty_stage_succ {n r : ℕ} (hn : n ≠ 0) (hA : ∀ a : A, n • a = 0)
    (t : Stage c A n r) : Nonempty (Stage c A n (r + 1)) :=
  (exists_stage_succ c hn hA t).nonempty

omit [TotallyDisconnectedSpace G] in
/-- The comparison in every degree. -/
private lemma nonempty_stage {n : ℕ} (hn : n ≠ 0) (hA : ∀ a : A, n • a = 0) (r : ℕ) :
    Nonempty (Stage c A n r) := by
  induction r with
  | zero => exact nonempty_stage_zero c n
  | succ r ih => exact ih.elim (nonempty_stage_succ c hn hA)

end ExtInternalHom

variable [CompactSpace G] [TotallyDisconnectedSpace G]

/-- The comparison of `Extʳ_G(A, B)` with `Hʳ(G, Hom(A, B))` for a finite discrete `G`-module `A`
killed by `n` and all discrete `G`-modules `B` divisible by `n`: isomorphisms which in degree zero
send a homomorphism to its class (`iso_mk₀`), are natural in `B` (`iso_comp_mk₀`), turn the Yoneda
product into the cup product (`iso_comp`), and commute with the connecting maps of the sequences
`0 → B → C(G, D) → C(G, D) ⧸ B → 0` (`iso_comp_extClass`). They exist by
`nonempty_extInternalHomComparison`. -/
structure ExtInternalHomComparison (c : ExtComparison G) (A : Type) [AddCommGroup A]
    [TopologicalSpace A] [DiscreteTopology A] [DistribMulAction G A] [ContinuousSMul G A] [Finite A]
    (n : ℕ) where
  /-- The identification `Extʳ(A, B) ≃+ Hʳ(G, Hom(A, B))`. -/
  iso (r : ℕ) (B : Type) [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B]
    [DistribMulAction G B] [ContinuousSMul G B] (hB : ∀ b : B, ∃ b₀, n • b₀ = b) :
    Ext (DiscreteMod.of G A) (DiscreteMod.of G B) r ≃+
      continuousCohomology r (ofDiscreteModule ℤ G (InternalHom G A B))
  /-- Degree zero. -/
  iso_mk₀ (B : Type) [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B]
    [DistribMulAction G B] [ContinuousSMul G B] (hB : ∀ b : B, ∃ b₀, n • b₀ = b) (f : A →+[G] B) :
    iso 0 B hB (Ext.mk₀ (DiscreteMod.ofHom f)) =
      TauCeti.ContinuousCohomology.degreeZeroClass (ofDiscreteModule ℤ G (InternalHom G A B))
        (InternalHom.of G f.toAddMonoidHom)
        (InternalHom.mem_fixedPoints_iff.mpr fun g a ↦ map_smul f g a)
  /-- Naturality in `B`. -/
  iso_comp_mk₀ (r : ℕ) (B B' : Type) [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B]
    [DistribMulAction G B] [ContinuousSMul G B] [AddCommGroup B'] [TopologicalSpace B']
    [DiscreteTopology B'] [DistribMulAction G B'] [ContinuousSMul G B']
    (hB : ∀ b : B, ∃ b₀, n • b₀ = b) (hB' : ∀ b : B', ∃ b₀, n • b₀ = b) (f : B →+[G] B')
    (w : Ext (DiscreteMod.of G A) (DiscreteMod.of G B) r) :
    iso r B' hB' (w.comp (Ext.mk₀ (DiscreteMod.ofHom f)) (add_zero r)) =
      (ContinuousCohomology.coeffMap (internalHomPostcomp A f) r).hom (iso r B hB w)
  /-- Compatibility with products. -/
  iso_comp (r : ℕ) (B : Type) [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B]
    [DistribMulAction G B] [ContinuousSMul G B] (hB : ∀ b : B, ∃ b₀, n • b₀ = b) (s : ℕ)
    (z : Ext (DiscreteMod.trivialZ G) (DiscreteMod.of G A) s)
    (w : Ext (DiscreteMod.of G A) (DiscreteMod.of G B) r) :
    c.iso (r + s) B (z.comp w (add_comm s r)) =
      (evalTopPairing A B).flip.cup r s (iso r B hB w) (c.iso s A z)
  /-- Compatibility with the connecting maps of `injCoindShortExact`. -/
  iso_comp_extClass (hA : ∀ a : A, n • a = 0) (r : ℕ) (B : Type) [AddCommGroup B]
    [TopologicalSpace B] [DiscreteTopology B] [DistribMulAction G B] [ContinuousSMul G B]
    (hB : ∀ b : B, ∃ b₀, n • b₀ = b) (hQ : ∀ b : InjCoindQuotient G B, ∃ b₀, n • b₀ = b)
    (w : Ext (DiscreteMod.of G A) (DiscreteMod.of G (InjCoindQuotient G B)) r) :
    iso (r + 1) B hB
        (w.comp (DiscreteMod.shortExact_shortComplexOf (injCoindShortExact G B)).extClass rfl) =
      ((internalHomShortExact (injCoindShortExact G B) hA hB).delta r).hom (iso r _ hQ w)

omit [TotallyDisconnectedSpace G] in
/-- The comparison of `Ext` into divisible modules with the cohomology of the internal hom
exists. -/
theorem nonempty_extInternalHomComparison (c : ExtComparison G) (A : Type) [AddCommGroup A]
    [TopologicalSpace A] [DiscreteTopology A] [DistribMulAction G A] [ContinuousSMul G A] [Finite A]
    {n : ℕ} (hn : n ≠ 0) (hA : ∀ a : A, n • a = 0) :
    Nonempty (ExtInternalHomComparison c A n) := by
  obtain ⟨t₀, h₀⟩ := ExtInternalHom.exists_stage_zero c (A := A) n
  choose next hnext using fun r ↦ ExtInternalHom.exists_stage_succ (A := A) (r := r) c hn hA
  let t : ∀ r, ExtInternalHom.Stage c A n r := fun r ↦ Nat.rec t₀ next r
  exact ⟨{
    iso := fun r ↦ (t r).iso
    iso_mk₀ := h₀
    iso_comp_mk₀ := fun r ↦ (t r).iso_comp_mk₀
    iso_comp := fun r ↦ (t r).iso_comp
    iso_comp_extClass := fun _ r B _ _ _ _ _ hB _ w ↦ hnext r (t r) B hB w }⟩

-- the linter would ask to drop `[TotallyDisconnectedSpace G]`, which is part of the statement
set_option linter.unusedSectionVars false in
/-- **Standard result.** `Ext` into a module divisible by `n` from a finite module killed by `n`
is the cohomology of the internal hom. Let `G` be a profinite group, `c` a comparison of `Ext`
with continuous cohomology, `A` a finite discrete `G`-module with `n • A = 0`, and `f : B → B'` a
morphism of discrete `G`-modules on which multiplication by `n` is surjective. Then there are
isomorphisms `φ_r : Ext^r_G(A, B) ≃+ H^r(G, Hom(A, B))` and `φ'_r` for `B'` such that
* `φ'` and `φ` commute with `f` (`f_* ∘ φ = φ' ∘ f_*`);
* for `z ∈ Ext^s_G(ℤ, A)` and `w ∈ Ext^r_G(A, B)`, the Yoneda product `z ∘ w ∈ Ext^{r+s}_G(ℤ, B)`
  corresponds under `c` to the cup product of `φ_r w` and `c z`, in this order, through the
  evaluation pairing `Hom(A, B) × A → B`, and likewise for `B'`. With the opposite order the
  identity would need the sign `(-1)^{rs}`.

J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., BookSurge, 2006, Chapter 0, Example 0.8
(the local-to-global spectral sequence `H^p(G, Ext^q_ℤ(A, B)) ⇒ Ext^{p+q}_G(A, B)` degenerates,
because `Ext^q_ℤ(A, B) = 0` for `q ≥ 1` when `B` is `n`-divisible and `nA = 0`), and Proposition
0.14 (a) for the compatibility with products, up to sign. Piece C-1 of the
split on issue #2380. Searched Mathlib, TauCeti and openai/math: none has `Ext` of discrete
modules compared with the cohomology of the internal hom. The proof is by dimension shifting in
`B`; see the head of this file. -/
theorem exists_ext_equiv_internalHom (c : ExtComparison G) (A B B' : Type) [AddCommGroup A]
    [TopologicalSpace A] [DiscreteTopology A] [DistribMulAction G A] [ContinuousSMul G A]
    [Finite A] [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B] [DistribMulAction G B]
    [ContinuousSMul G B] [AddCommGroup B'] [TopologicalSpace B'] [DiscreteTopology B']
    [DistribMulAction G B'] [ContinuousSMul G B'] (f : B →+[G] B') {n : ℕ}
    (hA : ∀ a : A, n • a = 0) (hB : ∀ b : B, ∃ b₀, n • b₀ = b)
    (hB' : ∀ b : B', ∃ b₀, n • b₀ = b) :
    ∃ (φ : ∀ r, Ext (DiscreteMod.of G A) (DiscreteMod.of G B) r ≃+
        continuousCohomology r (ofDiscreteModule ℤ G (InternalHom G A B)))
      (φ' : ∀ r, Ext (DiscreteMod.of G A) (DiscreteMod.of G B') r ≃+
        continuousCohomology r (ofDiscreteModule ℤ G (InternalHom G A B'))),
      (∀ r (w : Ext (DiscreteMod.of G A) (DiscreteMod.of G B) r),
        φ' r (w.comp (Ext.mk₀ (DiscreteMod.ofHom f)) (add_zero r)) =
          (ContinuousCohomology.coeffMap (internalHomPostcomp A f) r).hom (φ r w)) ∧
      (∀ s r (z : Ext (DiscreteMod.trivialZ G) (DiscreteMod.of G A) s)
        (w : Ext (DiscreteMod.of G A) (DiscreteMod.of G B) r),
        c.iso (r + s) B (z.comp w (add_comm s r)) =
          (evalTopPairing A B).flip.cup r s (φ r w) (c.iso s A z)) ∧
      ∀ s r (z : Ext (DiscreteMod.trivialZ G) (DiscreteMod.of G A) s)
        (w : Ext (DiscreteMod.of G A) (DiscreteMod.of G B') r),
        c.iso (r + s) B' (z.comp w (add_comm s r)) =
          (evalTopPairing A B').flip.cup r s (φ' r w) (c.iso s A z) := by
  -- for `n = 0` the modules `B` and `B'` are zero, so `n` may be replaced by the order of `A`
  obtain ⟨m, hm, hAm, hBm, hBm'⟩ : ∃ m : ℕ, m ≠ 0 ∧ (∀ a : A, m • a = 0) ∧
      (∀ b : B, ∃ b₀, m • b₀ = b) ∧ ∀ b : B', ∃ b₀, m • b₀ = b := by
    rcases eq_or_ne n 0 with rfl | hn
    · refine ⟨Nat.card A, Nat.card_pos.ne', fun a ↦ card_nsmul_eq_zero', fun b ↦ ⟨0, ?_⟩,
        fun b ↦ ⟨0, ?_⟩⟩
      · obtain ⟨b₀, rfl⟩ := hB b
        rw [zero_nsmul, nsmul_zero]
      · obtain ⟨b₀, rfl⟩ := hB' b
        rw [zero_nsmul, nsmul_zero]
    · exact ⟨n, hn, hA, hB, hB'⟩
  let t (r : ℕ) := (ExtInternalHom.nonempty_stage c hm hAm r).some
  exact ⟨fun r ↦ (t r).iso B hBm, fun r ↦ (t r).iso B' hBm',
    fun r w ↦ (t r).iso_comp_mk₀ B B' hBm hBm' f w,
    fun s r z w ↦ (t r).iso_comp B hBm s z w, fun s r z w ↦ (t r).iso_comp B' hBm' s z w⟩

end SectionConjecture.Standard

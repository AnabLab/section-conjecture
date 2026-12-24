import Mathlib.CategoryTheory.CofilteredSystem
import Mathlib.CategoryTheory.Functor.OfSequence
import SectionConjecture.Standard.GlobalGaloisCohomology
import TauCeti.Algebra.Category.ModuleCat.Topology.Homology
import TauCeti.RepresentationTheory.Homological.ContCohomology.CompactDiscrete
import TauCeti.RepresentationTheory.Homological.ContCohomology.Functoriality

/-!
# Continuous cohomology of an inverse limit of finite modules

Let `G` be a profinite group and `X = lim_m Y_m` the inverse limit of a tower
`⋯ → Y_{m+1} → Y_m → ⋯ → Y_0` of finite discrete `G`-modules with surjective transition maps,
with the inverse limit topology. For continuous cochains there is an exact sequence

```text
0 → lim¹_m Hⁿ(G, Y_m) → Hⁿ⁺¹(G, X) → lim_m Hⁿ⁺¹(G, Y_m) → 0.
```

So the map to the compatible systems is always onto, and it is injective when the groups
`Hⁿ(G, Y_m)` are finite, since `lim¹` of a tower of finite groups vanishes. The draft uses this
in §5 to pass from the finite levels `ℤ/p^m[T_n](1)` to `ℤ_p[T_n](1)` ("All the systems of
finite coefficients in the computations have finite cohomology at each level, hence zero derived
inverse-limit term", splitglobal.tex l.124–129).

The inverse limit is given by morphisms `π m : X ⟶ Y m` with `π (m + 1) ≫ t m = π m`, such that
`x ↦ (π m x)_m` is a topological embedding of `X` onto the compatible families. Cohomology is
Mathlib's `continuousCohomology`.

The proof is at the level of homogeneous cochains, whose degree-`i` term is the invariants of
the iterated coinduced module `C(G, C(G, …, X))`.

* `CohomologyLimit.IsLimTower` axiomatises a tower of cochain complexes with degreewise
  surjective transition maps whose inverse limit is `K` in every degree. For it,
  `IsLimTower.exists_homologyMap_eq` builds compatible cocycles inductively (lift the
  primitive of the defect and correct the cocycle), and
  `IsLimTower.eq_zero_of_homologyMap_eq_zero` takes a point of the inverse limit of the finite
  sets of primitives modulo coboundaries (`nonempty_sections_of_finite_inverse_system`), lifts it
  to compatible primitives and passes to the limit. This is the vanishing of `lim¹` of a tower of
  finite groups.
* `CohomologyLimit.isLimTower` checks these conditions for the cochains of `X` and the `Y m`.
  An invariant cochain `F` satisfies `F x = x • F 1`, so it is lifted by lifting `F 1` through a
  section, which is continuous since the levels are discrete (`cochainsMap_surjective`). The limit
  of compatible cochains is taken pointwise; it is continuous because `X` embeds in `∏ Y m`, by
  the exponential law for the compact group `G` (`continuous_of_rmap`).
-/

namespace SectionConjecture.Standard

open CategoryTheory

namespace CohomologyLimit

open HomologicalComplex

section Elementwise

variable {R : Type} [Ring R] [TopologicalSpace R] {K L : CochainComplex (TopModuleCat.{0} R) ℕ}
  {n : ℕ}

variable (K n) in
/-- The class in `Hⁿ(K)` of a cochain `x` with `d x = 0`. -/
noncomputable def cls (x : K.X n) (hx : (K.d n (n + 1)).hom x = 0) : K.homology n :=
  K.homologyπ n (K.cyclesMkOfEq x (n + 1) (by simp) hx)

variable (K n) in
/-- Every class is the class of a cocycle. -/
theorem exists_cls (z : K.homology n) :
    ∃ (x : K.X n) (hx : (K.d n (n + 1)).hom x = 0), cls K n x hx = z := by
  obtain ⟨c, rfl⟩ := K.homologyπ_surjective n z
  refine ⟨K.iCycles n c, K.d_iCycles_apply (n + 1) c, ?_⟩
  unfold cls
  congr 1
  exact K.iCycles_injective n (by simp)

/-- The class of a difference. -/
theorem cls_sub {x x' : K.X n} (hx : (K.d n (n + 1)).hom x = 0)
    (hx' : (K.d n (n + 1)).hom x' = 0) :
    cls K n (x - x') (by rw [map_sub, hx, hx', sub_zero]) = cls K n x hx - cls K n x' hx' := by
  unfold cls
  rw [show K.cyclesMkOfEq (x - x') (n + 1) (by simp) (by rw [map_sub, hx, hx', sub_zero]) =
      K.cyclesMkOfEq x (n + 1) (by simp) hx - K.cyclesMkOfEq x' (n + 1) (by simp) hx' from
    K.iCycles_injective n (by simp)]
  exact map_sub _ _ _

/-- A cocycle has class zero exactly when it is a coboundary, `j` being the preceding degree. -/
theorem cls_eq_zero_iff {j : ℕ} (hj : (ComplexShape.up ℕ).prev n = j) {x : K.X n}
    (hx : (K.d n (n + 1)).hom x = 0) :
    cls K n x hx = 0 ↔ ∃ b : K.X j, (K.d j n).hom b = x := by
  unfold cls
  rw [K.homologyπ_eq_zero_iff n hj]
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨b, ?_⟩
    have := congrArg (K.iCycles n) hb
    simpa using this
  · rintro ⟨b, rfl⟩
    exact ⟨b, K.iCycles_injective n (by simp)⟩

/-- Two cocycles have the same class exactly when they differ by a coboundary. -/
theorem cls_eq_cls_iff {j : ℕ} (hj : (ComplexShape.up ℕ).prev n = j) {x x' : K.X n}
    (hx : (K.d n (n + 1)).hom x = 0) (hx' : (K.d n (n + 1)).hom x' = 0) :
    cls K n x hx = cls K n x' hx' ↔ ∃ b : K.X j, (K.d j n).hom b = x - x' := by
  rw [← sub_eq_zero, ← cls_sub hx hx', cls_eq_zero_iff hj]

/-- `d ∘ d = 0`, elementwise. -/
theorem d_d_apply (i j k : ℕ) (x : K.X i) : (K.d j k).hom ((K.d i j).hom x) = 0 := by
  rw [← ConcreteCategory.comp_apply, K.d_comp_d, TopModuleCat.hom_zero_apply]

/-- A cochain map commutes with `d`, elementwise. -/
theorem f_d_apply (φ : K ⟶ L) (i j : ℕ) (x : K.X i) :
    (φ.f j).hom ((K.d i j).hom x) = (L.d i j).hom ((φ.f i).hom x) := by
  rw [← ConcreteCategory.comp_apply, ← φ.comm, ConcreteCategory.comp_apply]

/-- The map on homology of a cochain map, on classes. -/
theorem homologyMap_cls (φ : K ⟶ L) {x : K.X n} (hx : (K.d n (n + 1)).hom x = 0) :
    homologyMap φ n (cls K n x hx) = cls L n ((φ.f n).hom x) (by
      rw [← ConcreteCategory.comp_apply, φ.comm, ConcreteCategory.comp_apply, hx, map_zero]) := by
  unfold cls
  have h := ConcreteCategory.congr_hom (homologyπ_naturality φ n) (K.cyclesMkOfEq x (n + 1)
    (by simp) hx)
  simp only [ConcreteCategory.comp_apply] at h
  rw [h]
  congr 1
  apply L.iCycles_injective n
  have h' := ConcreteCategory.congr_hom (cyclesMap_i φ n) (K.cyclesMkOfEq x (n + 1) (by simp) hx)
  simp only [ConcreteCategory.comp_apply] at h'
  rw [h']
  simp

end Elementwise

end CohomologyLimit

namespace CohomologyLimit

open HomologicalComplex

section Tower

variable {R : Type} [Ring R] [TopologicalSpace R] {K : CochainComplex (TopModuleCat.{0} R) ℕ}
  {L : ℕ → CochainComplex (TopModuleCat.{0} R) ℕ}

/-- A tower of cochain complexes `L (m + 1) → L m` with surjective transition maps, of which `K`
is the inverse limit in every degree. -/
structure IsLimTower (f : ∀ m, K ⟶ L m) (g : ∀ m, L (m + 1) ⟶ L m) : Prop where
  comp : ∀ m i (x : K.X i), ((g m).f i).hom (((f (m + 1)).f i).hom x) = ((f m).f i).hom x
  surj : ∀ m i, Function.Surjective ((g m).f i).hom
  inj : ∀ i (x x' : K.X i), (∀ m, ((f m).f i).hom x = ((f m).f i).hom x') → x = x'
  lim : ∀ i (y : ∀ m, (L m).X i), (∀ m, ((g m).f i).hom (y (m + 1)) = y m) →
    ∃ x : K.X i, ∀ m, ((f m).f i).hom x = y m

variable {f : ∀ m, K ⟶ L m} {g : ∀ m, L (m + 1) ⟶ L m}

theorem IsLimTower.comp_apply (hT : IsLimTower f g) (m i : ℕ) (x : K.X i) :
    ((g m).f i).hom (((f (m + 1)).f i).hom x) = ((f m).f i).hom x :=
  hT.comp m i x

/-- One step of the inductive choice of compatible cocycles: a cocycle of `L m` in the class
`w m` lifts to a cocycle of `L (m + 1)` in any class `w'` above `w m`. -/
theorem IsLimTower.exists_lift_cocycle (hT : IsLimTower f g) (n m : ℕ)
    (w' : (L (m + 1)).homology n) {a : (L m).X n} (ha : ((L m).d n (n + 1)).hom a = 0)
    (hw : homologyMap (g m) n w' = cls (L m) n a ha) :
    ∃ (a' : (L (m + 1)).X n) (ha' : ((L (m + 1)).d n (n + 1)).hom a' = 0),
      cls (L (m + 1)) n a' ha' = w' ∧ ((g m).f n).hom a' = a := by
  obtain ⟨x, hx, rfl⟩ := exists_cls (L (m + 1)) n w'
  rw [homologyMap_cls] at hw
  obtain ⟨b, hb⟩ := (cls_eq_cls_iff rfl _ ha).mp hw
  obtain ⟨b', rfl⟩ := hT.surj m _ b
  refine ⟨x - ((L (m + 1)).d _ n).hom b', by rw [map_sub, hx, d_d_apply, sub_zero], ?_, ?_⟩
  · exact (cls_eq_cls_iff rfl _ hx).mpr ⟨-b', by simp⟩
  · rw [map_sub, f_d_apply, hb, sub_sub_cancel]

/-- **Compatible cocycles.** A compatible system of classes is represented by a compatible system
of cocycles. -/
theorem IsLimTower.exists_cocycles (hT : IsLimTower f g) (n : ℕ)
    (w : ∀ m, (L m).homology n) (hw : ∀ m, homologyMap (g m) n (w (m + 1)) = w m) :
    ∃ (a : ∀ m, (L m).X n) (ha : ∀ m, ((L m).d n (n + 1)).hom (a m) = 0),
      (∀ m, cls (L m) n (a m) (ha m) = w m) ∧ ∀ m, ((g m).f n).hom (a (m + 1)) = a m := by
  let S : ℕ → Type := fun m ↦
    {a : (L m).X n // ∃ ha : ((L m).d n (n + 1)).hom a = 0, cls (L m) n a ha = w m}
  have h0 : Nonempty (S 0) := by
    obtain ⟨x, hx, hcx⟩ := exists_cls (L 0) n (w 0)
    exact ⟨⟨x, hx, hcx⟩⟩
  have hstep : ∀ m (a : S m), ∃ a' : S (m + 1), ((g m).f n).hom a'.1 = a.1 := by
    rintro m ⟨a, ha, hca⟩
    obtain ⟨a', ha', hca', hga'⟩ := hT.exists_lift_cocycle n m (w (m + 1)) ha
      ((hw m).trans hca.symm)
    exact ⟨⟨a', ha', hca'⟩, hga'⟩
  choose F hF using hstep
  let seq : ∀ m, S m := fun m ↦ Nat.rec (motive := S) (Classical.choice h0) F m
  exact ⟨fun m ↦ (seq m).1, fun m ↦ (seq m).2.1, fun m ↦ (seq m).2.2, fun m ↦ hF m (seq m)⟩

/-- **Surjectivity onto compatible systems of classes.** -/
theorem IsLimTower.exists_homologyMap_eq (hT : IsLimTower f g) (n : ℕ)
    (w : ∀ m, (L m).homology n) (hw : ∀ m, homologyMap (g m) n (w (m + 1)) = w m) :
    ∃ z : K.homology n, ∀ m, homologyMap (f m) n z = w m := by
  obtain ⟨a, ha, hca, hga⟩ := hT.exists_cocycles n w hw
  obtain ⟨x, hx⟩ := hT.lim n a hga
  have hdx : (K.d n (n + 1)).hom x = 0 := hT.inj _ _ _ fun m ↦ by
    rw [f_d_apply, hx, ha, map_zero]
  refine ⟨cls K n x hdx, fun m ↦ ?_⟩
  rw [homologyMap_cls]
  simp_rw [hx m]
  exact hca m

/-- **Injectivity** when the homology one degree below is finite: a class of `Hⁿ⁺¹(K)` whose images
in all the `Hⁿ⁺¹(L m)` vanish is zero. The primitives of its images form, modulo coboundaries,
a tower of nonempty finite sets (`Hⁿ(L m)` acts on them simply transitively); a point of its
limit gives compatible primitives, whose limit is a primitive. -/
theorem IsLimTower.eq_zero_of_homologyMap_eq_zero (hT : IsLimTower f g) (n : ℕ)
    (hfin : ∀ m, Finite ((L m).homology n)) (z : K.homology (n + 1))
    (hz : ∀ m, homologyMap (f m) (n + 1) z = 0) : z = 0 := by
  obtain ⟨c, hc, rfl⟩ := exists_cls K (n + 1) z
  let P : ℕ → Type := fun m ↦
    {b : (L m).X n // ((L m).d n (n + 1)).hom b = ((f m).f (n + 1)).hom c}
  have hP : ∀ m, Nonempty (P m) := fun m ↦ by
    have h := hz m
    rw [homologyMap_cls, cls_eq_zero_iff (CochainComplex.prev_nat_succ n)] at h
    obtain ⟨b, hb⟩ := h
    exact ⟨⟨b, hb⟩⟩
  let j := (ComplexShape.up ℕ).prev n
  let rel : ∀ m, Setoid (P m) := fun m ↦
    { r := fun b b' ↦ ∃ e : (L m).X j, ((L m).d j n).hom e = b.1 - b'.1
      iseqv := ⟨fun b ↦ ⟨0, by simp⟩, fun ⟨e, he⟩ ↦ ⟨-e, by simp [he]⟩,
        fun ⟨e, he⟩ ⟨e', he'⟩ ↦ ⟨e + e', by simp [he, he']⟩⟩ }
  let Q : ℕ → Type := fun m ↦ Quotient (rel m)
  let gP : ∀ m, P (m + 1) → P m := fun m b ↦
    ⟨((g m).f n).hom b.1, by rw [← f_d_apply, b.2, hT.comp_apply]⟩
  let gQ : ∀ m, Q (m + 1) → Q m := fun m ↦ Quotient.map (gP m) fun b b' h ↦ by
    obtain ⟨e, he⟩ := h
    exact ⟨((g m).f j).hom e, by rw [← f_d_apply, he, map_sub]⟩
  have hQfin : ∀ m, Finite (Q m) := fun m ↦ by
    obtain ⟨b₀⟩ := hP m
    have hd : ∀ b : P m, ((L m).d n (n + 1)).hom (b.1 - b₀.1) = 0 := fun b ↦ by
      rw [map_sub, b.2, b₀.2, sub_self]
    refine Finite.of_injective (fun q : Q m ↦ Quotient.lift
      (fun b ↦ cls (L m) n (b.1 - b₀.1) (hd b)) (fun b b' h ↦ by
        obtain ⟨e, he⟩ := h
        exact (cls_eq_cls_iff rfl _ _).mpr ⟨e, by rw [he]; abel⟩) q) ?_
    intro q q' h
    induction q using Quotient.inductionOn
    induction q' using Quotient.inductionOn
    apply Quotient.sound
    obtain ⟨e, he⟩ := (cls_eq_cls_iff rfl _ _).mp h
    exact ⟨e, by rw [he]; abel⟩
  let F : ℕᵒᵖ ⥤ Type := Functor.ofOpSequence (X := Q) fun m ↦ TypeCat.ofHom (gQ m)
  have : ∀ i, Finite (F.obj i) := fun i ↦ hQfin i.unop
  have : ∀ i, Nonempty (F.obj i) := fun i ↦ (hP i.unop).map (Quotient.mk _)
  obtain ⟨s, hs⟩ := nonempty_sections_of_finite_inverse_system F
  have hs' : ∀ m, gQ m (s (Opposite.op (m + 1))) = s (Opposite.op m) := fun m ↦ by
    have h := hs (homOfLE (Nat.le_add_right m 1)).op
    rw [Functor.ofOpSequence_map_homOfLE_succ] at h
    exact h
  let S : ℕ → Type := fun m ↦ {b : P m // Quotient.mk (rel m) b = s (Opposite.op m)}
  have h0 : Nonempty (S 0) := by
    obtain ⟨b, hb⟩ := Quotient.exists_rep (s (Opposite.op 0) : Q 0)
    exact ⟨⟨b, hb⟩⟩
  have hstep : ∀ m (b : S m), ∃ b' : S (m + 1), (gP m b'.1).1 = b.1.1 := by
    rintro m ⟨b, hb⟩
    obtain ⟨b', hb'⟩ := Quotient.exists_rep (s (Opposite.op (m + 1)) : Q (m + 1))
    have hq : Quotient.mk (rel m) (gP m b') = Quotient.mk (rel m) b := by
      change gQ m (Quotient.mk _ b') = _
      rw [hb', hs' m, hb]
    obtain ⟨e, he⟩ := Quotient.exact hq
    obtain ⟨e', rfl⟩ := hT.surj m j e
    refine ⟨⟨⟨b'.1 - ((L (m + 1)).d j n).hom e', by rw [map_sub, b'.2, d_d_apply, sub_zero]⟩,
      ?_⟩, ?_⟩
    · rw [← hb']
      exact Quotient.sound ⟨-e', by simp⟩
    · change ((g m).f n).hom (b'.1 - _) = b.1
      rw [map_sub, f_d_apply, he]
      exact sub_sub_cancel _ _
  choose G hG using hstep
  let seq : ∀ m, S m := fun m ↦ Nat.rec (motive := S) (Classical.choice h0) G m
  obtain ⟨x, hx⟩ := hT.lim n (fun m ↦ (seq m).1.1) fun m ↦ hG m (seq m)
  refine (cls_eq_zero_iff (CochainComplex.prev_nat_succ n) hc).mpr
    ⟨x, hT.inj _ _ _ fun m ↦ ?_⟩
  rw [f_d_apply, hx]
  exact (seq m).1.2

end Tower

end CohomologyLimit

namespace CohomologyLimit

section Resolution

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The map `resolutionX X i → resolutionX Y i` induced by `f : X ⟶ Y`, that is `F ↦ f ∘ F` in
every variable. -/
noncomputable abbrev rmap {X Y : TopRep.{0} ℤ G} (f : X ⟶ Y) (i : ℕ) :
    (TopRep.resolutionX X i).V → (TopRep.resolutionX Y i).V :=
  fun F ↦ (_root_.ContinuousCohomology.resolutionMap (ContinuousMonoidHom.id G) f i) F

theorem rmap_succ_apply {X Y : TopRep.{0} ℤ G} (f : X ⟶ Y) (i : ℕ)
    (F : (TopRep.resolutionX X (i + 1)).V) (x : G) :
    (rmap f (i + 1) F : C(G, (TopRep.resolutionX Y i).V)) x =
      rmap f i ((F : C(G, (TopRep.resolutionX X i).V)) x) :=
  rfl

theorem rmap_comp_apply {X Y Z : TopRep.{0} ℤ G} (f : X ⟶ Y) (g : Y ⟶ Z) :
    ∀ (i : ℕ) (F : (TopRep.resolutionX X i).V), rmap g i (rmap f i F) = rmap (f ≫ g) i F
  | 0, _ => rfl
  | i + 1, F => ContinuousMap.ext fun x ↦ by
    rw [rmap_succ_apply, rmap_succ_apply, rmap_succ_apply, rmap_comp_apply f g i]

theorem rmap_ρ {X Y : TopRep.{0} ℤ G} (f : X ⟶ Y) (i : ℕ) (g : G)
    (F : (TopRep.resolutionX X i).V) :
    rmap f i ((TopRep.resolutionX X i).ρ g F) = (TopRep.resolutionX Y i).ρ g (rmap f i F) :=
  TopRep.hom_comm_apply _ g F

/-- Over a compact group, `rmap` of a surjection between discrete representations is
surjective: compose with a section, which is continuous on a discrete space. -/
theorem rmap_surjective [CompactSpace G] {Y Y' : TopRep.{0} ℤ G} [DiscreteTopology Y.V]
    [DiscreteTopology Y'.V] (t : Y' ⟶ Y) (ht : Function.Surjective t.hom) :
    ∀ i, Function.Surjective (rmap t i)
  | 0 => ht
  | i + 1 => fun F ↦ by
    have hs := rmap_surjective t ht i
    let F' : C(G, (TopRep.resolutionX Y' i).V) :=
      ⟨Function.surjInv hs ∘ (F : C(G, (TopRep.resolutionX Y i).V)),
        continuous_of_discreteTopology.comp F.continuous⟩
    refine ⟨F', ContinuousMap.ext fun x ↦ ?_⟩
    rw [rmap_succ_apply]
    exact Function.surjInv_eq hs _

variable {X : TopRep.{0} ℤ G} {Y : ℕ → TopRep.{0} ℤ G} {π : ∀ m, X ⟶ Y m}

/-- The maps `rmap (π m) i` are jointly injective. -/
theorem rmap_injective (hX : Function.Injective fun (x : X) (m : ℕ) ↦ (π m).hom x) :
    ∀ (i : ℕ) (F F' : (TopRep.resolutionX X i).V), (∀ m, rmap (π m) i F = rmap (π m) i F') →
      F = F'
  | 0, F, F', h => hX (funext h)
  | i + 1, F, F', h => ContinuousMap.ext fun x ↦ rmap_injective hX i _ _ fun m ↦ by
    rw [← rmap_succ_apply, ← rmap_succ_apply, h m]

/-- A map into `resolutionX X i` is continuous as soon as its composites with all the
`rmap (π m) i` are. -/
theorem continuous_of_rmap [CompactSpace G] (hX : Topology.IsEmbedding fun (x : X) (m : ℕ) ↦
      (π m).hom x) :
    ∀ (i : ℕ) (T : Type) [TopologicalSpace T] (h : T → (TopRep.resolutionX X i).V),
      (∀ m, Continuous (rmap (π m) i ∘ h)) → Continuous h
  | 0, _, _, _, hc => hX.continuous_iff.mpr (continuous_pi hc)
  | i + 1, T, _, h, hc => by
    let u : T × G → (TopRep.resolutionX X i).V :=
      fun p ↦ (h p.1 : C(G, (TopRep.resolutionX X i).V)) p.2
    have hu : Continuous u := continuous_of_rmap hX i (T × G) u fun m ↦ by
      have h1 : Continuous fun p : T × G ↦
          ((rmap (π m) (i + 1) (h p.1) : C(G, (TopRep.resolutionX (Y m) i).V)), p.2) :=
        ((hc m).comp continuous_fst).prodMk continuous_snd
      exact continuous_eval.comp h1
    exact (ContinuousMap.curry ⟨u, hu⟩).continuous

/-- Compatible families in the `resolutionX (Y m) i` come from `resolutionX X i`. -/
theorem exists_rmap_eq [CompactSpace G] {t : ∀ m, Y (m + 1) ⟶ Y m}
    (hπ : ∀ m, π (m + 1) ≫ t m = π m)
    (hX : Topology.IsEmbedding fun (x : X) (m : ℕ) ↦ (π m).hom x)
    (hXs : ∀ y : ∀ m, Y m, (∀ m, (t m).hom (y (m + 1)) = y m) →
      ∃ x : X, ∀ m, (π m).hom x = y m) :
    ∀ (i : ℕ) (y : ∀ m, (TopRep.resolutionX (Y m) i).V),
      (∀ m, rmap (t m) i (y (m + 1)) = y m) → ∃ F, ∀ m, rmap (π m) i F = y m
  | 0, y, hy => hXs y hy
  | i + 1, y, hy => by
    have h : ∀ x : G, ∃ F, ∀ m, rmap (π m) i F = (y m : C(G, (TopRep.resolutionX (Y m) i).V)) x :=
      fun x ↦ exists_rmap_eq hπ hX hXs i _ fun m ↦ by
        rw [← rmap_succ_apply, hy m]
    choose F hF using h
    have hc : Continuous F := continuous_of_rmap hX i G F fun m ↦ by
      have : rmap (π m) i ∘ F = (y m : C(G, (TopRep.resolutionX (Y m) i).V)) := funext (hF · m)
      rw [this]
      exact ContinuousMap.continuous _
    exact ⟨(⟨F, hc⟩ : C(G, (TopRep.resolutionX X i).V)), fun m ↦ ContinuousMap.ext (hF · m)⟩

end Resolution

section Cochains

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

attribute [local instance] TopRep.distribMulAction

omit [CompactSpace G] in
/-- A finite discrete representation is smooth discrete. -/
theorem isSmoothDiscrete {Y : TopRep.{0} ℤ G} (hY : IsFiniteDiscreteRep Y) :
    TauCeti.IsSmoothDiscrete ℤ Y :=
  have := hY.discrete
  (TauCeti.isSmoothDiscrete_iff_continuousSMul Y).2 ⟨by
    simpa only [TopRep.distribMulAction_smul] using hY.continuous_action⟩

/-- **Lifting cochains.** Over a compact group, the map on homogeneous cochains induced by a
surjection of finite discrete representations is surjective. An invariant `F` is determined by
`F 1` through `F x = x • F 1`; lift `F 1` and spread the lift out by the action. -/
theorem cochainsMap_surjective {Y Y' : TopRep.{0} ℤ G} (hY : IsFiniteDiscreteRep Y)
    (hY' : IsFiniteDiscreteRep Y') (t : Y' ⟶ Y) (ht : Function.Surjective t.hom) (i : ℕ) :
    Function.Surjective
      ((_root_.ContinuousCohomology.cochainsMap (ContinuousMonoidHom.id G) t).f i).hom := by
  intro v
  have := hY.discrete
  have := hY'.discrete
  have : ContinuousSMul G (TopRep.resolutionX Y' i).V :=
    ((isSmoothDiscrete hY').resolutionX i).continuousSMul
  obtain ⟨w', hw'⟩ := rmap_surjective t ht i ((v.1 : C(G, (TopRep.resolutionX Y i).V)) 1)
  let F' : C(G, (TopRep.resolutionX Y' i).V) := ⟨fun x ↦ (TopRep.resolutionX Y' i).ρ x w', by
    have : Continuous fun x : G ↦ x • w' := continuous_id.smul continuous_const
    simpa only [TopRep.distribMulAction_smul] using this⟩
  have hF' : ∀ g, (TopRep.resolutionX Y' (i + 1)).ρ g F' = F' := fun g ↦
    ContinuousMap.ext fun x ↦ by
      rw [TopRep.resolutionX_succ_ρ_apply_apply]
      change (TopRep.resolutionX Y' i).ρ g ((TopRep.resolutionX Y' i).ρ (g⁻¹ * x) w') =
        (TopRep.resolutionX Y' i).ρ x w'
      have h := congrArg (fun φ ↦ φ w') (map_mul (TopRep.resolutionX Y' i).ρ g (g⁻¹ * x))
      rw [mul_inv_cancel_left] at h
      exact h.symm
  refine ⟨⟨F', hF'⟩, Subtype.ext (ContinuousMap.ext fun x ↦ ?_)⟩
  change rmap t i ((TopRep.resolutionX Y' i).ρ x w') = (v.1 : C(G, (TopRep.resolutionX Y i).V)) x
  rw [rmap_ρ, hw']
  have hv := congrArg (fun F : C(G, (TopRep.resolutionX Y i).V) ↦ F x) (v.2 x)
  change (TopRep.resolutionX Y i).ρ x ((v.1 : C(G, (TopRep.resolutionX Y i).V)) (x⁻¹ * x)) =
    (v.1 : C(G, (TopRep.resolutionX Y i).V)) x at hv
  rw [inv_mul_cancel] at hv
  exact hv

/-- The homogeneous cochains of `X` are the inverse limit of those of the `Y m`. -/
theorem isLimTower (X : TopRep.{0} ℤ G) (Y : ℕ → TopRep.{0} ℤ G)
    (hY : ∀ m, IsFiniteDiscreteRep (Y m)) (π : ∀ m, X ⟶ Y m) (t : ∀ m, Y (m + 1) ⟶ Y m)
    (ht : ∀ m, Function.Surjective (t m).hom) (hπ : ∀ m, π (m + 1) ≫ t m = π m)
    (hX : Topology.IsEmbedding fun (x : X) (m : ℕ) ↦ (π m).hom x)
    (hXs : ∀ y : ∀ m, Y m, (∀ m, (t m).hom (y (m + 1)) = y m) →
      ∃ x : X, ∀ m, (π m).hom x = y m) :
    IsLimTower (K := TopRep.homogeneousCochains X)
      (L := fun m ↦ TopRep.homogeneousCochains (Y m))
      (fun m ↦ _root_.ContinuousCohomology.cochainsMap (ContinuousMonoidHom.id G) (π m))
      (fun m ↦ _root_.ContinuousCohomology.cochainsMap (ContinuousMonoidHom.id G) (t m)) where
  comp m i v := Subtype.ext (by
    change rmap (t m) (i + 1) (rmap (π (m + 1)) (i + 1) v.1) = rmap (π m) (i + 1) v.1
    rw [rmap_comp_apply, hπ])
  surj m i := cochainsMap_surjective (hY m) (hY (m + 1)) (t m) (ht m) i
  inj i v v' h := Subtype.ext (rmap_injective hX.injective (i + 1) _ _ fun m ↦
    congrArg Subtype.val (h m))
  lim i y hy := by
    obtain ⟨F, hF⟩ := exists_rmap_eq hπ hX hXs (i + 1) (fun m ↦ (y m).1) fun m ↦
      congrArg Subtype.val (hy m)
    have hinv : ∀ g, (TopRep.resolutionX X (i + 1)).ρ g F = F := fun g ↦
      rmap_injective hX.injective (i + 1) _ _ fun m ↦ by
        rw [rmap_ρ, hF]
        exact (y m).2 g
    exact ⟨⟨F, hinv⟩, fun m ↦ Subtype.ext (hF m)⟩

end Cochains

end CohomologyLimit

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- Let `G` be a compact group and `X = lim_m Y_m` the inverse limit,
with the inverse limit topology, of a tower of finite discrete `G`-modules `Y_m` with surjective
transition maps `t m : Y_{m+1} → Y_m`. Then every compatible system of classes
`w_m ∈ Hⁿ(G, Y_m)` is the image of a class of `Hⁿ(G, X)`. J. Tate, *Relations between `K₂` and
Galois cohomology*, Invent. Math. 36 (1976), 257–274, §2, Proposition 2.2 (the exact sequence
`0 → lim¹ Hⁿ⁻¹(G, Y_m) → Hⁿ(G, X) → lim Hⁿ(G, Y_m) → 0` of continuous cochain cohomology); see
also J. Neukirch, A. Schmidt and K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Springer,
2008, Ch. II, §7. The proof is at the cochain level, see the module docstring. -/
theorem exists_map_eq_of_isInverseLimit (X : TopRep.{0} ℤ G) (Y : ℕ → TopRep.{0} ℤ G)
    (hY : ∀ m, IsFiniteDiscreteRep (Y m)) (π : ∀ m, X ⟶ Y m) (t : ∀ m, Y (m + 1) ⟶ Y m)
    (ht : ∀ m, Function.Surjective (t m).hom) (hπ : ∀ m, π (m + 1) ≫ t m = π m)
    (hX : Topology.IsEmbedding fun (x : X) (m : ℕ) ↦ (π m).hom x)
    (hXs : ∀ y : ∀ m, Y m, (∀ m, (t m).hom (y (m + 1)) = y m) → ∃ x : X, ∀ m, (π m).hom x = y m)
    (n : ℕ) (w : ∀ m, continuousCohomology n (Y m))
    (hw : ∀ m, ContinuousCohomology.map (ContinuousMonoidHom.id G) (t m) n (w (m + 1)) = w m) :
    ∃ z : continuousCohomology n X,
      ∀ m, ContinuousCohomology.map (ContinuousMonoidHom.id G) (π m) n z = w m := by
  exact (CohomologyLimit.isLimTower X Y hY π t ht hπ hX hXs).exists_homologyMap_eq n w hw

/-- Let `G` be a compact group and `X = lim_m Y_m` the inverse limit,
with the inverse limit topology, of a tower of finite discrete `G`-modules `Y_m` with surjective
transition maps `t m : Y_{m+1} → Y_m`. If the groups `Hⁿ(G, Y_m)` are finite, then a class of
`Hⁿ⁺¹(G, X)` whose images in all the `Hⁿ⁺¹(G, Y_m)` vanish is zero: the kernel is
`lim¹ Hⁿ(G, Y_m)`, which vanishes for a tower of finite groups. J. Tate, *Relations between `K₂`
and Galois cohomology*, Invent. Math. 36 (1976), 257–274, §2, Proposition 2.2; see also
J. Neukirch, A. Schmidt and K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Springer, 2008,
Ch. II, §7. The proof is at the cochain level, see the module docstring. -/
theorem eq_zero_of_map_eq_zero_of_isInverseLimit (X : TopRep.{0} ℤ G) (Y : ℕ → TopRep.{0} ℤ G)
    (hY : ∀ m, IsFiniteDiscreteRep (Y m)) (π : ∀ m, X ⟶ Y m) (t : ∀ m, Y (m + 1) ⟶ Y m)
    (ht : ∀ m, Function.Surjective (t m).hom) (hπ : ∀ m, π (m + 1) ≫ t m = π m)
    (hX : Topology.IsEmbedding fun (x : X) (m : ℕ) ↦ (π m).hom x)
    (hXs : ∀ y : ∀ m, Y m, (∀ m, (t m).hom (y (m + 1)) = y m) → ∃ x : X, ∀ m, (π m).hom x = y m)
    (n : ℕ) (hfin : ∀ m, Finite (continuousCohomology n (Y m)))
    (z : continuousCohomology (n + 1) X)
    (hz : ∀ m, ContinuousCohomology.map (ContinuousMonoidHom.id G) (π m) (n + 1) z = 0) :
    z = 0 := by
  exact (CohomologyLimit.isLimTower X Y hY π t ht hπ hX hXs).eq_zero_of_homologyMap_eq_zero n
    hfin z hz

end SectionConjecture.Standard

import SectionConjecture.Foundations.CurveNormalModel
import SectionConjecture.Standard.NormalModelComponents
import SectionConjecture.Standard.NormalModelNode
import SectionConjecture.Standard.NormalModelRealize
import SectionConjecture.Standard.PositiveGenusComponents
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Sturdy models of curves

Semistable normal models of curves over a discrete valuation ring, and the sturdy models of
Pop and Stix, *Arithmetic in the fundamental group of a p-adic curve*, arXiv:1111.1354v1, §5.2,
p. 19: every component of the special fibre has genus at least `2`, and two distinct components
meet at most once. A component is recorded by its valuation on the function field (a valuation of
type `1v` in the paper, Appendix A.2.2).

* `NormalModel.IsSemistable`: the closed points of the geometric special fibre are smooth points
  or ordinary double points.
* `NormalModel.IsCentre`: the centre of a valuation of the function field on a model.
* `SturdyModel K M O`: a sturdy model over `O` of the curve over `K` with function field `M`.
* `SturdyModel.through w`: the components through the centre of `w`.

§5.2 uses three facts about these models: automorphisms of the function field permute the
components (`SturdyModel.comap_mem_comp`, proved), at most two components pass through a point
(`SturdyModel.card_through_le_two`, proved), and the node on two components carries a valuation
invariant under all automorphisms that preserve the pair (`SturdyModel.exists_invariant_valuation`,
proved).
-/

noncomputable section

namespace SectionConjecture

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

namespace SmoothProjCurve.NormalModel

variable {K : Type} [Field K] {X : SmoothProjCurve K} {O : ValuationSubring K}
  (𝒳 : X.NormalModel O) {F : Type} [Field F] [Algebra K F]

/-- **Semistable models.** Every closed point of every geometric special fibre is a smooth point,
with completed local ring `κ⟦t⟧`, or an ordinary double point, with completed local ring
`κ⟦x, y⟧ / (x y)`. Here `κ` runs over the algebraically closed extensions of the residue field of
`O`. In particular the geometric special fibre is reduced (Stacks Project, Tags 0C46, 0C47 and
0C49; semistable curves are treated in Q. Liu, *Algebraic Geometry and Arithmetic Curves*,
Oxford, 2002, §10.3). -/
def IsSemistable : Prop :=
  ∀ (κ : Type) [Field κ] [IsAlgClosed κ] (φ : O →+* κ), RingHom.ker φ = maximalIdeal O →
    ∀ x : (𝒳.fibre φ).X, IsClosed {x} →
      let R := (𝒳.fibre φ).X.presheaf.stalk x
      Nonempty (AdicCompletion (maximalIdeal R) R ≃+* PowerSeries κ) ∨
        Nonempty (AdicCompletion (maximalIdeal R) R ≃+*
          MvPowerSeries (Fin 2) κ ⧸
            Ideal.span {(MvPowerSeries.X 0 * MvPowerSeries.X 1 : MvPowerSeries (Fin 2) κ)})

/-- `κ⟦x, y⟧ → κ⟦t⟧` that sends the variable `i` to `t` and the other one to `0`. -/
private def nodeBranch (κ : Type) [Field κ] (i : Fin 2) :
    MvPowerSeries (Fin 2) κ →+* PowerSeries κ where
  toFun f := PowerSeries.mk fun n => MvPowerSeries.coeff (Finsupp.single i n) f
  map_zero' := by ext n; simp
  map_one' := by ext n; simp [MvPowerSeries.coeff_one, PowerSeries.coeff_one]
  map_add' f g := by ext n; simp
  map_mul' f g := by
    ext n
    rw [PowerSeries.coeff_mk, MvPowerSeries.coeff_mul, PowerSeries.coeff_mul,
      Finsupp.antidiagonal_single, Finset.sum_map]
    simp

private theorem mem_ker_nodeBranch {κ : Type} [Field κ] {i j : Fin 2} (hij : i ≠ j)
    {f : MvPowerSeries (Fin 2) κ} (hf : f ∈ RingHom.ker (nodeBranch κ i)) :
    MvPowerSeries.X j ∣ f := by
  rw [MvPowerSeries.X_dvd_iff]
  intro m hm
  have h : m = Finsupp.single i (m i) := by
    ext l
    rcases eq_or_ne l i with rfl | hl
    · simp
    · have : l = j := by omega
      rw [this, hm, Finsupp.single_eq_of_ne hij.symm]
  have h1 : PowerSeries.coeff (m i) (nodeBranch κ i f) = 0 := by
    rw [RingHom.mem_ker.mp hf, map_zero]
  rw [h]
  simpa [nodeBranch] using h1

/-- The completed local ring at a smooth point or an ordinary double point has at most two minimal
primes. -/
private theorem exists_two_minimal {κ S : Type} [Field κ] [CommRing S]
    (h : Nonempty (S ≃+* PowerSeries κ) ∨ Nonempty (S ≃+* MvPowerSeries (Fin 2) κ ⧸
      Ideal.span {(MvPowerSeries.X 0 * MvPowerSeries.X 1 : MvPowerSeries (Fin 2) κ)})) :
    ∃ q : Fin 2 → PrimeSpectrum S, ∀ p : PrimeSpectrum S, ∃ i, q i ≤ p := by
  rcases h with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · have : IsDomain S := e.injective.isDomain e.toRingHom
    exact ⟨fun _ => ⊥, fun p => ⟨0, bot_le⟩⟩
  · let I := Ideal.span {(MvPowerSeries.X 0 * MvPowerSeries.X 1 : MvPowerSeries (Fin 2) κ)}
    let π : MvPowerSeries (Fin 2) κ →+* S := e.symm.toRingHom.comp (Ideal.Quotient.mk I)
    have hI (i : Fin 2) : ∀ a ∈ I, nodeBranch κ i a = 0 := by
      have hX : nodeBranch κ i (MvPowerSeries.X 0 * MvPowerSeries.X 1) = 0 := by
        have h (j : Fin 2) (hj : j ≠ i) : nodeBranch κ i (MvPowerSeries.X j) = 0 := by
          ext n
          simp only [nodeBranch, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
            PowerSeries.coeff_mk, MvPowerSeries.coeff_X, map_zero]
          rw [ite_eq_right]
          intro h
          have := DFunLike.congr_fun h j
          rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hj] at this
          exact zero_ne_one this
        rw [map_mul]
        fin_cases i
        · rw [h 1 (by decide), mul_zero]
        · rw [h 0 (by decide), zero_mul]
      intro a ha
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp ha
      rw [map_mul, hX, zero_mul]
    let b (i : Fin 2) : S →+* PowerSeries κ := (Ideal.Quotient.lift I _ (hI i)).comp e.toRingHom
    refine ⟨fun i => ⟨RingHom.ker (b i), RingHom.ker_isPrime _⟩, fun p => ?_⟩
    have hle (i j : Fin 2) (hij : i ≠ j) (hp : π (MvPowerSeries.X j) ∈ p.asIdeal) :
        RingHom.ker (b i) ≤ p.asIdeal := by
      intro s hs
      obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (e s)
      have hs' : s = π a := by
        change s = e.symm (Ideal.Quotient.mk I a)
        rw [ha, e.symm_apply_apply]
      have h0 : nodeBranch κ i a = 0 := by
        have : Ideal.Quotient.lift I _ (hI i) (e s) = 0 := hs
        rwa [← ha, Ideal.Quotient.lift_mk] at this
      obtain ⟨c, rfl⟩ := mem_ker_nodeBranch hij h0
      rw [hs', map_mul]
      exact p.asIdeal.mul_mem_right _ hp
    have h0 : π (MvPowerSeries.X 0) * π (MvPowerSeries.X 1) ∈ p.asIdeal := by
      rw [← map_mul]
      change e.symm (Ideal.Quotient.mk I _) ∈ _
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _), map_zero]
      exact zero_mem _
    rcases p.2.mem_or_mem h0 with h | h
    exacts [⟨1, hle 1 0 (by decide) h⟩, ⟨0, hle 0 1 (by decide) h⟩]

section Reduced

private theorem isReduced_node (κ : Type) [Field κ] :
    _root_.IsReduced (MvPowerSeries (Fin 2) κ ⧸
      Ideal.span {(MvPowerSeries.X 0 * MvPowerSeries.X 1 : MvPowerSeries (Fin 2) κ)}) := by
  let I := Ideal.span {(MvPowerSeries.X 0 * MvPowerSeries.X 1 : MvPowerSeries (Fin 2) κ)}
  change _root_.IsReduced (MvPowerSeries (Fin 2) κ ⧸ I)
  have vanishes (i j : Fin 2) (hj : j ≠ i) : nodeBranch κ i (MvPowerSeries.X j) = 0 := by
    ext n
    simp only [nodeBranch, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      PowerSeries.coeff_mk, MvPowerSeries.coeff_X, map_zero]
    rw [ite_eq_right]
    intro h
    have := DFunLike.congr_fun h j
    rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hj] at this
    exact zero_ne_one this
  have kills (i : Fin 2) : ∀ a ∈ I, nodeBranch κ i a = 0 := by
    have hz : nodeBranch κ i (MvPowerSeries.X 0 * MvPowerSeries.X 1) = 0 := by
      rw [map_mul]
      have hi : i = 0 ∨ i = 1 := by omega
      rcases hi with rfl | rfl
      · rw [vanishes 0 1 (by decide), mul_zero]
      · rw [vanishes 1 0 (by decide), zero_mul]
    intro a ha
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp ha
    rw [map_mul, hz, zero_mul]
  constructor
  intro a ha
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨n, hn⟩ := ha
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hn
  have br (i : Fin 2) : f ∈ RingHom.ker (nodeBranch κ i) := by
    have h := kills i _ hn
    rw [map_pow] at h
    exact eq_zero_of_pow_eq_zero h
  obtain ⟨g, hg⟩ := mem_ker_nodeBranch (by decide : (1 : Fin 2) ≠ 0) (br 1)
  have hf : MvPowerSeries.X 1 ∣ f := mem_ker_nodeBranch (by decide : (0 : Fin 2) ≠ 1) (br 0)
  have hg' : MvPowerSeries.X 1 ∣ g := by
    rw [MvPowerSeries.X_dvd_iff]
    intro m hm
    have hz := MvPowerSeries.X_dvd_iff.mp hf (Finsupp.single 0 1 + m) (by simp [hm])
    rw [hg, MvPowerSeries.X, MvPowerSeries.coeff_add_monomial_mul, one_mul] at hz
    exact hz
  obtain ⟨q, rfl⟩ := hg'
  exact Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.mem_span_singleton.mpr ⟨q, by simpa [mul_assoc] using hg⟩)

private theorem injective_flat_stalkMap {V W : Scheme} (f : V ⟶ W) [Flat f] (x : V) :
    Function.Injective (f.stalkMap x).hom := by
  algebraize [(f.stalkMap x).hom]
  have : Module.FaithfullyFlat (W.presheaf.stalk (f x)) (V.presheaf.stalk x) :=
    @Module.FaithfullyFlat.of_flat_of_isLocalHom _ _ _ _ _ _ _
      (Flat.stalkMap f x) (f.toLRSHom.prop x)
  exact ‹RingHom.FaithfullyFlat _›.injective

variable {𝒳}

private theorem IsSemistable.isReduced_geometric_fibre (h : 𝒳.IsSemistable)
    {κ : Type} [Field κ] [IsAlgClosed κ] (φ : O →+* κ)
    (hφ : RingHom.ker φ = maximalIdeal O) : IsReduced (𝒳.fibre φ).X := by
  let V := (𝒳.fibre φ).X
  have : CompactSpace V := QuasiCompact.compactSpace_of_compactSpace (𝒳.fibre φ).π
  have : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian (𝒳.fibre φ).π
  have reducedAtClosed (x : V) (hx : IsClosed {x}) : _root_.IsReduced (V.presheaf.stalk x) := by
    let R := V.presheaf.stalk x
    let S := AdicCompletion (maximalIdeal R) R
    have hinj : Function.Injective (algebraMap R S) := by
      intro a b hab
      apply AdicCompletion.of_injective (maximalIdeal R) R
      exact hab
    have : _root_.IsReduced S := by
      rcases h κ φ hφ x hx with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
      · exact isReduced_of_injective e.toRingHom e.injective
      · have := isReduced_node κ
        exact isReduced_of_injective e.toRingHom e.injective
    exact isReduced_of_injective (algebraMap R S) hinj
  apply +allowSynthFailures @isReduced_of_isReduced_stalk V
  intro x
  obtain ⟨y, hy, hyc⟩ := IsClosed.exists_closed_singleton (S := closure {x}) isClosed_closure
    ⟨x, subset_closure rfl⟩
  have : _root_.IsReduced (V.presheaf.stalk y) := reducedAtClosed y hyc
  have hxy : x ⤳ y := specializes_iff_mem_closure.mpr hy
  obtain ⟨z, rfl⟩ : x ∈ Set.range (V.fromSpecStalk y) := by
    rwa [Scheme.range_fromSpecStalk]
  exact isReduced_of_injective (V.fromSpecStalk y |>.stalkMap z).hom
    (injective_flat_stalkMap (V.fromSpecStalk y) z)

/-- Every special fibre of a semistable normal model is reduced over any extension of the
residue field. -/
theorem IsSemistable.isReduced_fibre (h : 𝒳.IsSemistable) {κ : Type} [Field κ]
    (φ : O →+* κ) (hφ : RingHom.ker φ = maximalIdeal O) :
    IsReduced (pullback 𝒳.sch.hom (Spec.map (CommRingCat.ofHom φ))) := by
  let L := AlgebraicClosure κ
  let ψ : O →+* L := (algebraMap κ L).comp φ
  have hψ : RingHom.ker ψ = maximalIdeal O := by
    rw [← hφ]
    ext x
    exact map_eq_zero (algebraMap κ L)
  let s : Spec (.of κ) ⟶ Spec (.of O) := Spec.map (CommRingCat.ofHom φ)
  let t : Spec (.of L) ⟶ Spec (.of κ) := Spec.map (CommRingCat.ofHom (algebraMap κ L))
  have ht : t ≫ s = Spec.map (CommRingCat.ofHom ψ) := by
    rw [← Spec.map_comp]
    rfl
  let Y := pullback 𝒳.sch.hom s
  let p : Y ⟶ Spec (.of κ) := pullback.snd 𝒳.sch.hom s
  let e : pullback p t ≅ (𝒳.fibre ψ).X :=
    pullbackLeftPullbackSndIso _ _ _ ≪≫ pullback.congrHom rfl ht
  have : IsReduced (𝒳.fibre ψ).X := h.isReduced_geometric_fibre ψ hψ
  have : IsReduced (pullback p t) := isReduced_of_isOpenImmersion e.hom
  have : Surjective t := by
    refine ⟨fun x ↦ ?_⟩
    exact ⟨closedPoint L, Subsingleton.elim (α := PrimeSpectrum κ) _ _⟩
  have : IsSchemeTheoreticallyDominant t := IsSchemeTheoreticallyDominant.of_isDominant t
  exact IsSchemeTheoreticallyDominant.isReduced (pullback.fst p t)

end Reduced

/-- **At most two components pass through a point of the special fibre of a semistable model**
(for the two branches at a node see Stacks Project, Tag 0C4D). -/
theorem IsSemistable.exists_two_specializes (h : 𝒳.IsSemistable) {y : 𝒳.sch.left}
    (hy : 𝒳.sch.hom.base y = closedPoint O) :
    ∃ q : Fin 2 → 𝒳.sch.left, ∀ ξ, 𝒳.IsComponentPoint ξ → ξ ⤳ y → ∃ i, ξ = q i := by
  let k := ResidueField O
  let κ := AlgebraicClosure k
  let φ : O →+* κ := (algebraMap k κ).comp (algebraMap O k)
  have hφ : RingHom.ker φ = maximalIdeal O := by
    rw [← ker_residue]
    ext x
    exact map_eq_zero (algebraMap k κ)
  let s : Spec (.of k) ⟶ Spec (.of O) := Spec.map (CommRingCat.ofHom (algebraMap O k))
  let t : Spec (.of κ) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k κ))
  have hts : t ≫ s = Spec.map (CommRingCat.ofHom φ) := by
    rw [← Spec.map_comp]
    rfl
  -- the geometric special fibre is flat over the special fibre
  let i := pullback.fst 𝒳.sch.hom s
  let P := pullback (pullback.snd 𝒳.sch.hom s) t
  let c : P ≅ (𝒳.fibre φ).X := pullbackLeftPullbackSndIso _ _ _ ≪≫ pullback.congrHom rfl hts
  let g : (𝒳.fibre φ).X ⟶ pullback 𝒳.sch.hom s := c.inv ≫ pullback.fst _ _
  have ht : Flat t := Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  have hts' : Surjective t := by
    refine ⟨fun x => ?_⟩
    exact ⟨closedPoint κ, Subsingleton.elim (α := PrimeSpectrum k) _ _⟩
  have hg : Flat g := inferInstance
  have hgs : Surjective g := inferInstance
  have hs : IsClosedImmersion s := IsClosedImmersion.spec_of_surjective _ residue_surjective
  have hi : IsClosedImmersion i := inferInstance
  have hloc : IsLocalHom (algebraMap O k) := inferInstanceAs (IsLocalHom (residue O))
  have hrange (x : 𝒳.sch.left) (hx : 𝒳.sch.hom.base x = closedPoint O) : ∃ z, i z = x := by
    have : x ∈ Set.range i := by
      rw [Scheme.Pullback.range_fst]
      exact ⟨closedPoint k, (IsLocalRing.comap_closedPoint (algebraMap O k)).trans hx.symm⟩
    exact this
  -- a closed point of the geometric special fibre over a specialization of `y`
  obtain ⟨z, rfl⟩ := hrange y hy
  obtain ⟨x₀, rfl⟩ := hgs.surj z
  have : CompactSpace (𝒳.fibre φ).X := QuasiCompact.compactSpace_of_compactSpace (𝒳.fibre φ).π
  obtain ⟨x, hx, hxc⟩ := IsClosed.exists_closed_singleton (S := closure {x₀}) isClosed_closure
    ⟨x₀, subset_closure rfl⟩
  have hx₀ : x₀ ⤳ x := specializes_iff_mem_closure.mpr hx
  let R := (𝒳.fibre φ).X.presheaf.stalk x
  have : IsLocallyNoetherian (𝒳.fibre φ).X :=
    LocallyOfFiniteType.isLocallyNoetherian (𝒳.fibre φ).π
  have : IsNoetherianRing R := inferInstance
  let S := AdicCompletion (maximalIdeal R) R
  let j : Spec (.of S) ⟶ (𝒳.fibre φ).X :=
    Spec.map (CommRingCat.ofHom (algebraMap R S)) ≫ (𝒳.fibre φ).X.fromSpecStalk x
  obtain ⟨q, hq⟩ := exists_two_minimal (S := S) (h κ φ hφ x hxc)
  have hj : Flat (j ≫ g) := by
    have : Flat (Spec.map (CommRingCat.ofHom (algebraMap R S))) :=
      Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
    infer_instance
  have hRS : IsLocalHom (algebraMap R S) := by
    refine ⟨fun a ha => ?_⟩
    by_contra hna
    have h1 : AdicCompletion.evalₐ (maximalIdeal R) 1 (algebraMap R S a) = 0 := by
      rw [AlgHom.commutes, Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem, pow_one]
      exact (mem_maximalIdeal a).mpr hna
    have h2 := h1 ▸ ha.map (AdicCompletion.evalₐ (maximalIdeal R) 1)
    have : Nontrivial (R ⧸ maximalIdeal R ^ 1) :=
      Ideal.Quotient.nontrivial_iff.mpr (by rw [pow_one]; exact Ideal.IsPrime.ne_top')
    exact not_isUnit_zero h2
  have hjx : j (closedPoint S) = x := by
    change (𝒳.fibre φ).X.fromSpecStalk x (PrimeSpectrum.comap (algebraMap R S) (closedPoint S)) = x
    rw [IsLocalRing.comap_closedPoint]
    exact Scheme.fromSpecStalk_closedPoint
  refine ⟨fun l => i ((j ≫ g) (q l)), fun ξ hξ hξy => ?_⟩
  obtain ⟨w, rfl⟩ := hrange ξ hξ.1
  have hw : w ⤳ (j ≫ g) (closedPoint S) := by
    have h1 : w ⤳ g x₀ := hi.isClosedEmbedding.isInducing.specializes_iff.mp hξy
    have h2 : (j ≫ g) (closedPoint S) = g x := congrArg g hjx
    rw [h2]
    exact h1.trans (hx₀.map g.continuous)
  obtain ⟨p, -, hp⟩ := Flat.generalizingMap (j ≫ g) hw
  obtain ⟨l, hl⟩ := hq p
  refine ⟨l, (hξ.2 _ ?_ ?_).symm⟩
  · have h1 := congrArg (fun f => f ((j ≫ g) (q l)))
      (pullback.condition (f := 𝒳.sch.hom) (g := s))
    refine h1.trans ?_
    have h2 (a : Spec (.of k)) : s a = closedPoint O := by
      rw [Subsingleton.elim (α := PrimeSpectrum k) a (closedPoint k)]
      exact IsLocalRing.comap_closedPoint (algebraMap O k)
    exact h2 _
  · rw [← hp]
    exact (((PrimeSpectrum.le_iff_specializes _ _).mp hl).map (j ≫ g).continuous).map i.continuous

/-- `y` is the centre on `𝒳` of the valuation ring `w` of the function field: the generic point
`Spec F → 𝒳` extends to a morphism `Spec w → 𝒳` that maps the closed point to `y`. -/
def IsCentre (η : SAV.spec K F ⟶ X.toOver) (w : ValuationSubring F) (y : 𝒳.sch.left) : Prop :=
  ∃ φ : Spec (.of w) ⟶ 𝒳.sch.left,
    Spec.map (CommRingCat.ofHom (algebraMap w F)) ≫ φ = 𝒳.genericPoint η ∧
      φ.base (closedPoint w) = y

end SmoothProjCurve.NormalModel

/-- The valuation of a component of the special fibre restricts to the valuation of the
base. -/
theorem SmoothProjCurve.NormalModel.IsComponentValuation.comap_base_eq {K : Type} [Field K]
    {X : SmoothProjCurve K} {O : ValuationSubring K} {𝒳 : X.NormalModel O} {F : Type} [Field F]
    [Algebra K F] {η : SAV.spec K F ⟶ X.toOver} {v : ValuationSubring F} {ξ : 𝒳.sch.left}
    (h : 𝒳.IsComponentValuation η v ξ) : v.comap (algebraMap K F) = O := by
  obtain ⟨⟨hξ, -⟩, φ, hφ, rfl, -⟩ := h
  obtain ⟨a, ha⟩ := Spec.map_surjective (φ ≫ 𝒳.sch.hom)
  have h := 𝒳.genericPoint_comp_hom η
  rw [← hφ, Category.assoc, ← ha, ← Spec.map_comp] at h
  have hval (x : O) : ((a.hom x : v) : F) = algebraMap K F x :=
    congr(($(Spec.map_injective h)).hom x)
  have hloc : IsLocalHom a.hom := by
    refine (IsLocalRing.local_hom_TFAE a.hom).out 1 5 |>.mpr ?_
    have h1 : (φ ≫ 𝒳.sch.hom).base (closedPoint v) = closedPoint O := hξ
    rw [← ha] at h1
    exact congrArg PrimeSpectrum.asIdeal h1
  apply le_antisymm
  · intro x hx
    by_contra hxO
    have hx0 : x ≠ 0 := by
      rintro rfl
      exact hxO O.zero_mem
    have hy : x⁻¹ ∈ O := (O.mem_or_inv_mem x).resolve_left hxO
    have hu : IsUnit (a.hom ⟨x⁻¹, hy⟩) := by
      refine .of_mul_eq_one ⟨algebraMap K F x, hx⟩ (Subtype.ext ?_)
      change ((a.hom ⟨x⁻¹, hy⟩ : v) : F) * algebraMap K F x = 1
      rw [hval, ← map_mul, inv_mul_cancel₀ hx0, map_one]
    obtain ⟨z, hz⟩ := (hloc.map_nonunit _ hu).exists_right_inv
    have hz' : x⁻¹ * (z : K) = 1 := congrArg Subtype.val hz
    exact hxO ((inv_mul_eq_one₀ hx0).mp hz' ▸ z.2)
  · intro x hx
    change algebraMap K F x ∈ v
    rw [← hval ⟨x, hx⟩]
    exact (a.hom ⟨x, hx⟩).2

namespace Standard

/-- **A sturdy model** over the discrete valuation ring `O` of `K`, with perfect residue field, of
the smooth projective curve over `K` with function field `M` (Pop–Stix, arXiv:1111.1354v1, §5.2,
p. 19, conditions (i) and (ii); Remark 29 (1), after S. Mochizuki, *The profinite Grothendieck
conjecture for closed hyperbolic curves over number fields*, §2). It is a semistable model such
that

* (i) every component of the special fibre has genus at least `2`. This is the genus of the
  residue field of its valuation over the constants of that field, so of the normalization of the
  component;
* (ii) two distinct components meet in at most one point.

A model with (i) is stable. The components are recorded as the finite set `comp` of their
valuations on `M`. -/
structure SturdyModel (K M : Type) [Field K] [Field M] [Algebra K M] (O : ValuationSubring K) where
  /-- The curve. -/
  X : SmoothProjCurve K
  /-- Its generic point. -/
  η : SAV.spec K M ⟶ X.toOver
  flat : Flat η.left
  mono : Mono η.left
  dvr : IsDiscreteValuationRing O
  perfect : PerfectField (ResidueField O)
  /-- The model. -/
  model : X.NormalModel O
  semistable : model.IsSemistable
  sturdy : ∀ (v : ValuationSubring M) (hv : v.comap (algebraMap K M) = O),
    (∃ ξ, model.IsComponentValuation η v ξ) →
      letI := FundamentalInequality.residueAlgebra hv
      2 ≤ genus (algebraicClosure (ResidueField O) (ResidueField v)) (ResidueField v)
  meet : ∀ ξ ξ', model.IsComponentPoint ξ → model.IsComponentPoint ξ' → ξ ≠ ξ' →
    {y | ξ ⤳ y ∧ ξ' ⤳ y}.Subsingleton
  /-- The valuations of the components of the special fibre. -/
  comp : Finset (ValuationSubring M)
  mem_comp : ∀ v, v ∈ comp ↔ ∃ ξ, model.IsComponentValuation η v ξ

namespace SturdyModel

variable {K M : Type} [Field K] [Field M] [Algebra K M] {O : ValuationSubring K}
  (𝒳 : SturdyModel K M O)

/-- The component valuations restrict to the valuation of the base. -/
theorem comap_eq {v : ValuationSubring M} (hv : v ∈ 𝒳.comp) : v.comap (algebraMap K M) = O :=
  have ⟨_, h⟩ := (𝒳.mem_comp v).mp hv
  h.comap_base_eq

/-- The component with valuation `v` passes through the centre of the valuation ring `w` on the
model. -/
def PassesThrough (w v : ValuationSubring M) : Prop :=
  ∃ ξ y, 𝒳.model.IsComponentValuation 𝒳.η v ξ ∧ 𝒳.model.IsCentre 𝒳.η w y ∧ ξ ⤳ y

/-- The components (by their valuations) through the centre of the valuation ring `w` on the
model. -/
def through (w : ValuationSubring M) : Finset (ValuationSubring M) :=
  @Finset.filter _ (𝒳.PassesThrough w) (Classical.decPred _) 𝒳.comp

theorem through_subset (w : ValuationSubring M) : 𝒳.through w ⊆ 𝒳.comp :=
  @Finset.filter_subset _ _ (Classical.decPred _) _

theorem mem_through {w v : ValuationSubring M} :
    v ∈ 𝒳.through w ↔ v ∈ 𝒳.comp ∧ 𝒳.PassesThrough w v :=
  @Finset.mem_filter _ _ (Classical.decPred _) _ _

/-- **Automorphisms permute the components.** Let `σ` be an automorphism of the function field
that maps the constants to themselves by `τ` and preserves the valuation ring `O`. Then `σ` maps
the valuations of the components of the sturdy model to each other.

This is the action of §5.2 of Pop–Stix, arXiv:1111.1354v1 (Lemma 32, p. 20: "the uniqueness of the
stable model induces an action"). For the uniqueness see P. Deligne and D. Mumford, *The
irreducibility of the space of curves of given genus*, Publ. Math. IHÉS 36 (1969), Lemma 1.12, and
Stacks Project, Tag 0E97. Only the following part of it is needed, and proved here: a valuation ring
over `O` whose residue field has nonzero genus is the valuation of a component of every semistable
model (`NormalModel.exists_isComponentValuation_of_genus_ne_zero`). Now `σ` and `τ` induce an
isomorphism of the residue field of the preimage of `v` under `σ` with that of `v`, compatible with
the constants, and the genus of the latter is at least `2`. -/
theorem comap_mem_comp [CharZero K] (σ : M ≃+* M) (τ : K ≃+* K)
    (hτ : ∀ a, σ (algebraMap K M a) = algebraMap K M (τ a)) (hO : ∀ a, τ a ∈ O ↔ a ∈ O)
    {v : ValuationSubring M} (hv : v ∈ 𝒳.comp) : v.comap (σ : M →+* M) ∈ 𝒳.comp := by
  have := 𝒳.dvr
  have := 𝒳.perfect
  have hη := And.intro 𝒳.flat 𝒳.mono
  have hvO := 𝒳.comap_eq hv
  obtain ⟨ξ, hξ⟩ := (𝒳.mem_comp v).mp hv
  have hv' : (v.comap (σ : M →+* M)).comap (algebraMap K M) = O := by
    ext a
    rw [← hO a]
    change σ (algebraMap K M a) ∈ v ↔ _
    rw [hτ, ← ValuationSubring.mem_comap, hvO]
  -- `σ` and `τ` induce an isomorphism of the pairs of residue fields
  let s : v.comap (σ : M →+* M) ≃+* v :=
    { toFun := fun x => ⟨σ x, x.2⟩
      invFun := fun x => ⟨σ.symm x, by
        change σ (σ.symm x) ∈ v
        rw [σ.apply_symm_apply]
        exact x.2⟩
      left_inv := fun x => Subtype.ext (σ.symm_apply_apply _)
      right_inv := fun x => Subtype.ext (σ.apply_symm_apply _)
      map_mul' := fun _ _ => Subtype.ext (map_mul σ _ _)
      map_add' := fun _ _ => Subtype.ext (map_add σ _ _) }
  let t : O ≃+* O :=
    { toFun := fun x => ⟨τ x, (hO x).mpr x.2⟩
      invFun := fun x => ⟨τ.symm x, (hO _).mp (by rw [τ.apply_symm_apply]; exact x.2)⟩
      left_inv := fun x => Subtype.ext (τ.symm_apply_apply _)
      right_inv := fun x => Subtype.ext (τ.apply_symm_apply _)
      map_mul' := fun _ _ => Subtype.ext (map_mul τ _ _)
      map_add' := fun _ _ => Subtype.ext (map_add τ _ _) }
  let := FundamentalInequality.residueAlgebra hvO
  refine (𝒳.mem_comp _).mpr (𝒳.model.exists_isComponentValuation_of_genus_ne_zero 𝒳.semistable
    𝒳.η hη hv' (𝒳.model.isFunctionField_residueField 𝒳.η hη hvO hξ) ?_
    (ResidueField.mapEquiv t) (ResidueField.mapEquiv s).symm fun c => ?_)
  · have h : 2 ≤ genus (algebraicClosure (ResidueField O) (ResidueField v)) (ResidueField v) :=
      𝒳.sturdy v hvO ⟨ξ, hξ⟩
    rw [genus_eq_tauCeti] at h
    omega
  · obtain ⟨o, rfl⟩ := residue_surjective c
    rw [RingEquiv.symm_apply_eq, FundamentalInequality.residueAlgebra_algebraMap_residue hv']
    refine (FundamentalInequality.residueAlgebra_algebraMap_residue hvO (t o)).trans ?_
    exact congrArg (residue v) (Subtype.ext (hτ o).symm)

/-- A valuation ring has at most one centre, as the model is separated. -/
theorem isCentre_unique {w : ValuationSubring M} {y y' : 𝒳.model.sch.left}
    (h : 𝒳.model.IsCentre 𝒳.η w y) (h' : 𝒳.model.IsCentre 𝒳.η w y') : y = y' := by
  obtain ⟨φ, hφ, rfl⟩ := h
  obtain ⟨φ', hφ', rfl⟩ := h'
  have hd : IsDominant (Spec.map (CommRingCat.ofHom (algebraMap w M))) :=
    ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical (algebraMap w M)).mpr
      (((RingHom.injective_iff_ker_eq_bot (algebraMap w M)).mp Subtype.val_injective).trans_le
        bot_le)⟩
  have hO : φ ≫ 𝒳.model.sch.hom = φ' ≫ 𝒳.model.sch.hom := by
    obtain ⟨a, ha⟩ := Spec.map_surjective (φ ≫ 𝒳.model.sch.hom)
    obtain ⟨a', ha'⟩ := Spec.map_surjective (φ' ≫ 𝒳.model.sch.hom)
    have h := congrArg (· ≫ 𝒳.model.sch.hom) (hφ.trans hφ'.symm)
    simp only [Category.assoc] at h
    rw [← ha, ← ha', ← Spec.map_comp, ← Spec.map_comp] at h
    rw [← ha, ← ha']
    congr 1
    ext x
    exact congr(($(Spec.map_injective h)).hom x)
  rw [ext_of_isDominant_of_isSeparated 𝒳.model.sch.hom hO
    (Spec.map (CommRingCat.ofHom (algebraMap w M))) (hφ.trans hφ'.symm)]

/-- **At most two components pass through a point of a semistable model** (Pop–Stix,
arXiv:1111.1354v1, §5.2, p. 19: a point on two components is a node; for the two branches at a
node see Stacks Project, Tag 0C4D). A valuation ring has at most one centre `y`, since the model is
separated. If `y` lies on the special fibre, choose a geometric point over it. The geometric
special fibre is flat over the special fibre, so each component through `y` lies below a component
through that point. The completed local ring there, `κ⟦t⟧` or `κ⟦x, y⟧ / (x y)`, is faithfully
flat over the local ring and has at most two minimal primes. -/
theorem card_through_le_two (w : ValuationSubring M) : (𝒳.through w).card ≤ 2 := by
  have := 𝒳.dvr
  by_contra hcard
  obtain ⟨v₁, h₁, v₂, h₂, v₃, h₃, h₁₂, h₁₃, h₂₃⟩ := Finset.two_lt_card.mp (not_le.mp hcard)
  obtain ⟨hc₁, ξ₁, y, hv₁, hy, hξ₁⟩ := 𝒳.mem_through.mp h₁
  obtain ⟨-, ξ₂, y₂, hv₂, hy₂, hξ₂⟩ := 𝒳.mem_through.mp h₂
  obtain ⟨-, ξ₃, y₃, hv₃, hy₃, hξ₃⟩ := 𝒳.mem_through.mp h₃
  obtain rfl := 𝒳.isCentre_unique hy hy₂
  obtain rfl := 𝒳.isCentre_unique hy hy₃
  have hys : 𝒳.model.sch.hom.base y = closedPoint O := by
    have h := hξ₁.map 𝒳.model.sch.hom.continuous
    rw [show 𝒳.model.sch.hom ξ₁ = closedPoint O from hv₁.1.1] at h
    exact ((isClosed_singleton_closedPoint O).stableUnderSpecialization h rfl)
  obtain ⟨q, hq⟩ := 𝒳.semistable.exists_two_specializes _ hys
  obtain ⟨i₁, hi₁⟩ := hq ξ₁ hv₁.1 hξ₁
  obtain ⟨i₂, hi₂⟩ := hq ξ₂ hv₂.1 hξ₂
  obtain ⟨i₃, hi₃⟩ := hq ξ₃ hv₃.1 hξ₃
  have key {v v' : ValuationSubring M} {ξ : 𝒳.model.sch.left}
      (h : 𝒳.model.IsComponentValuation 𝒳.η v ξ) (h' : 𝒳.model.IsComponentValuation 𝒳.η v' ξ) :
      v = v' := by
    obtain ⟨-, l, hl, hlξ, -⟩ := h
    exact h'.eq_of_center _ l hl hlξ
  have : i₁ = i₂ ∨ i₁ = i₃ ∨ i₂ = i₃ := by omega
  rcases this with rfl | rfl | rfl
  · exact h₁₂ (key hv₁ (hi₁.trans hi₂.symm ▸ hv₂))
  · exact h₁₃ (key hv₁ (hi₁.trans hi₃.symm ▸ hv₃))
  · exact h₂₃ (key hv₂ (hi₂.trans hi₃.symm ▸ hv₃))

/-- **The invariant valuation at a node.** Let `v ≠ v'` be components of a sturdy model that meet
in the centre of some valuation ring `w`. There is a valuation ring `R` of the function field over
`O` that is preserved by every automorphism preserving the constants, `O` and the pair `{v, v'}`.

This is the use of Lemmas 32 and 33 in Pop–Stix, arXiv:1111.1354v1, §5.2, p. 20, in the form of
valuations. An automorphism as in the statement permutes the components (`comap_mem_comp`) and fixes
the unique common point `y` of the two components (condition (ii)). By Zariski's main theorem it
preserves the local ring `A` at `y`. Let `ϖ` be a uniformizer of `O`. By descent from the completed
local ring of the geometric special fibre, the two components are given in `A` by prime ideals
`(ϖ, y)` and `(ϖ, x)`, with intersection `(ϖ)` and sum the maximal ideal. If `x` and `y` are chosen
with `x y = ϖ ^ e u` for a unit `u`, then `R` is the valuation ring with
`val x = val y = e / 2 * val ϖ`. It is characterized by `A` and the pair of prime ideals, so every
automorphism that fixes `y` preserves it, even if it exchanges the two components. On the fibre over
`y` of the minimal resolution, a chain of projective lines, it is the valuation of the middle
component, or that of the blowup of the middle node. See `NodeMiddle.IsNode.exists_invariant` and
`NormalModel.exists_invariant_valuation_of_node`. -/
theorem exists_invariant_valuation [CharZero K] {v v' w : ValuationSubring M} (hne : v ≠ v')
    (hv : v ∈ 𝒳.through w) (hv' : v' ∈ 𝒳.through w) :
    ∃ R : ValuationSubring M, R.comap (algebraMap K M) = O ∧
      ∀ (σ : M ≃+* M) (τ : K ≃+* K), (∀ a, σ (algebraMap K M a) = algebraMap K M (τ a)) →
        (∀ a, τ a ∈ O ↔ a ∈ O) →
        (∀ u, u = v ∨ u = v' → u.comap (σ : M →+* M) = v ∨ u.comap (σ : M →+* M) = v') →
        R.comap (σ : M →+* M) = R := by
  have := 𝒳.dvr
  obtain ⟨hc, ξ, y, hξ, ⟨l, hl, rfl⟩, hξy⟩ := 𝒳.mem_through.mp hv
  obtain ⟨hc', ξ', y', hξ', hy', hξy'⟩ := 𝒳.mem_through.mp hv'
  obtain rfl := 𝒳.isCentre_unique ⟨l, hl, rfl⟩ hy'
  have hξξ : ξ ≠ ξ' := by
    rintro rfl
    obtain ⟨-, φ, hφ, hφξ, -⟩ := hξ
    exact hne (hξ'.eq_of_center _ φ hφ hφξ)
  obtain ⟨R, hR, hinv⟩ := 𝒳.model.exists_invariant_valuation_of_node 𝒳.semistable 𝒳.η
    ⟨𝒳.flat, 𝒳.mono⟩ hne hξ hξ' (𝒳.comap_eq hc) (𝒳.comap_eq hc') l hl hξy hξy'
    fun z hz hz' => 𝒳.meet ξ ξ' hξ.1 hξ'.1 hξξ ⟨hz, hz'⟩ ⟨hξy, hξy'⟩
  refine ⟨R, hR, fun σ τ hτ hO hσ => hinv σ τ hτ hO ?_ ?_ hσ⟩
  · intro u hu
    exact (𝒳.mem_comp _).mp (𝒳.comap_mem_comp σ τ hτ hO ((𝒳.mem_comp u).mpr hu))
  · intro u hu
    refine (𝒳.mem_comp _).mp (𝒳.comap_mem_comp σ.symm τ.symm (fun a => ?_) (fun a => ?_)
      ((𝒳.mem_comp u).mpr hu))
    · rw [RingEquiv.symm_apply_eq, hτ, τ.apply_symm_apply]
    · rw [← hO, τ.apply_symm_apply]

end SturdyModel

end Standard

end SectionConjecture

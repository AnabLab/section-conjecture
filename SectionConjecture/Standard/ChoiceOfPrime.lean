import SectionConjecture.AbelianVarieties.GoodReduction
import SectionConjecture.AbelianVarieties.GoodReductionUnique
import SectionConjecture.Foundations.AbelJacobiSystem
import SectionConjecture.Foundations.AbVarBridge
import SectionConjecture.Foundations.CurveJacobian
import SectionConjecture.Curves.Places
import SectionConjecture.Standard.ConnectedEtale
import SectionConjecture.Standard.CoverInvariants
import SectionConjecture.Standard.CurveGoodReduction
import SectionConjecture.Standard.FrobeniusTorsion
import SectionConjecture.Standard.GoodModelSpecialFibre
import SectionConjecture.Standard.JacobianUnique
import SectionConjecture.Standard.ModelMorphism
import SectionConjecture.Standard.SplitDensity
import SectionConjecture.Standard.SplitPlace
import SectionConjecture.Standard.TorsionField
import Mathlib.NumberTheory.PrimeCounting
import TauCeti.Algebra.Module.Torsion.Basic

/-!
# The choice of `p` in §5

Work item B10 of the Theorem 5.1 list (#557, #592). Section 5 of the draft (`splitglobal.tex`
l.21–28) fixes a prime `p` with these properties:
* `p > 2g`, `p ∉ S₀` and `p` splits completely in `K`;
* `X` has good reduction and the Jacobian has positive `p`-rank in reduction at every `v ∣ p`.

"Such primes contain a set of positive density" (l.29). The finite set `S₀` of residue
characteristics does not change densities, so `IsGoodPrime` leaves it out, and
`exists_isGoodPrime_gt` gives such primes outside any finite set.

The places over `p` are indexed by the embeddings `σ : K →+* ℂ_p`, as in `PartI/Defect.lean`, with
valuation subrings `placeSubring p σ`. The prime `p` splits completely in `K` exactly when every
such embedding lands in `ℚ_p`. Indeed the closure of `σ(K)` is the completion `K_v`, and `K_v = ℚ_p`
means `e_v = f_v = 1`.

The conditions are stated in the form of the hypotheses `hpg`, `hsplit`, `hgood` and `hrank` of
Theorem 5.1 (`metrotower`, #594). Good reduction and the `p`-rank of the reduction do not depend
on the model of `F` or on the Jacobian, so `IsGoodPrime` asks for them for every model `X`
(given by its generic point, as in `CoverTower`) and every coherent Abel–Jacobi system of `X`.
-/

open AlgebraicGeometry CategoryTheory Filter Topology
open scoped MonObj CategoryTheory.Obj

namespace SectionConjecture.Standard

/-- **The conditions on `p` in §5** (`splitglobal.tex` l.24–28), apart from `p ∉ S₀`:
* `p > 2g`;
* `p` splits completely in `K`, that is, every embedding `K → ℂ_p` lands in `ℚ_p`;
* at the place of every such embedding, the curve has good reduction and its Jacobian has
  positive `p`-rank in reduction.

The last condition is asked of every model `X` of `F`, given by its generic point
`Spec F → X`, and every coherent Abel–Jacobi system `𝒥X` of `X`, with Jacobian `𝒥X.J`. -/
def IsGoodPrime (K F : Type) [Field K] [Field F] [Algebra K F] (p : ℕ) [Fact p.Prime] : Prop :=
  2 * genus K F < p ∧
    (∀ σ : K →+* ℂ_[p], Set.range σ ⊆ Set.range (algebraMap ℚ_[p] ℂ_[p])) ∧
    ∀ (X : SmoothProjCurve K) (ηX : SAV.spec K F ⟶ X.toOver), Flat ηX.left → Mono ηX.left →
      ∀ (𝒥X : X.AbelJacobiSystem) (σ : K →+* ℂ_[p]),
        X.HasGoodReduction (placeSubring p σ) ∧
          0 < (ofTC 𝒥X.J).reductionPRank (placeSubring p σ) p

/-! ### Independence of the model and of the Jacobian -/

/-- Two models of a curve function field `F` are isomorphic: the identity of `F` extends to
morphisms of models both ways (`exists_unique_model_hom`), and their composites are identities
by uniqueness. -/
theorem _root_.SectionConjecture.SmoothProjCurve.nonempty_iso_of_models {K F : Type} [Field K]
    [Field F] [Algebra K F] (X X' : SmoothProjCurve K) (g : SAV.spec K F ⟶ X.toOver)
    (hg : Flat g.left ∧ Mono g.left)
    (g' : SAV.spec K F ⟶ X'.toOver) (hg' : Flat g'.left ∧ Mono g'.left) :
    Nonempty (X.toOver ≅ X'.toOver) := by
  obtain ⟨m, hm, -⟩ := exists_unique_model_hom X X' g hg g' hg' (AlgHom.id K F)
  obtain ⟨m', hm', -⟩ := exists_unique_model_hom X' X g' hg' g hg (AlgHom.id K F)
  obtain ⟨u, -, hu⟩ := exists_unique_model_hom X X g hg g hg (AlgHom.id K F)
  obtain ⟨u', -, hu'⟩ := exists_unique_model_hom X' X' g' hg' g' hg' (AlgHom.id K F)
  rw [SAV.specMap_id, Category.id_comp] at hm hm'
  refine ⟨⟨m, m', ?_, ?_⟩⟩
  · refine (hu _ ?_).trans (hu _ ?_).symm
    · change g ≫ m ≫ m' = _
      rw [← Category.assoc, hm, hm', SAV.specMap_id, Category.id_comp]
    · change g ≫ 𝟙 _ = _
      rw [SAV.specMap_id, Category.id_comp, Category.comp_id]
  · refine (hu' _ ?_).trans (hu' _ ?_).symm
    · change g' ≫ m' ≫ m = _
      rw [← Category.assoc, hm', hm, SAV.specMap_id, Category.id_comp]
    · change g' ≫ 𝟙 _ = _
      rw [SAV.specMap_id, Category.id_comp, Category.comp_id]

/-- Good reduction of a curve only depends on the curve up to isomorphism. -/
theorem _root_.SectionConjecture.SmoothProjCurve.HasGoodReduction.of_iso {k : Type} [Field k]
    {O : ValuationSubring k} {X X' : SmoothProjCurve k} (e : X.toOver ≅ X'.toOver)
    (h : X.HasGoodReduction O) :
    X'.HasGoodReduction O := by
  obtain ⟨𝒢⟩ := h
  exact ⟨{ sch := 𝒢.sch, generic := 𝒢.generic ≪≫ e }⟩

/-- A good model of `J` is a good model of `J'`, through an isomorphism `J ≅ J'`. -/
noncomputable def _root_.SAV.AbVar.GoodModel.ofTCIso {k : Type} [Field k] {O : ValuationSubring k}
    {J J' : TauCeti.AlgebraicGeometry.AbelianVariety k} (𝒜 : (ofTC J).GoodModel O) (φ : J ≅ J') :
    (ofTC J').GoodModel O where
  sch := 𝒜.sch
  generic := 𝒜.generic ≪≫ TauCeti.AlgebraicGeometry.AbelianVariety.Hom.toOverFunctor.mapIso φ
  isMonHom_generic := by
    let g : (ofTC J).sch ⟶ (ofTC J').sch :=
      TauCeti.AlgebraicGeometry.AbelianVariety.Hom.toOverHom φ.hom
    have : IsMonHom g :=
      (inferInstance : IsMonHom (TauCeti.AlgebraicGeometry.AbelianVariety.Hom.toOverHom φ.hom))
    change IsMonHom (𝒜.generic.hom ≫ g)
    infer_instance

/-! ### The steps of the draft's argument -/

variable {K F : Type} [Field K] [NumberField K] [Field F] [Algebra K F]

/-- **The auxiliary field `M`** (`splitglobal.tex` l.29–32): for an abelian variety `A/K` and a
prime `l`, there is a finite Galois extension `M/ℚ` containing `K` such that, at every prime
`p ≠ l` splitting completely in `M`, the reduction of `A` at each place of `K` over `p` has all
its `l`-torsion rational over the residue field `𝔽_p`.

Take for `M` the Galois closure over `ℚ` of the field `K(A[l])` of definition of the
`l`-torsion. If `p` splits completely in `M`, every embedding `σ : K → ℂ_p` extends to
`M → ℚ_p`, so `A[l] = A[l](ℚ_p)` has `l^{2g}` points (D. Mumford, *Abelian Varieties*, §4,
Application 2). For a good model `𝒜` over the place of `σ`, `𝒜[l]` is finite étale since `l` is
invertible, so its points over `ℚ_p`, over `ℤ_p` and over `𝔽_p` correspond (properness and
Hensel's lemma): J.-P. Serre and J. Tate, *Good reduction of abelian varieties*, Ann. of Math.
88 (1968), §1, Lemma 2. -/
theorem exists_torsionField (A : SAV.AbVar K) (l : ℕ) [Fact l.Prime] :
    ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : IsGalois ℚ M) (_ : Algebra K M),
      ∀ p : ℕ, p ≠ l → ∀ hp : p.Prime, haveI := Fact.mk hp;
        (∀ τ : M →+* ℂ_[p], Set.range τ ⊆ Set.range (algebraMap ℚ_[p] ℂ_[p])) →
          ∀ (σ : K →+* ℂ_[p]) (𝒜 : A.GoodModel (placeSubring p σ)),
            Nat.card (TauCeti.TateModuleLevel l
              (𝒜.PointOf (IsLocalRing.residue (placeSubring p σ))) 1) = l ^ (2 * A.dimNat) := by
  obtain ⟨M, _, _, _, _, _, hM⟩ := TorsionField.exists_galois_le_card A l
  refine ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  intro p hpl hp
  have := Fact.mk hp
  intro hsplit σ 𝒜
  let : Algebra K ℂ_[p] := σ.toAlgebra
  let τ : M →ₐ[K] ℂ_[p] := IsAlgClosed.lift
  have hτ : τ.toRingHom.comp (algebraMap K M) = σ := RingHom.ext τ.commutes
  obtain ⟨_, hle⟩ := TorsionField.card_tateModuleLevel_le (Classical.arbitrary (K →+* ℂ)) 𝒜 l
  exact le_antisymm hle
    (hM.trans (TorsionField.card_le_card_tateModuleLevel _ hτ (hsplit τ) l hpl 𝒜))

/-- **Positive `p`-rank from rational `l`-torsion** (`splitglobal.tex` l.32–40). Let `𝒜` be a
good model of an abelian variety `A` of dimension `g` over a valuation ring with residue field
`𝔽_p`, and `l ≠ p` a prime with `l ∤ 2g`. If `p > 4g²` and the special fibre has all its
`l^{2g}` points of order `l` rational over `𝔽_p`, then its `p`-rank is positive.

The draft's argument: Frobenius `π` acts trivially on `𝒜₀[l]`, so its characteristic polynomial
on `T_l 𝒜₀` is `(x - 1)^{2g}` modulo `l` and its trace `a` is `2g` modulo `l`, hence nonzero.
By the Weil bound `|a| ≤ 2g √p < p`, so `p ∤ a`. A root survives reduction modulo a prime
above `p` and has finite multiplicative order there. The Frobenius determinant formula then
makes the point count over a finite extension divisible by `p`. A point of order `p` over
that extension gives positive `p`-rank. -/
theorem pos_pRank_of_card_torsion {k : Type} [Field k] {A : SAV.AbVar k}
    {O : ValuationSubring k} (𝒜 : A.GoodModel O) {p l : ℕ} [Fact p.Prime] [Fact l.Prime]
    (hO : Nat.card (IsLocalRing.ResidueField O) = p) (hlp : l ≠ p) (hl : ¬ l ∣ 2 * A.dimNat)
    (hp : 4 * A.dimNat ^ 2 < p)
    (htors : Nat.card (TauCeti.TateModuleLevel l (𝒜.PointOf (IsLocalRing.residue O)) 1) =
      l ^ (2 * A.dimNat)) :
    0 < 𝒜.pRank p := by
  have : Finite (IsLocalRing.ResidueField O) :=
    Nat.finite_of_card_ne_zero (hO ▸ (Fact.out : p.Prime).ne_zero)
  obtain ⟨G, hG, hdim, hpts⟩ := exists_specialFibre 𝒜
  obtain ⟨e⟩ := hpts (RingHom.id _)
  have hcard : Nat.card (TauCeti.TateModuleLevel l G.ratPt 1) = l ^ (2 * A.dimNat) :=
    (Nat.card_congr (e.torsionByCongr ((l ^ 1 : ℕ) : ℤ)).toEquiv).trans htors
  obtain ⟨L, _, _, i, hfin, hdvd⟩ := exists_dvd_card_of_card_torsion hG hdim hO hlp hl hp hcard
  obtain ⟨e'⟩ := hpts i
  rw [Nat.card_congr e'.toEquiv] at hfin hdvd
  exact pos_pRank_of_dvd_card_pointOf 𝒜 i hfin hdvd

/-- A set of primes of positive natural density, enlarged outside a finite set, has positive
lower density. -/
theorem exists_pos_mul_primeCounting_le {P Q : ℕ → Prop} (S : Finset ℕ)
    (hPQ : ∀ p, p ∉ S → P p → Q p) {δ : ℝ} (hδ : 0 < δ)
    (hP : Tendsto (fun N : ℕ ↦ ({p : ℕ | p ≤ N ∧ P p}.ncard : ℝ) / Nat.primeCounting N) atTop
      (𝓝 δ)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N in atTop, c * Nat.primeCounting N ≤ {p : ℕ | p ≤ N ∧ Q p}.ncard := by
  have hπ : Tendsto (fun N : ℕ ↦ (Nat.primeCounting N : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp Nat.tendsto_primeCounting
  refine ⟨δ / 2, by positivity, ?_⟩
  filter_upwards [hP.eventually (lt_mem_nhds (show 3 * δ / 4 < δ by linarith)),
    hπ.eventually_gt_atTop 0, hπ.eventually_ge_atTop (4 * S.card / δ)] with N hN hpos hbig
  rw [lt_div_iff₀ hpos] at hN
  have hsub : {p : ℕ | p ≤ N ∧ P p} ⊆ {p : ℕ | p ≤ N ∧ Q p} ∪ ↑S := by
    rintro p ⟨hpN, hp⟩
    by_cases hpS : p ∈ S
    · exact Or.inr hpS
    · exact Or.inl ⟨hpN, hPQ p hpS hp⟩
  have hfin : {p : ℕ | p ≤ N ∧ Q p}.Finite := (Set.finite_Iic N).subset fun p hp ↦ hp.1
  have hcard := (Set.ncard_le_ncard hsub (hfin.union S.finite_toSet)).trans
    (Set.ncard_union_le _ _)
  rw [Set.ncard_coe_finset] at hcard
  have hcard' : ({p : ℕ | p ≤ N ∧ P p}.ncard : ℝ) ≤ {p : ℕ | p ≤ N ∧ Q p}.ncard + S.card := by
    exact_mod_cast hcard
  rw [div_le_iff₀ hδ] at hbig
  nlinarith

/-- **The primes of §5 have positive lower density** (`splitglobal.tex` l.24–41). Among the
primes up to `N`, a proportion bounded below by a positive constant satisfies `IsGoodPrime`.

The draft's argument: choose an auxiliary prime `l ∤ 2g`, and let `M/ℚ` be a finite Galois
extension containing `K` and the field of definition of `J_X[l]`. By the Chebotarev density
theorem in its natural-density form (J.-P. Serre, *Abelian `l`-adic representations and elliptic
curves*, Ch. I, §2.2), the primes splitting completely in `M` have density `1 / [M : ℚ]`. Up to
finitely many exceptions, such a `p` is larger than `4g²`, `X` has good reduction at every
`v ∣ p`, and `K_v = ℚ_p`. Frobenius at `v` acts trivially on `J_X[l]`, so its trace `a_v` is `2g`
modulo `l`, hence nonzero. The Weil bound `|a_v| ≤ 2g √p < p` makes `a_v` nonzero modulo `p`. If
the `p`-rank were zero, every root of the characteristic polynomial of Frobenius would have
positive `p`-adic valuation, and `a_v` would be divisible by `p`.

Here: `tendsto_ncard_splitCompletely_div_primeCounting` (Chebotarev), `exists_torsionField`
(the field `M`), `pos_pRank_of_card_torsion` (the trace argument) and
`SmoothProjCurve.exists_finset_hasGoodReduction_placeSubring` (good reduction outside a finite
set), for the model `hF.model` and its Jacobian. The conditions pass to every model and every
Jacobian through `SmoothProjCurve.nonempty_iso_of_models` and `nonempty_iso_jacobianData`. -/
theorem exists_pos_lowerDensity_isGoodPrime (hF : IsCurveFunctionField K F)
    (hg : 2 ≤ genus K F) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N in atTop,
      c * Nat.primeCounting N ≤
        {p : ℕ | p ≤ N ∧ ∃ hp : p.Prime, haveI := Fact.mk hp; IsGoodPrime K F p}.ncard := by
  classical
  have hdim : hF.jacobian.dimNat = genus K F := dimNat_jacobian_eq_genus_of_isCurveFunctionField hF
  obtain ⟨l, hl2, hl⟩ := Nat.exists_infinite_primes (2 * genus K F + 1)
  have := Fact.mk hl
  obtain ⟨M, _, _, _, _, hM⟩ := exists_torsionField hF.jacobian l
  obtain ⟨S₀, hS₀⟩ := hF.model.exists_finset_hasGoodReduction_placeSubring
  refine exists_pos_mul_primeCounting_le (S₀ ∪ Finset.range (4 * genus K F ^ 2 + l + 1))
    (fun p hpS hP ↦ ?_) (one_div_pos.mpr (Nat.cast_pos.mpr Module.finrank_pos))
    (tendsto_ncard_splitCompletely_div_primeCounting M)
  obtain ⟨hp, hsplitM⟩ := hP
  refine ⟨hp, ?_⟩
  have := Fact.mk hp
  simp only [Finset.mem_union, Finset.mem_range, not_or, not_lt] at hpS
  obtain ⟨hpS₀, hpbig⟩ := hpS
  have hsplitK : ∀ σ : K →+* ℂ_[p], Set.range σ ⊆ Set.range (algebraMap ℚ_[p] ℂ_[p]) := by
    intro σ
    let : Algebra K ℂ_[p] := σ.toAlgebra
    let τ : M →ₐ[K] ℂ_[p] := IsAlgClosed.lift
    rintro _ ⟨x, rfl⟩
    have hτ : τ (algebraMap K M x) = σ x := τ.commutes x
    rw [← hτ]
    exact hsplitM τ.toRingHom ⟨_, rfl⟩
  refine ⟨by omega, hsplitK, fun X ηX hflat hmono 𝒥X σ ↦ ?_⟩
  have := isDiscreteValuationRing_placeSubring (hsplitK σ)
  obtain ⟨e⟩ := SmoothProjCurve.nonempty_iso_of_models hF.model X hF.toModel
    ⟨hF.flat_toModel, hF.mono_toModel⟩ ηX ⟨hflat, hmono⟩
  have hX₀ := hS₀ p hpS₀ hp σ
  refine ⟨hX₀.of_iso e, ?_⟩
  obtain ⟨𝒜⟩ := hX₀.jacobian
  obtain ⟨φ⟩ := nonempty_iso_jacobianData e hF.model.jacobianData 𝒥X.toJacobianData
  have hpos : 0 < 𝒜.pRank p := by
    refine pos_pRank_of_card_torsion (A := hF.jacobian) (l := l) 𝒜
      (natCard_residueField_placeSubring (hsplitK σ)) (by omega) ?_ (by rw [hdim]; omega)
      (hM p (by omega) hp hsplitM σ 𝒜)
    rw [hdim]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  rw [SAV.AbVar.GoodModel.reductionPRank_eq
    (SAV.AbVar.GoodModel.ofTCIso (J := hF.model.jacobianData.J) 𝒜 φ) p]
  exact hpos

/-- **Choosing `p` outside a finite set** (`splitglobal.tex` l.24–29): there are primes satisfying
`IsGoodPrime` beyond any bound, so outside any finite set `S₀`. -/
theorem exists_isGoodPrime_gt (hF : IsCurveFunctionField K F) (hg : 2 ≤ genus K F) (N : ℕ) :
    ∃ p, N < p ∧ ∃ hp : p.Prime, haveI := Fact.mk hp; IsGoodPrime K F p := by
  obtain ⟨c, hc, hden⟩ := exists_pos_lowerDensity_isGoodPrime hF hg
  by_contra hcon
  have hgrow : Tendsto (fun M : ℕ ↦ c * (Nat.primeCounting M : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp Nat.tendsto_primeCounting).const_mul_atTop hc
  obtain ⟨M, hM, hbig⟩ := (hden.and (hgrow.eventually_gt_atTop ((N : ℝ) + 1))).exists
  have hsub : {p : ℕ | p ≤ M ∧ ∃ hp : p.Prime, haveI := Fact.mk hp; IsGoodPrime K F p} ⊆
      ↑(Finset.range (N + 1)) := fun p hp ↦ by
    by_contra hpN
    simp only [Finset.coe_range, Set.mem_Iio, not_lt] at hpN
    exact hcon ⟨p, by omega, hp.2⟩
  have hcard := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset, Finset.card_range] at hcard
  have : ((({p : ℕ | p ≤ M ∧ ∃ hp : p.Prime, haveI := Fact.mk hp; IsGoodPrime K F p}.ncard : ℕ) :
      ℝ)) ≤ N + 1 := by exact_mod_cast hcard
  linarith

end SectionConjecture.Standard

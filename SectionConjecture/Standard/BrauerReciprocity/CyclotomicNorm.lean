import OAI.NumberTheory.Transcendence.Proofs.PeriodComparisonEstimates
import OAI.NumberTheory.Transcendence.Arith.CFT.BaseChange
import OAI.NumberTheory.Transcendence.Arith.CFT.Twisting
import OAI.NumberTheory.Transcendence.Arith.Cyclo.Auxiliary
import Mathlib.Topology.Instances.AddCircle.Defs
import TauCeti.Algebra.AddCircle

/-!
# Local norms from cyclotomic fields

The class field theory of openai/math over `ℚ`, applied to a character `φ` of `(ℤ/N)ˣ`: the
Galois character `φ ∘ modCyc N` matches the idèle character of `φ` at level `N`. At a prime `p`
this determines the elements of `ℚ_[p]` that are norms from the completion of the cyclic field cut
out by `φ`, also if `p` divides `N` (`exists_norm_of_character`).

The inputs from openai/math are `CFT.Reciprocity.assembled`, `CFT.NormBound.assembled` and
`CFT.Match.trivial_norm`.
-/

noncomputable section

namespace SectionConjecture.Standard.BrauerRat.LocalInvariant

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.CFT OAI.NumberTheory.Transcendence.Arith.Local
open Filter

local notation "T" => AddCircle (1 : ℚ)

/-- A character of a finite group with values in `ℚ/ℤ` has the same kernel as a character with
values in the algebraic numbers. -/
theorem exists_qbar_character {G : Type*} [CommGroup G] [Finite G] (φ : Additive G →+ T) :
    ∃ φ' : G →* qbar, ∀ u, φ' u = 1 ↔ φ (.ofMul u) = 0 := by
  let n := Nat.card G
  have hn : 0 < n := Nat.card_pos
  have : NeZero n := ⟨hn.ne'⟩
  have hr (u : Additive G) : φ u ∈ (ZMod.toRatAddCircle n).range := by
    have h0 : n • φ u = 0 := by
      rw [← map_nsmul, show n • u = .ofMul (u.toMul ^ n) from rfl, pow_card_eq_one']
      exact map_zero φ
    obtain ⟨m, -, hm⟩ := (AddCircle.nsmul_eq_zero_iff hn).1 h0
    refine ⟨(m : ℤ), ?_⟩
    rw [ZMod.toRatAddCircle_intCast, ← hm]
    simp
  let e := AddMonoidHom.ofInjective (ZMod.toRatAddCircle_injective n)
  let φ₁ : Additive G →+ ZMod n := (e.symm : _ →+ ZMod n).comp (φ.codRestrict _ hr)
  refine ⟨{ toFun := fun u ↦ tateChar n (φ₁ (.ofMul u))
            map_one' := by rw [ofMul_one, map_zero, AddChar.map_zero_eq_one]
            map_mul' := fun u v ↦ by rw [ofMul_mul, map_add, AddChar.map_add_eq_mul] },
    fun u ↦ ?_⟩
  change tateChar n (φ₁ (.ofMul u)) = 1 ↔ _
  rw [← AddChar.map_zero_eq_one (tateChar n), (injective_tateChar n).eq_iff]
  change e.symm _ = 0 ↔ _
  rw [EmbeddingLike.map_eq_zero_iff, Subtype.ext_iff]
  rfl

section Match

variable (N : ℕ) [NeZero N] (φ : (ZMod N)ˣ →* qbar)

/-- The Galois character and the idèle character of `ℚ` attached to a character modulo `N` are
related by the reciprocity law. -/
theorem match_cycChar (K : IntermediateField ℚ ℂ) [NumberField K] :
    Match (Descent.cycChar K φ) (cycloHecke K φ) := by
  have hp : ∀ᶠ p : Nat.Primes in cofinite, N < p.val :=
    ((Set.finite_Iic N).preimage Subtype.val_injective.injOn).subset
      fun p (h : ¬ N < p.val) ↦ not_lt.mp h
  filter_upwards [hp] with p hp ι g hg x hx
  have hpN : ¬p.val ∣ N := fun hd ↦ hp.not_ge (Nat.le_of_dvd (NeZero.pos N) hd)
  rw [Descent.cycChar_apply, Hecke.component_apply, cycloHecke_apply]
  congr 1
  apply Units.ext
  rw [Idele.cycloMod_away N (by rwa [resPrime_finPlace]) hx]
  simpa [resCard_eq_absNorm] using hg.modCyc_inv hpN

end Match

section Norm

variable {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p) (N : ℕ) [NeZero N]

theorem finrank_completion_bot :
    Module.finrank ℚ_[p] (pPlace (⊥ : IntermediateField ℚ ℂ) ι).place.Completion = 1 := by
  rw [(completionEquiv ⊥ ι).toLinearEquiv.finrank_eq, IntermediateField.finrank_eq_one_iff,
    localField_eq_bot, eq_top_iff]
  intro g _
  rw [mem_localGal, GK_bot]
  exact Subgroup.mem_top _

/-- The elements of `ℚ_[p]ˣ` as units of the completion of `ℚ` at the place of `ι`. -/
def atPlace : ℚ_[p]ˣ →* (Place.fin (finPlace (⊥ : IntermediateField ℚ ℂ) ι)).Completionˣ :=
  Units.map (algebraMap ℚ_[p] (pPlace (⊥ : IntermediateField ℚ ℂ) ι).place.Completion).toMonoidHom

/-- The norm map of openai/math between the completions at the places of `ι` is the norm to
`ℚ_[p]`, if the base field is `ℚ`. -/
theorem norm_of_normMap {L : IntermediateField ℚ ℂ} [NumberField L] (h : ⊥ ≤ L)
    (hw : (pPlace L ι).place.comap (inc h) = (pPlace ⊥ ι).place)
    (y : (pPlace L ι).place.Completionˣ) (x : ℚ_[p]ˣ) (hy : Place.normMap hw y = atPlace ι x) :
    Algebra.norm ℚ_[p] (y : (pPlace L ι).place.Completion) = x := by
  let := Place.mapAlgebra (inc h) hw
  have := PPlace.map_tower (inc h) hw
  have h2 : Algebra.norm (pPlace ⊥ ι).place.Completion (y : (pPlace L ι).place.Completion) =
      algebraMap ℚ_[p] (pPlace ⊥ ι).place.Completion x := congrArg Units.val hy
  rw [← Algebra.norm_norm (S := (pPlace ⊥ ι).place.Completion), h2, Algebra.norm_algebraMap,
    finrank_completion_bot, pow_one]

/-- **Norms from the field of a character modulo `N`.** Let `x ∈ ℚ_[p]ˣ`, regarded as an idèle of
`ℚ` concentrated at `p`, lie in the kernel of the character `φ` modulo `N`. Then `x` is a norm
from the extension of `ℚ_[p]` cut out by `φ`. -/
theorem exists_norm_of_character (φ : (ZMod N)ˣ →* qbar) (x : ℚ_[p]ˣ)
    (hx : φ (Idele.cycloMod N (Idele.single _ (atPlace ι x))) = 1) :
    ∃ M : IntermediateField ℚ_[p] (Qpbar p), FiniteDimensional ℚ_[p] M ∧
      (∀ g : GQp p, g ∈ M.fixingSubgroup ↔ φ (modCyc N (resQ ι g)) = 1) ∧
      ∃ y : M, Algebra.norm ℚ_[p] y = x := by
  have := Reciprocity.assembled
  let K : IntermediateField ℚ ℂ := ⊥
  let χ := Descent.cycChar K φ
  let ψ := cycloHecke K φ
  have hM : Match χ ψ := match_cycChar N φ K
  let L := χ.H
  have hKL : K ≤ L := χ.le_H
  have hGK (g : GQ) : g ∈ GK K := by rw [GK_bot]; exact Subgroup.mem_top g
  have hL (g : GQ) : g ∈ GK L ↔ φ (modCyc N g) = 1 := by
    have h : (⟨g, hGK g⟩ : GK K) ∈ GKrel K L ↔ (⟨g, hGK g⟩ : GK K) ∈ χ.ker := by
      rw [χ.GKrel_H]
    exact h
  have hfix (g : GQp p) : g ∈ (localField L ι).fixingSubgroup ↔ φ (modCyc N (resQ ι g)) = 1 := by
    rw [fixingSubgroup_localField, mem_localGal, hL]
  have hfin : FiniteDimensional ℚ_[p] (localField L ι) :=
    (completionEquiv L ι).toLinearEquiv.finiteDimensional
  refine ⟨localField L ι, hfin, hfix, ?_⟩
  let v : Place K := .fin (finPlace K ι)
  let w : Place L := .fin (finPlace L ι)
  have hw : w.comap (inc hKL) = v := congrArg Place.fin (comap_finPlace ι hKL)
  -- Norms lie in the kernel of the idèle character.
  have hle : (Place.normMap hw).range ≤ (ψ.component v).ker := by
    rintro _ ⟨y, rfl⟩
    have h := hM.trivial_norm hKL (χ.GKrel_H).le ⟨Idele.single w y, rfl⟩
    rw [Idele.normMap_single hw] at h
    exact h
  -- The two subgroups have the same index.
  have hindex : (Place.normMap hw).range.index = Module.finrank ℚ_[p] (localField L ι) := by
    have hc : IsCyclic (MulAction.stabilizer Gal(L/K) w) := inferInstance
    refine ((NormBound.assembled K L).localIndex v w hw).trans ?_
    change (finPlace L ι).deg / (Place.deg (w.comap (inc hKL))) = _
    rw [hw]
    change (finPlace L ι).deg / (finPlace K ι).deg = _
    rw [← finrank_localField, ← finrank_localField,
      ← (completionEquiv K ι).toLinearEquiv.finrank_eq, finrank_completion_bot, Nat.div_one]
  have hker : (ψ.component v).ker.index = Module.finrank ℚ_[p] (localField L ι) := by
    let θ : GQp p →* (↥qbar)ˣ := ((φ.comp (modCyc N)).comp (resQ ι)).toHomUnits
    have hθ : θ.ker = (localField L ι).fixingSubgroup := by
      ext g
      rw [hfix, MonoidHom.mem_ker, Units.ext_iff]
      rfl
    have hr : θ.range = (ψ.component v).toUnits.range := by
      have hd := (hM.localInfo ι).decomposition
      ext z
      have hz := Set.ext_iff.1 hd z
      constructor
      · rintro ⟨g, rfl⟩
        have hg : g ∈ localGal K ι := hGK _
        obtain ⟨y, hy⟩ := (Set.ext_iff.1 hd _).1 ⟨⟨g, hg⟩, rfl⟩
        exact ⟨y, Units.ext hy⟩
      · rintro ⟨y, rfl⟩
        obtain ⟨g, hg⟩ := (Set.ext_iff.1 hd _).2 ⟨y, rfl⟩
        exact ⟨g, Units.ext hg⟩
    rw [← Char.ker_toUnits, Subgroup.index_ker, ← hr, ← Subgroup.index_ker, hθ,
      IntermediateField.finrank_eq_fixingSubgroup_index]
  have heq : (ψ.component v).ker ≤ (Place.normMap hw).range := by
    have h0 : (Place.normMap hw).range.index ≠ 0 := by
      rw [hindex]; exact Module.finrank_pos.ne'
    have h1 := Subgroup.relIndex_mul_index hle
    rw [hker, ← hindex] at h1
    exact Subgroup.relIndex_eq_one.1 (Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero h0)
      (h1.trans (one_mul _).symm))
  obtain ⟨y, hy⟩ := heq hx
  refine ⟨completionEquiv L ι y.val, ?_⟩
  exact (Algebra.norm_eq_of_algEquiv (completionEquiv L ι)
    (y.val : (pPlace L ι).place.Completion)).trans (norm_of_normMap ι hKL hw y x hy)

end Norm

section Idele

variable {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p)

theorem deg_bot : (finPlace (⊥ : IntermediateField ℚ ℂ) ι).deg = 1 := by
  rw [← val_pPlace, ← PPlace.finrank, finrank_completion_bot]

theorem absNorm_bot : (finPlace (⊥ : IntermediateField ℚ ℂ) ι).asIdeal.absNorm = p := by
  rw [FinPlace.absNorm_eq, resPrime_finPlace, (mul_eq_one.1 (deg_bot ι)).2, pow_one]

theorem ord_atPlace (x : ℚ_[p]ˣ) (hx : ‖(x : ℚ_[p])‖ = (p : ℝ)⁻¹) :
    (finPlace (⊥ : IntermediateField ℚ ℂ) ι).ord (atPlace ι x) = 1 := by
  have hs : (finPlace (⊥ : IntermediateField ℚ ℂ) ι).step = p := by
    have h := (finPlace (⊥ : IntermediateField ℚ ℂ) ι).step_pow_deg
    rwa [deg_bot, pow_one, absNorm_bot] at h
  rw [FinPlace.ord_eq_iff, hs, zpow_neg_one, ← hx]
  exact norm_algebraMap' (pPlace (⊥ : IntermediateField ℚ ℂ) ι).place.Completion (x : ℚ_[p])

/-- At a level prime to `p`, the idèle of an element of valuation one is `p`. -/
theorem cycloMod_atPlace_of_not_dvd {m : ℕ} [NeZero m] (hm : ¬p ∣ m) (x : ℚ_[p]ˣ)
    (hx : ‖(x : ℚ_[p])‖ = (p : ℝ)⁻¹) :
    (Idele.cycloMod m (Idele.single _ (atPlace ι x)) : ZMod m) = p := by
  rw [Idele.cycloMod_away m (by rwa [resPrime_finPlace]) (ord_atPlace ι x hx), absNorm_bot]

/-- At level `p ^ k`, the idèle of `p * b` is the inverse of `b`, for an integer `b` prime
to `p`. -/
theorem cycloMod_atPlace_pow (k : ℕ) (x : ℚ_[p]ˣ) (hx : ‖(x : ℚ_[p])‖ = (p : ℝ)⁻¹) (b : ℤ)
    (hb : (x : ℚ_[p]) = p * b) :
    (Idele.cycloMod (p ^ k) (Idele.single _ (atPlace ι x)) : ZMod (p ^ k)) * b = 1 := by
  have hc : ((Idele.cyclo p (Idele.single _ (atPlace ι x)) : ℤ_[p]) : ℚ_[p]) * b = 1 := by
    have h := Idele.cyclo_p (pPlace (⊥ : IntermediateField ℚ ℂ) ι) (atPlace ι x)
    refine (congrArg (· * (b : ℚ_[p])) h).trans ?_
    have h2 : Algebra.norm ℚ_[p] (S := (pPlace (⊥ : IntermediateField ℚ ℂ) ι).place.Completion)
        (atPlace ι x).val = x := by
      change Algebra.norm ℚ_[p] (algebraMap ℚ_[p]
        (pPlace (⊥ : IntermediateField ℚ ℂ) ι).place.Completion x) = x
      rw [Algebra.norm_algebraMap, finrank_completion_bot, pow_one]
    have h3 := congrArg₂ (fun (a : ℕ) (n : ℤ) ↦ (a : ℚ_[p]) ^ n) (absNorm_bot ι)
      (ord_atPlace ι x hx)
    refine (congrArg (· * (b : ℚ_[p])) (congrArg₂ (· / ·) h3 h2)).trans ?_
    rw [zpow_one, div_mul_eq_mul_div, ← hb, div_self x.ne_zero]
  have hc' : (Idele.cyclo p (Idele.single _ (atPlace ι x)) : ℤ_[p]) * b = 1 := by
    apply Subtype.ext
    simpa using hc
  let P : Nat.Primes := ⟨p, Fact.out⟩
  have h : (Idele.cycloMod (p ^ k) (Idele.single _ (atPlace ι x)) : ZMod (p ^ k)) =
      PadicInt.toZModPow k (Idele.cyclo p (Idele.single _ (atPlace ι x)) : ℤ_[p]) :=
    ZHat.mod_prime_pow P k _
  rw [h, ← map_intCast (PadicInt.toZModPow k), ← map_mul, hc', map_one]

/-- Reducing the idèle character of level `n` modulo a divisor of `n`. -/
theorem cycloMod_cast {m n : ℕ} [NeZero m] [NeZero n] (h : m ∣ n)
    (x : Idele (⊥ : IntermediateField ℚ ℂ)) :
    Units.map (ZMod.castHom h (ZMod m)).toMonoidHom (Idele.cycloMod n x) = Idele.cycloMod m x :=
  Units.ext (ZHat.cast_mod h _)

/-- **An explicit norm.** Let `ψ` be a character modulo `p ^ k` and `η` a character modulo `m`,
where `p` does not divide `m`, and let `b` be an integer prime to `p`. If `ψ(b) = η(p)`, then
`p * b` is a norm from the abelian extension of `ℚ_[p]` cut out by the product of `ψ` and `η`. -/
theorem exists_norm_of_two_characters {k m : ℕ} [NeZero m] (hm : ¬p ∣ m)
    (ψ : Additive (ZMod (p ^ k))ˣ →+ T) (η : Additive (ZMod m)ˣ →+ T)
    (x : ℚ_[p]ˣ) (b : ℤ) (hb : ¬(p : ℤ) ∣ b) (hx : (x : ℚ_[p]) = p * b)
    (u : (ZMod (p ^ k))ˣ) (hu : (u : ZMod (p ^ k)) = b) (q : (ZMod m)ˣ) (hq : (q : ZMod m) = p)
    (h : ψ (.ofMul u) = η (.ofMul q)) :
    ∃ M : IntermediateField ℚ_[p] (Qpbar p), FiniteDimensional ℚ_[p] M ∧
      (∀ g : GQp p, g ∈ M.fixingSubgroup ↔
        ψ (.ofMul (modCyc (p ^ k) (resQ ι g))) + η (.ofMul (modCyc m (resQ ι g))) = 0) ∧
      ∃ y : M, Algebra.norm ℚ_[p] y = x := by
  have hN : NeZero (p ^ k * m) := inferInstance
  let r₁ := Units.map (ZMod.castHom (Dvd.intro m rfl) (ZMod (p ^ k)) :
    ZMod (p ^ k * m) →+* _).toMonoidHom
  let r₂ := Units.map (ZMod.castHom (Dvd.intro_left (p ^ k) rfl) (ZMod m) :
    ZMod (p ^ k * m) →+* _).toMonoidHom
  let φ : Additive (ZMod (p ^ k * m))ˣ →+ T := ψ.comp r₁.toAdditive + η.comp r₂.toAdditive
  obtain ⟨φ', hφ'⟩ := exists_qbar_character φ
  have hnorm : ‖(x : ℚ_[p])‖ = (p : ℝ)⁻¹ := by
    rw [hx, norm_mul, Padic.norm_p, Padic.norm_intCast_eq_one_iff.2 ?_, mul_one]
    exact ((Nat.prime_iff_prime_int.1 Fact.out).coprime_iff_not_dvd.2 hb).symm
  obtain ⟨M, hfin, hM, hy⟩ := exists_norm_of_character ι (p ^ k * m) φ' x (by
    rw [hφ']
    have h1 : r₁ (Idele.cycloMod (p ^ k * m) (Idele.single _ (atPlace ι x))) = u⁻¹ := by
      refine (cycloMod_cast _ _).trans (eq_inv_of_mul_eq_one_left (Units.ext ?_))
      rw [Units.val_mul, hu]
      exact cycloMod_atPlace_pow ι k x hnorm b hx
    have h2 : r₂ (Idele.cycloMod (p ^ k * m) (Idele.single _ (atPlace ι x))) = q :=
      (cycloMod_cast _ _).trans (Units.ext ((cycloMod_atPlace_of_not_dvd ι hm x hnorm).trans
        hq.symm))
    change ψ (.ofMul (r₁ (Idele.cycloMod (p ^ k * m) (Idele.single _ (atPlace ι x))))) +
      η (.ofMul (r₂ (Idele.cycloMod (p ^ k * m) (Idele.single _ (atPlace ι x))))) = 0
    rw [h1, h2, ofMul_inv, map_neg, h, neg_add_cancel])
  refine ⟨M, hfin, fun g ↦ ?_, hy⟩
  rw [hM, hφ']
  change ψ (.ofMul (r₁ (modCyc (p ^ k * m) (resQ ι g)))) +
    η (.ofMul (r₂ (modCyc (p ^ k * m) (resQ ι g)))) = 0 ↔ _
  have h1 (n : ℕ) [NeZero n] (hn : n ∣ p ^ k * m) (σ : GQ) :
      Units.map (ZMod.castHom hn (ZMod n)).toMonoidHom (modCyc (p ^ k * m) σ) = modCyc n σ :=
    Units.ext (cast_modCyc hn σ)
  rw [show r₁ _ = _ from h1 (p ^ k) _ _, show r₂ _ = _ from h1 m _ _]

end Idele

end SectionConjecture.Standard.BrauerRat.LocalInvariant

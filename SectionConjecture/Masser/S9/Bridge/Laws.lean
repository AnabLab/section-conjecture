import OAI.NumberTheory.Transcendence.Geo.Proj.Polynomial
import OAI.NumberTheory.Transcendence.Geo.Proj.AmpleProper
import OAI.NumberTheory.Transcendence.Geo.Proj.AmplePowers
import OAI.NumberTheory.Transcendence.Geo.Proj.LineExtension
import OAI.NumberTheory.Transcendence.Geo.Proj.VeryAmple
import SectionConjecture.Masser.S9.Bridge.Irreducible

/-!
# S9a, M4–M5: complete systems of laws from line bundles

Let `w` generate `H` on `Y` with `(f, φ_w) : Y → S × ℙ^σ` a closed immersion, `S = Spec R`,
and let `t` generate a line bundle `M`. For `c ≫ 0` the bundle `H ^ c ⊗ M⁻¹` is globally
generated, say by `h`; the sections `h l * t k` of `H ^ c` are, after multiplication by a
power `w i ^ N`, forms of degree `N + c` in `w` (chart relation, globalized by
`LineBundle.Reg.kill`). At each point some `w i` and some `h l` are nonzero, and each such
form tuple is proportional to `t`. This gives the addition law (on `A ×_S A`, with the
Segre family) and the negation law of an abelian variety.
-/

open CategoryTheory Limits AlgebraicGeometry OAI.NumberTheory.Transcendence MvPolynomial

namespace SectionConjecture.Masser.Bridge

section Chart

open Scheme LineBundle PSpace

variable {X : Scheme.{0}} {R : Type} [CommRing R] {σ : Type} {L : X.Line} {w : σ → X.Raw}

/-- On the chart `D(w i)`, a section of `L ^ c` is a form of degree `n + c` in `w`, up to
the factor `w i ^ n`. -/
theorem exists_chart_rel_pow (hw : L.Generates w) (f : X ⟶ Sp R)
    [IsClosedImmersion (prod.lift f hw.hom)] (i : σ) (c : ℕ) {t : X.Raw}
    (ht : (L ^ c).Reg t) :
    ∃ (n : ℕ) (q : MvPolynomial σ R), q.IsHomogeneous (n + c) ∧
      ∀ x ∈ X.unitOpen (w i), w i x ^ n * t x = f.polyRaw w q x := by
  set g := prod.lift f hw.hom
  have hU : g ⁻¹ᵁ relChart (Sp R) i = X.unitOpen (w i) := hw.preimage_relChart f i
  set v : X.Rawˣ := unitize (w i)
  have hv : L.RegOn (X.unitOpen (w i)) v.val :=
    ((hw.reg i).regOn _).unitize fun x hx => isUnit_of_mem_unitOpen hx
  set u : X.Rawˣ := v ^ c
  have hu : (L ^ c).RegOn (X.unitOpen (w i)) u.val := by
    rw [Units.val_pow_eq_pow_val]
    exact fun x hx => (hv hx).pow c
  have hr : X.RegOn (g ⁻¹ᵁ relChart (Sp R) i) (↑(u⁻¹) * t) := by
    rw [hU]
    exact hu.frame_iff'.mp (ht.regOn _)
  obtain ⟨e, he⟩ := g.app_surjective _ (isAffineOpen_relChart (Sp R) i) hr.sectionOf
  obtain ⟨n, q, hq, rfl⟩ := exists_chartPoly i e
  have hXq : (MvPolynomial.X i ^ c * q).IsHomogeneous (n + c) := by
    simpa [add_comm] using (MvPolynomial.isHomogeneous_X_pow i c).mul hq
  refine ⟨n, MvPolynomial.X i ^ c * q, hXq, fun x hx => ?_⟩
  have hx' : x ∈ g ⁻¹ᵁ relChart (Sp R) i := hU ▸ hx
  have hvx : v.val x = w i x := unitize_apply (isUnit_of_mem_unitOpen hx)
  have hux : u.val x = w i x ^ c := by
    rw [Units.val_pow_eq_pow_val, Pi.pow_apply, hvx]
  have huu : u.val x * (↑(u⁻¹) : X.Raw) x = 1 := by
    rw [← Pi.mul_apply, Units.mul_inv]
    rfl
  have e1 : f.polyRaw w q x = w i x ^ n * ((↑(u⁻¹) : X.Raw) x * t x) := by
    rw [hw.hasCoords.polyRaw_eq f hq, Pi.mul_apply, Hom.rawMap_apply,
      poly_eq i hq _ (show g x ∈ relChart (Sp R) i from hx'), map_mul, map_pow,
      Hom.mapOs_germOs, he, RegOn.germOs_sectionOf, ← Hom.rawMap_apply, prod_lift_rawMap_relX,
      Pi.mul_apply, Pi.pow_apply, ← mul_assoc, ← mul_pow,
      ← Pi.mul_apply, hw.hasCoords.unit_mul i]
  rw [map_mul, Pi.mul_apply, map_pow, Scheme.Hom.polyRaw_X, Pi.pow_apply, e1, ← hux]
  calc w i x ^ n * t x = w i x ^ n * ((u.val x * (↑(u⁻¹) : X.Raw) x) * t x) := by
        rw [huu, one_mul]
    _ = _ := by ring

/-- The chart relation holds globally after one more power of `w i`. -/
theorem exists_rel_pow [CompactSpace X] [QuasiSeparatedSpace X] (hw : L.Generates w)
    (f : X ⟶ Sp R) [IsClosedImmersion (prod.lift f hw.hom)] (i : σ) (c : ℕ) {t : X.Raw}
    (ht : (L ^ c).Reg t) :
    ∃ (n : ℕ) (q : MvPolynomial σ R), q.IsHomogeneous (n + c) ∧
      w i ^ n * t = f.polyRaw w q := by
  obtain ⟨n, q, hq, e⟩ := exists_chart_rel_pow hw f i c ht
  have hd : (L ^ (n + c)).Reg (w i ^ n * t - f.polyRaw w q) := by
    refine Reg.sub ?_ (f.reg_polyRaw hq hw.reg)
    rw [pow_add]
    exact ((hw.reg i).pow n).mul ht
  obtain ⟨m, hm⟩ := (hw.reg i).kill hd fun x hx => by
    rw [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, e x hx, sub_self]
  refine ⟨m + n, MvPolynomial.X i ^ m * q, ?_, ?_⟩
  · simpa [add_comm, add_left_comm, add_assoc] using
      (MvPolynomial.isHomogeneous_X_pow i m).mul hq
  · rw [mul_sub, sub_eq_zero] at hm
    rw [map_mul, map_pow, Scheme.Hom.polyRaw_X, ← hm, pow_add, mul_assoc]

/-- Uniform chart relations: one exponent `N` for all charts and sections. -/
theorem exists_rel_uniform_pow [CompactSpace X] [QuasiSeparatedSpace X] [Finite σ] {τ : Type}
    [Finite τ] (hw : L.Generates w) (f : X ⟶ Sp R) [IsClosedImmersion (prod.lift f hw.hom)]
    (c : ℕ) {t : τ → X.Raw} (ht : ∀ j, (L ^ c).Reg (t j)) :
    ∃ (N : ℕ) (G : σ × τ → MvPolynomial σ R), (∀ k, (G k).IsHomogeneous (N + c)) ∧
      ∀ i j, w i ^ N * t j = f.polyRaw w (G (i, j)) := by
  have := Fintype.ofFinite (σ × τ)
  choose n q hq e using fun k : σ × τ => exists_rel_pow hw f k.1 c (ht k.2)
  let N := Finset.univ.sup n
  have hn : ∀ k, n k ≤ N := fun k => Finset.le_sup (Finset.mem_univ k)
  refine ⟨N, fun k => MvPolynomial.X k.1 ^ (N - n k) * q k, fun k => ?_, fun i j => ?_⟩
  · have := (MvPolynomial.isHomogeneous_X_pow k.1 (N - n k)).mul (hq k)
    rwa [← add_assoc, Nat.sub_add_cancel (hn k)] at this
  · rw [map_mul, map_pow, Scheme.Hom.polyRaw_X, ← e (i, j), ← mul_assoc, ← pow_add,
      Nat.sub_add_cancel (hn (i, j))]

end Chart

section Law

open Scheme LineBundle PSpace

variable {Y : Scheme.{0}} {R : Type} [CommRing R] {σ : Type} {H : Y.Line} {w : σ → Y.Raw}

/-- **Complete systems of laws.** For `w` generating `H` with `(f, φ_w)` a closed immersion
and `t` generating any `M`, there are finitely many tuples of forms of one degree in `w`
such that at every point over a field some tuple is nonzero, and every tuple is
proportional to `t`. -/
theorem exists_law [CompactSpace Y] [QuasiSeparatedSpace Y] [Finite σ] (hw : H.Generates w)
    (f : Y ⟶ Sp R) [IsClosedImmersion (prod.lift f hw.hom)] {τ : Type} [Finite τ]
    {M : Y.Line} {t : τ → Y.Raw} (ht : M.Generates t) :
    ∃ (J : Type) (_ : Fintype J) (d : ℕ) (G : J → τ → MvPolynomial σ R),
      (∀ j k, (G j k).IsHomogeneous d) ∧
      ∀ {K : Type} [Field K] (z : Y.pt K),
        (∃ j, (fun k => z.eval (f.polyRaw w (G j k))) ≠ 0) ∧
        ∀ j, ∃ a : K, (fun k => z.eval (f.polyRaw w (G j k))) = a • fun k => z.eval (t k) := by
  have hH : H.IsAmple :=
    (isVeryAmple_iff.mpr ⟨σ, inferInstance, w, hw, inferInstance⟩ : H.IsVeryAmple f).isAmple
  obtain ⟨c, hc⟩ := (hH.eventually_globallyGenerated_mul M⁻¹).exists
  obtain ⟨ι, _, h, hh⟩ := hc.exists_generates
  have hreg : ∀ lk : ι × τ, (H ^ c).Reg (h lk.1 * t lk.2) := fun lk => by
    have := (hh.reg lk.1).mul (ht.reg lk.2)
    rwa [inv_mul_cancel_right] at this
  obtain ⟨N, G, hG, hrel⟩ := exists_rel_uniform_pow hw f c hreg
  have := Fintype.ofFinite (σ × ι)
  refine ⟨σ × ι, inferInstance, N + c, fun j k => G (j.1, (j.2, k)), fun j k => hG _,
    fun {K} _ z => ⟨?_, fun j => ⟨z.eval (w j.1) ^ N * z.eval (h j.2), ?_⟩⟩⟩
  · obtain ⟨i, hi⟩ := hw.exists_isUnit z.support
    obtain ⟨l, hl⟩ := hh.exists_isUnit z.support
    obtain ⟨k, hk⟩ := ht.exists_isUnit z.support
    refine ⟨(i, l), Function.ne_iff.mpr ⟨k, ?_⟩⟩
    rw [← hrel, map_mul, map_mul, map_pow]
    exact mul_ne_zero (pow_ne_zero _ ((eval_ne_zero_iff z _).mpr hi))
      (mul_ne_zero ((eval_ne_zero_iff z _).mpr hl) ((eval_ne_zero_iff z _).mpr hk))
  · funext k
    rw [← hrel, map_mul, map_mul, map_pow, Pi.smul_apply, smul_eq_mul, mul_assoc]

end Law

section Pair

variable {X S P : Scheme.{0}}

set_option backward.isDefEq.respectTransparency.types false in
theorem isClosedImmersion_pullback_map (g : X ⟶ S) (φ : X ⟶ P)
    [IsClosedImmersion (prod.lift g φ)] :
    IsClosedImmersion (pullback.map g g (prod.fst : S ⨯ P ⟶ S) prod.fst (prod.lift g φ)
      (prod.lift g φ) (𝟙 S) (by simp) (by simp)) :=
  MorphismProperty.pullbackMap (P := @IsClosedImmersion) inferInstance inferInstance
    (by simp) (by simp)

/-- The square of a closed immersion `X → S × P` over `S`. -/
theorem isClosedImmersion_pair (g : X ⟶ S) (φ : X ⟶ P) [IsClosedImmersion (prod.lift g φ)] :
    IsClosedImmersion (prod.lift (pullback.fst g g ≫ g)
      (prod.lift (pullback.fst g g ≫ φ) (pullback.snd g g ≫ φ))) := by
  have := isClosedImmersion_pullback_map g φ
  let k : pullback (prod.fst : S ⨯ P ⟶ S) prod.fst ⟶ S ⨯ (P ⨯ P) :=
    prod.lift (pullback.fst _ _ ≫ prod.fst)
      (prod.lift (pullback.fst _ _ ≫ prod.snd) (pullback.snd _ _ ≫ prod.snd))
  let l : S ⨯ (P ⨯ P) ⟶ pullback (prod.fst : S ⨯ P ⟶ S) prod.fst :=
    pullback.lift (prod.lift prod.fst (prod.snd ≫ prod.fst))
      (prod.lift prod.fst (prod.snd ≫ prod.snd)) (by simp)
  have : IsIso k := ⟨⟨l, by
    apply pullback.hom_ext <;> apply prod.hom_ext <;>
      simp only [k, l, Category.assoc, pullback.lift_fst, pullback.lift_snd, prod.lift_fst,
        prod.lift_snd, prod.lift_snd_assoc, Category.id_comp, pullback.condition], by
    apply prod.hom_ext
    · simp only [k, l, Category.assoc, prod.lift_fst, pullback.lift_fst_assoc,
        Category.id_comp]
    · apply prod.hom_ext <;> simp only [k, l, Category.assoc, prod.lift_snd, prod.lift_fst,
        pullback.lift_fst_assoc, pullback.lift_snd_assoc, Category.id_comp]⟩⟩
  have e : prod.lift (pullback.fst g g ≫ g)
      (prod.lift (pullback.fst g g ≫ φ) (pullback.snd g g ≫ φ)) =
      pullback.map g g (prod.fst : S ⨯ P ⟶ S) prod.fst (prod.lift g φ) (prod.lift g φ) (𝟙 S)
        (by simp) (by simp) ≫ k := by
    apply prod.hom_ext
    · simp only [k, prod.lift_fst, Category.assoc, pullback.lift_fst_assoc, pullback.map]
    · apply prod.hom_ext <;> simp only [k, prod.lift_fst, prod.lift_snd, Category.assoc,
        pullback.lift_fst_assoc, pullback.lift_snd_assoc, pullback.map]
  rw [e]
  infer_instance

end Pair

section Segre

variable {σ τ : Type} {R : Type} [CommSemiring R]

/-- The Segre substitution `X (i, j) ↦ X i * Y j`. -/
noncomputable def seg (ij : σ × τ) : MvPolynomial (σ ⊕ τ) R :=
  X (Sum.inl ij.1) * X (Sum.inr ij.2)

/-- The bigrading of `σ ⊕ τ`. -/
def biw : σ ⊕ τ → ℕ × ℕ := Sum.elim (fun _ => ((1 : ℕ), (0 : ℕ))) fun _ => ((0 : ℕ), (1 : ℕ))

theorem isWeightedHomogeneous_bind₁_seg {G : MvPolynomial (σ × τ) R} {n : ℕ}
    (hG : G.IsHomogeneous n) :
    (bind₁ (seg (R := R)) G).IsWeightedHomogeneous biw (n, n) := by
  classical
  rw [G.as_sum, map_sum]
  refine IsWeightedHomogeneous.sum _ _ _ fun d hd => ?_
  rw [bind₁_monomial]
  refine IsWeightedHomogeneous.C_mul ?_ _
  have hdeg : ∑ i ∈ d.support, d i = n := by
    have := hG (mem_support_iff.mp hd)
    rw [← this, Finsupp.weight_apply, Finsupp.sum]
    simp
  have hsum : (n, n) = ∑ i ∈ d.support, d i • ((1 : ℕ), (1 : ℕ)) := by
    ext <;> simp [Prod.fst_sum, Prod.snd_sum, hdeg]
  rw [hsum]
  refine IsWeightedHomogeneous.prod _ _ _ fun i _ => IsWeightedHomogeneous.pow ?_ _
  have := (isWeightedHomogeneous_X R biw (Sum.inl i.1 : σ ⊕ τ)).mul
    (isWeightedHomogeneous_X R biw (Sum.inr i.2 : σ ⊕ τ))
  simp only [seg]
  simpa [biw] using this

theorem eval_bind₁_seg {S : Type} [CommSemiring S] (φ : R →+* S) (G : MvPolynomial (σ × τ) R)
    (u : σ → S) (v : τ → S) :
    eval (Sum.elim u v) (map φ (bind₁ (seg (R := R)) G)) =
      eval₂ φ (fun ij => u ij.1 * v ij.2) G := by
  rw [MvPolynomial.eval_map, ← coe_eval₂Hom, eval₂Hom_bind₁, coe_eval₂Hom]
  congr 1
  funext ij
  simp [seg]

end Segre

end SectionConjecture.Masser.Bridge

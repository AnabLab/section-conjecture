import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import SectionConjecture.AbelianVarieties.SpecialMultiplication
import SectionConjecture.PartI.FrobeniusBound
import SectionConjecture.Standard.MultiplicativeTorsion

/-!
# A Frobenius bound forces `p`-rank zero

The kernel criterion of Lemma 2.2 (`intnorms.tex`, lines 113–126) bounds the kernel of the
`D`-th iterate of relative Frobenius by the `p^(D-1)`-torsion, on points over every algebra of
characteristic `p`. By `splitlocal.tex`, lines 197–199, "the dual Frobenius bound implies
`p`-rank zero".

* `isEmpty_of_frobeniusBound`: under the bound with exponent `n ≥ 1`, a group scheme over `k`
  contains no copy of `μ_{p^n}^J` with `J` nonempty. The point `1 + t` of `μ_{p^n}` over
  `k[t]/(t^(p^n))` is killed by `F^n`, but its `p^(n-1)`-multiple `1 + t^(p^(n-1))` is not `1`.
* `eq_one_of_pow_eq_one_of_frobeniusBound`: an abelian variety over an algebraically closed field
  with this bound has no nonzero point of order `p`, as it contains `μ_{p^n}^f` for its `p`-rank
  `f` (`Standard.exists_isClosedImmersion_multiplicativeTorsion`).
* `fibre_nsmul_eq_zero_of_pointFrobenius_eq_zero`: the bound for an abelian scheme `G` over the
  `k`-algebras gives the bound for its fibre at `j : S →+* k`.
* `eq_zero_of_nsmul_eq_zero_of_fibre`: if the fibre has no nonzero point of order `p`, neither
  has `G` over `j`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory
open scoped MonObj
open OAI.AlgebraicGeometry.Picard.Homomorphisms.AbelianSchemes.Construction (AbelianScheme)
open OAI.AlgebraicGeometry.Picard.Homomorphisms.Diagonalizable.Construction (diagonalizableGroup)

namespace SectionConjecture

variable (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [CharP k p]

/-- **No `μ_{p^n}` under a Frobenius bound** (`splitlocal.tex`, lines 197–199; the kernel
criterion of Lemma 2.2, `intnorms.tex`, lines 113–126). Let `B` be a group scheme over a field
`k` of characteristic `p` and let `n ≥ 1`. Suppose that on the points over every `k`-algebra of
characteristic `p`, the kernel of the `n`-th iterate of relative Frobenius lies in `B[p^(n-1)]`.
If `μ_{p^n}^J = Spec k[(ℤ/p^n)^J]` is a subgroup scheme of `B`, then `J` is empty.

Indeed, for `i ∈ J`, the character `m ↦ (1 + t)^(m i)` of `(ℤ/p^n)^J` is a point `z` of
`μ_{p^n}^J` over `R = k[t]/(t^(p^n))`. Frobenius acts on points through the `p^n`-power map of
`R`, which kills `z` as `(1 + t)^(p^n) = 1`. But `z^(p^(n-1)) ≠ 1`, as
`(1 + t)^(p^(n-1)) = 1 + t^(p^(n-1))`. -/
theorem isEmpty_of_frobeniusBound {B : Over (Spec (.of k))} [GrpObj B] {n : ℕ} (hn : 1 ≤ n)
    {J : Type} (e : diagonalizableGroup k (Multiplicative (J → ZMod (p ^ n))) ⟶ B)
    [IsMonHom e] [Mono e]
    (h : ∀ (R : Type) [CommRing R] [CharP R p] (g : k →+* R) (y : GroupPoint B g),
      pointFrobenius B p n g y = 0 → p ^ (n - 1) • y = 0) :
    IsEmpty J := by
  classical
  by_contra hJ
  obtain ⟨i⟩ := not_isEmpty_iff.mp hJ
  have hp : p.Prime := Fact.out
  -- the ring `R = k[t]/(t^(p^n))` and the unit `ζ = 1 + t` of order `p^n`
  let I : Ideal (Polynomial k) := Ideal.span {Polynomial.X ^ (p ^ n)}
  let R := Polynomial k ⧸ I
  let t : R := Ideal.Quotient.mk I Polynomial.X
  have ht (m : ℕ) : t ^ m = 0 ↔ p ^ n ≤ m := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton,
      pow_dvd_pow_iff Polynomial.X_ne_zero Polynomial.not_isUnit_X]
  have : Nontrivial R := by
    refine nontrivial_of_ne 1 0 fun h1 => ?_
    have := (ht 0).mp (by rw [pow_zero]; exact h1)
    exact (pow_pos hp.pos n).ne' (Nat.le_zero.mp this)
  have : CharP R p := charP_of_injective_algebraMap (algebraMap k R).injective p
  let ζ : R := 1 + t
  have hζ (m : ℕ) : ζ ^ (p ^ m) = 1 + t ^ (p ^ m) := by
    rw [add_pow_char_pow, one_pow]
  have hζn : ζ ^ (p ^ n) = 1 := by rw [hζ, (ht _).mpr le_rfl, add_zero]
  have hζn' : ζ ^ (p ^ (n - 1)) ≠ 1 := by
    rw [hζ, Ne, add_eq_left, ht]
    exact not_le.mpr (Nat.pow_lt_pow_right hp.one_lt (by omega))
  let u : Rˣ := Units.ofPowEqOne ζ (p ^ n) hζn (pow_ne_zero _ hp.ne_zero)
  -- the character `χ : m ↦ ζ^(m i)` of `(ℤ/p^n)^J`
  let χ0 : ZMod (p ^ n) →+ Additive Rˣ :=
    ZMod.lift (p ^ n) ⟨zmultiplesHom (Additive Rˣ) (Additive.ofMul u), by
      rw [zmultiplesHom_apply, natCast_zsmul, ← ofMul_pow]
      exact congrArg Additive.ofMul (Units.ext hζn)⟩
  let χ : Multiplicative (J → ZMod (p ^ n)) →* R := (Units.coeHom R).comp
    (AddMonoidHom.toMultiplicativeLeft (χ0.comp (Pi.evalAddMonoidHom (fun _ => ZMod (p ^ n)) i)))
  have hχ : χ (Multiplicative.ofAdd (Pi.single i 1)) = ζ := by
    have h1 : χ0 1 = Additive.ofMul u := by
      simp only [χ0]
      rw [← Int.cast_one, ZMod.lift_coe]
      simp
    simp [χ, h1, u]
  -- the point `z` of `μ_{p^n}^J` over `R` given by `χ`
  let M := Multiplicative (J → ZMod (p ^ n))
  let E : (M →* R) →* (specOver (algebraMap k R) ⟶ diagonalizableGroup k M) :=
    Spec.mapMulEquiv.toMonoidHom.comp (MonoidAlgebra.liftMulEquiv k R M).toMonoidHom
  have hE : Function.Injective E :=
    Spec.mapMulEquiv.injective.comp (MonoidAlgebra.liftMulEquiv k R M).injective
  let z : specOver (algebraMap k R) ⟶ diagonalizableGroup k M := E χ
  have hz : z ^ (p ^ (n - 1)) ≠ 1 := by
    intro hz1
    have h2 : χ ^ (p ^ (n - 1)) = 1 :=
      hE ((map_pow E χ _).trans (hz1.trans (map_one E).symm))
    apply hζn'
    have := congrArg (fun φ => φ (Multiplicative.ofAdd (Pi.single i 1))) h2
    simpa [MonoidHom.pow_apply, hχ] using this
  -- Frobenius kills `z`
  have hFz : specOverMap (f := algebraMap k R) (iterateFrobenius R p n) rfl ≫ z = 1 := by
    apply Over.OverMorphism.ext
    rw [Over.comp_left, Hom.one_def, Over.comp_left, one_spec_asOver_spec_left]
    change Spec.map (CommRingCat.ofHom (iterateFrobenius R p n)) ≫
        Spec.map (CommRingCat.ofHom (MonoidAlgebra.lift k R M χ).toRingHom) =
      Spec.map (CommRingCat.ofHom ((iterateFrobenius R p n).comp (algebraMap k R))) ≫
        Spec.map (CommRingCat.ofHom (Bialgebra.counitAlgHom k (MonoidAlgebra k M)).toRingHom)
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    congr 2
    apply MonoidAlgebra.ringHom_ext
    · intro r
      simp [Algebra.smul_def]
    · intro m
      have hm : m ^ (p ^ n) = 1 := by
        apply Multiplicative.toAdd.injective
        funext i'
        change (p ^ n) • m.toAdd i' = 0
        rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
      simp [iterateFrobenius_def, ← map_pow, hm]
  -- the bound gives `z^(p^(n-1)) ≫ e = 1`, and `e` is a monomorphism
  have hy := h R (algebraMap k R) (Additive.ofMul (z ≫ e)) (by
    change Additive.ofMul (specOverMap _ rfl ≫ z ≫ e) = 0
    rw [← Category.assoc, hFz, MonObj.one_comp]
    rfl)
  apply hz
  rw [← ofMul_pow, ← MonObj.pow_comp] at hy
  have hy' : (z ^ (p ^ (n - 1))) ≫ e = 1 ≫ e := by
    rw [MonObj.one_comp]
    exact Additive.ofMul.injective hy
  exact (cancel_mono e).mp hy'

/-- **A Frobenius bound forces `p`-rank zero** for an abelian variety `A` over an algebraically
closed field `k` of characteristic `p` (`splitlocal.tex`, lines 197–199: "the dual Frobenius
bound implies `p`-rank zero"; the kernel criterion of Lemma 2.2, `intnorms.tex`,
lines 113–126). Let `D ≥ 1`, and suppose that on the points over every `k`-algebra of
characteristic `p`, the kernel of the `D`-th iterate of relative Frobenius lies in `A[p^(D-1)]`.
Then `A(k)` has no nonzero point of order `p`. Indeed, if `A` has `p`-rank `f`, then `μ_{p^D}^f`
is a closed subgroup scheme of `A` (`Standard.exists_isClosedImmersion_multiplicativeTorsion`),
so `f = 0` (`isEmpty_of_frobeniusBound`). -/
theorem eq_one_of_pow_eq_one_of_frobeniusBound [IsAlgClosed k]
    (A : AbelianScheme (Spec (.of k))) {D : ℕ} (hD : 1 ≤ D)
    (h : ∀ (R : Type) [CommRing R] [CharP R p] (f : k →+* R) (y : GroupPoint A.toOver f),
      pointFrobenius A.toOver p D f y = 0 → p ^ (D - 1) • y = 0)
    (x : 𝟙_ (Over (Spec (.of k))) ⟶ A.toOver) (hx : x ^ p = 1) : x = 1 := by
  obtain ⟨r, hr⟩ := AV.card_pow_torsion_geometric A.toOver (𝟙 (Spec (.of k))) p
  have hr1 : Nat.card {y : 𝟙_ (Over (Spec (.of k))) ⟶ A.toOver // y ^ p = 1} = p ^ r := by
    have h1 := hr 1
    rw [pow_one] at h1
    exact h1
  obtain ⟨e, he, hec⟩ := Standard.exists_isClosedImmersion_multiplicativeTorsion p k A r hr1 D
  have : Mono e := Over.mono_of_mono_left e
  have hr0 : r = 0 := Fin.isEmpty_iff.mp (isEmpty_of_frobeniusBound p hD e h)
  rw [hr0, pow_zero] at hr1
  have : Subsingleton {y : 𝟙_ (Over (Spec (.of k))) ⟶ A.toOver // y ^ p = 1} :=
    (Nat.card_eq_one_iff_unique.mp hr1).1
  exact congrArg Subtype.val (Subsingleton.elim
    (⟨x, hx⟩ : {y : 𝟙_ (Over (Spec (.of k))) ⟶ A.toOver // y ^ p = 1}) ⟨1, one_pow p⟩)

/-! ### The fibre of an abelian scheme -/

section Fibre

open scoped CategoryTheory.Obj

variable {p} {S : Type} [CommRing S] {G : Over (Spec (.of S))} [GrpObj G] [IsCommMonObj G]
  [IsProper G.hom] [GeometricallyConnected G.hom] [Smooth G.hom] {j : S →+* k}

omit [CharP k p] in
/-- The kernel bound of Lemma 2.2 (`intnorms.tex`, lines 113–126) for `G` over the `k`-algebras
gives it for the fibre `X` of `G` at `j`: over `f : k →+* R`, the points of `X` are the points of
`G` over `f.comp j`, compatibly with Frobenius (`specOverMap_comp_fibrePointEquiv`). -/
theorem fibre_nsmul_eq_zero_of_pointFrobenius_eq_zero {D : ℕ}
    (h : ∀ (R : Type) [CommRing R] [CharP R p] (f : k →+* R) (x : GroupPoint G (f.comp j)),
      pointFrobenius G p D (f.comp j) x = 0 → p ^ (D - 1) • x = 0)
    {R : Type} [CommRing R] [CharP R p] (f : k →+* R)
    (y : GroupPoint (fibreAbelianScheme G j).toOver f)
    (hy : pointFrobenius (fibreAbelianScheme G j).toOver p D f y = 0) :
    p ^ (D - 1) • y = 0 := by
  have hx := h R f (Additive.ofMul (fibrePointEquiv (specOverCompIso j f) y.toMul)) (by
    change Additive.ofMul (specOverMap _ rfl ≫ fibrePointEquiv (specOverCompIso j f) y.toMul) = 0
    have hy' : specOverMap (f := f) (iterateFrobenius R p D) rfl ≫ y.toMul = 1 :=
      Additive.ofMul.injective hy
    rw [specOverMap_comp_fibrePointEquiv, hy', map_one]
    rfl)
  change Additive.ofMul (fibrePointEquiv (specOverCompIso j f) y.toMul ^ p ^ (D - 1)) = 0 at hx
  have hx' : fibrePointEquiv (specOverCompIso j f) (y.toMul ^ p ^ (D - 1)) = 1 := by
    rw [map_pow]
    exact Additive.ofMul.injective hx
  rw [MulEquiv.map_eq_one_iff] at hx'
  change Additive.ofMul (y.toMul ^ p ^ (D - 1)) = Additive.ofMul 1
  rw [hx']

omit [Fact p.Prime] [CharP k p] in
/-- If the fibre of `G` at `j` has no nonzero `k`-point of order `p`, then `G` has no nonzero
point of order `p` over `j`: the points of `G` over `j` are the `k`-points of the fibre. This is
the converse of `fibre_eq_one_of_pow_eq_one`. -/
theorem eq_zero_of_nsmul_eq_zero_of_fibre
    (hX : ∀ x : 𝟙_ (Over (Spec (.of k))) ⟶ (fibreAbelianScheme G j).toOver, x ^ p = 1 → x = 1)
    (x : GroupPoint G j) (hx : p • x = 0) : x = 0 := by
  have h1 := hX ((fibrePointEquiv (specOverUnitIso j)).symm (Additive.toMul x)) (by
    rw [← map_pow, MulEquiv.symm_apply_eq, map_one]
    exact congrArg Additive.toMul hx)
  rw [MulEquiv.symm_apply_eq, map_one] at h1
  exact congrArg Additive.ofMul h1

end Fibre

end SectionConjecture

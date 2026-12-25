import OAI.AlgebraicGeometry.Picard.Homomorphisms.Verschiebung
import OAI.AlgebraicGeometry.Picard.Homomorphisms.AbelianSchemes
import SectionConjecture.AbelianVarieties.FrobeniusKernelDual

/-!
# Verschiebung on the `p`-torsion of an abelian variety of `p`-rank zero

Draft §2, Lemma 2.2 (`intnorms.tex`, lines 113–126). For an abelian scheme `A` over a perfect
field `k` of characteristic `p`, `abelianFrobeniusTwist p k A` is the Frobenius twist `A^{(p)}`,
the base change along the absolute Frobenius of `Spec k`, and
`iterateVerschiebung p k n A : A^{(p^n)} ⟶ A` is the iterated Verschiebung
`V^n = V_A ∘ V_{A^{(p)}} ∘ ⋯ ∘ V_{A^{(p^(n-1))}}` (van der Geer–Moonen, *Abelian varieties*,
(5.21)).

* `exists_iterateVerschiebung_eq_one`: over an algebraically closed field, if `A` has no
  nonzero `k`-point of order `p`, then some `V^N` with `N ≥ 1` kills the `p`-torsion of
  `A^{(p^N)}`.

The draft uses the dual form of this result: `F^D` kills the `p`-torsion of the dual abelian
variety. By Cartier duality the two forms are equivalent.

Searched Mathlib, TauCeti and openai/math. openai/math constructs the relative Frobenius and the
Verschiebung of a smooth commutative group scheme over a perfect field, with `F ≫ V = [p]` and
`V ≫ F = [p]` (`Picard/Homomorphisms/Frobenius.lean`, `Verschiebung.lean`). It has finite
commutative group schemes given by Hopf algebras, with their Cartier duals
(`GroupSchemes/Cartier.lean`), and dual abelian schemes only as given data
(`Picard/Homomorphisms/Polarizations.lean`). It has no comparison of `A[p]` with the Cartier dual
of `Aᵗ[p]`, no `p`-rank, and no nilpotence of Verschiebung. Mathlib has Verschiebung only for
Witt vectors. TauCeti has the relative Frobenius of Weierstrass curves
(`AlgebraicGeometry/EllipticCurve/Isogeny/RelativeFrobenius/`), but no Verschiebung.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory
open scoped MonObj CategoryTheory.Obj
open OAI.AlgebraicGeometry.Picard.Homomorphisms
open OAI.AlgebraicGeometry.Picard.Homomorphisms.AbelianSchemes.Construction (AbelianScheme)

namespace SectionConjecture.Standard

section Twist

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [PerfectRing k p]

/-- The Frobenius twist `A^{(p)}` of an abelian scheme over `Spec k`: its base change along the
absolute Frobenius of `Spec k` (`Frobenius.Construction.frobeniusTwist`), with the induced group
structure. -/
abbrev abelianFrobeniusTwist (A : AbelianScheme (Spec (.of k))) : AbelianScheme (Spec (.of k)) where
  toOver := Frobenius.Construction.frobeniusTwist p Fact.out
    (Affine.Construction.prime_eq_zero_spec p k (CharP.cast_eq_zero k p)) A.toOver
  group := Group.Construction.frobeniusTwist_grp p Fact.out _ A.toOver
  commutative := inferInstanceAs (IsCommMonObj ((Over.pullback
    (Frobenius.Construction.absoluteFrobenius p Fact.out (Spec (.of k))
      (Affine.Construction.prime_eq_zero_spec p k (CharP.cast_eq_zero k p)))).obj A.toOver))
  proper := inferInstanceAs (IsProper (Limits.pullback.snd A.toOver.hom _))
  smooth := inferInstanceAs (Smooth (Limits.pullback.snd A.toOver.hom _))
  connected := inferInstanceAs (GeometricallyConnected (Limits.pullback.snd A.toOver.hom _))

/-- The iterated Verschiebung `V^n = V_A ∘ V_{A^{(p)}} ∘ ⋯ ∘ V_{A^{(p^(n-1))}} : A^{(p^n)} → A`
(van der Geer–Moonen, *Abelian varieties*, (5.21)). -/
def iterateVerschiebung : (n : ℕ) → (A : AbelianScheme (Spec (.of k))) →
    ((abelianFrobeniusTwist p k)^[n] A).toOver ⟶ A.toOver
  | 0, _ => 𝟙 _
  | n + 1, A => iterateVerschiebung n (abelianFrobeniusTwist p k A) ≫
      Verschiebung.Construction.verschiebung p k A.toOver

end Twist

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [IsAlgClosed k]

/-- **Standard result.** Verschiebung is nilpotent on the `p`-torsion of an abelian variety of
`p`-rank zero. Let `A` be an abelian variety over an algebraically closed field `k` of
characteristic `p` with no nonzero `k`-point of order `p`, that is, of `p`-rank `0`
(van der Geer–Moonen, *Abelian varieties*, (5.22)–(5.23)). Then for some `N ≥ 1` the iterated
Verschiebung `V^N : A^{(p^N)} → A` kills the `p`-torsion subgroup scheme of `A^{(p^N)}`, tested
here on points with values in every `k`-scheme `T`. Lemma 2.2 of the draft (`intnorms.tex`,
lines 113–122) uses the dual form: `F^D` kills the `p`-torsion of the dual abelian variety.

Proof, with references to van der Geer–Moonen: a polarization makes the dual `Aᵗ` isogenous to
`A`, so `Aᵗ` also has `p`-rank `0` ((5.22)). Over the algebraically closed field `k`, a finite
group scheme without nonzero `k`-points is connected ((4.45)), and `Aᵗ[p]` is the Cartier dual
of `A[p]` ((7.17)). Hence `A[p]` is local-local ((4.42)). The augmentation ideal `I` of the
connected group scheme `Aᵗ[p]`, of rank `p^n` ((4.47)), satisfies `I^(p^n) = 0`
(Exercise (4.4)(ii)), so `F^n` kills `Aᵗ[p]`. By (5.19)(ii) `V_{A[p]}` is the Cartier dual of
`F_{Aᵗ[p]}`, so `V^n` kills `A[p]`. Verschiebung commutes with the inclusion `A[p] ⊆ A` and
with Frobenius twists ((5.18), (5.21)). For the duality of `F` and `V` on abelian varieties see
also (7.34) and Mumford, *Abelian varieties*, §15 (cited at `intnorms.tex`, line 119). In
terms of the covariant Dieudonné module, `p`-rank `0` means `V^g D(A[p]) = 0`: R. Pries,
*A short guide to p-torsion of abelian varieties in characteristic p*, Contemp. Math. 463
(2008), §2.1–2.2.

The map `Verschiebung.Construction.verschiebung` of openai/math is the unique homomorphism `V`
with `F ≫ V = [p]` (`Verschiebung.Construction.exists_unique_verschiebung`), so it is the
Verschiebung of van der Geer–Moonen (5.18)–(5.20). Searched Mathlib, TauCeti and openai/math:
openai/math has `F`, `V` and `F ≫ V = [p]` for smooth commutative group schemes over a perfect
field, but no `p`-rank, no comparison of `A[p]` with the Cartier dual of `Aᵗ[p]`, and no
nilpotence of `V` (details in the module docstring). This needs further decomposition. -/
theorem exists_iterateVerschiebung_eq_one (A : AbelianScheme (Spec (.of k)))
    (hA : ∀ x : 𝟙_ (Over (Spec (.of k))) ⟶ A.toOver, x ^ p = 1 → x = 1) :
    ∃ N : ℕ, 0 < N ∧ ∀ (T : Over (Spec (.of k)))
      (y : T ⟶ ((abelianFrobeniusTwist p k)^[N] A).toOver),
      y ^ p = 1 → y ≫ iterateVerschiebung p k N A = 1 := by
  have hS := Affine.Construction.prime_eq_zero_spec p k (CharP.cast_eq_zero k p)
  -- `Aᵗ` has `p`-rank zero, so `F^N` kills `Aᵗ[p]`, so `p^(N-1)` kills `Ker F^N` on `A`.
  obtain ⟨D⟩ := nonempty_dualData k A
  let Av : AbelianScheme (Spec (.of k)) := { toOver := D.abelian }
  have hAv : ∀ x : 𝟙_ (Over (Spec (.of k))) ⟶ Av.toOver, x ^ p = 1 → x = 1 := by
    obtain ⟨f, hfm, hff, hfs⟩ := exists_isogeny_dualData k A D
    have hone : Nat.card (powMonoidHom p :
        (Over.mk (𝟙 (Spec (.of k))) ⟶ A.toOver) →* _).ker = 1 :=
      Nat.card_eq_one_iff_unique.mpr ⟨⟨fun a b => Subtype.ext ((hA _ a.2).trans (hA _ b.2).symm)⟩,
        ⟨⟨1, one_pow _⟩⟩⟩
    have : Finite (powMonoidHom p : (Over.mk (𝟙 (Spec (.of k))) ⟶ A.toOver) →* _).ker :=
      Nat.finite_of_card_ne_zero (hone ▸ one_ne_zero)
    have h := (Nat.card_eq_one_iff_unique.mp
      ((UnbundledIsogenyCount.Construction.isogeny_torsion_card_unbundled f p).symm.trans hone)).1
    intro x hx
    exact congrArg Subtype.val (Subsingleton.elim (α := (powMonoidHom p :
      (Over.mk (𝟙 (Spec (.of k))) ⟶ D.abelian) →* _).ker) ⟨x, hx⟩ ⟨1, one_pow _⟩)
  obtain ⟨N, hN, hF⟩ := exists_absoluteFrobeniusPow_kills_pTorsion p k Av hAv
  have hK := AV.pow_eq_one_of_absoluteFrobenius_pow_of_dual p k A D N hF
  -- The iterated relative Frobenius `F^n : B → B^{(p^n)}`.
  let rF : ∀ B : AbelianScheme (Spec (.of k)), B.toOver ⟶ (abelianFrobeniusTwist p k B).toOver :=
    fun B => Frobenius.Construction.relativeFrobenius p Fact.out hS B.toOver
  let F : ∀ (n : ℕ) (B : AbelianScheme (Spec (.of k))),
      B.toOver ⟶ ((abelianFrobeniusTwist p k)^[n] B).toOver := fun n =>
    Nat.rec (motive := fun n => ∀ B : AbelianScheme (Spec (.of k)),
        B.toOver ⟶ ((abelianFrobeniusTwist p k)^[n] B).toOver)
      (fun B => 𝟙 _) (fun n ih B => rF B ≫ ih (abelianFrobeniusTwist p k B)) n
  have hrFmon : ∀ B, IsMonHom (rF B) := fun B =>
    Group.Construction.relativeFrobenius_isMonHom p Fact.out hS B.toOver
  have hFs : ∀ n B, F (n + 1) B = rF B ≫ F n (abelianFrobeniusTwist p k B) := fun _ _ => rfl
  have hFmon : ∀ n B, IsMonHom (F n B) := by
    intro n
    induction n with
    | zero => intro B; exact inferInstanceAs (IsMonHom (𝟙 _))
    | succ n ih =>
      intro B
      have := ih (abelianFrobeniusTwist p k B)
      have := hrFmon B
      rw [hFs]
      exact instIsMonHomComp (rF B) (F n (abelianFrobeniusTwist p k B))
  have hFV : ∀ n B, F n B ≫ iterateVerschiebung p k n B = (𝟙 B.toOver) ^ (p ^ n) := by
    intro n
    induction n with
    | zero => intro B; exact (Category.comp_id _).trans (pow_one _).symm
    | succ n ih =>
      intro B
      change (rF B ≫ F n _) ≫ (iterateVerschiebung p k n _ ≫
        Verschiebung.Construction.verschiebung p k B.toOver) = _
      rw [Category.assoc, ← Category.assoc (F n _), ih, MonObj.pow_comp, Category.id_comp,
        MonObj.comp_pow, Verschiebung.Construction.frobenius_comp_verschiebung, ← pow_mul,
        ← pow_succ']
  have hFprop : ∀ n B, Flat (F n B).left ∧ Surjective (F n B).left ∧
      QuasiCompact (F n B).left := by
    intro n
    induction n with
    | zero => intro B; exact ⟨inferInstanceAs (Flat (𝟙 _)), inferInstanceAs (Surjective (𝟙 _)),
        inferInstanceAs (QuasiCompact (𝟙 _))⟩
    | succ n ih =>
      intro B
      obtain ⟨h1, h2, h3⟩ := ih (abelianFrobeniusTwist p k B)
      have f1 : Flat (rF B).left :=
        OAI.AlgebraicGeometry.Picard.Homomorphisms.Smooth.Construction.relativeFrobenius_smooth_flat
          p Fact.out hS B.toOver
      have f2 : Surjective (rF B).left :=
        Properties.Construction.relativeFrobenius_surjective p Fact.out hS B.toOver
      have f3 : IsFinite (rF B).left :=
        Properties.Construction.relativeFrobenius_finite p Fact.out hS B.toOver
      rw [hFs, Over.comp_left]
      exact ⟨@Flat.comp _ _ _ _ _ f1 h1, ⟨h2.surj.comp f2.surj⟩,
        @quasiCompact_comp _ _ _ _ _ inferInstance h3⟩
  -- A point killed by `F^n` is killed by the absolute Frobenius `Frob^n`.
  have hnat : ∀ (X Y : Over (Spec (.of k))) (f : X.left ⟶ Y.left) (n : ℕ),
      absoluteFrobeniusPow p k X n ≫ f = f ≫ absoluteFrobeniusPow p k Y n := by
    intro X Y f n
    induction n with
    | zero => exact (Category.id_comp f).trans (Category.comp_id f).symm
    | succ n ih =>
      change (_ ≫ absoluteFrobeniusPow p k X n) ≫ f = f ≫ (_ ≫ absoluteFrobeniusPow p k Y n)
      rw [Category.assoc, ih, ← Category.assoc, ← Category.assoc,
        Frobenius.Construction.absoluteFrobenius_naturality]
  have hFrob : ∀ n B (T : Over (Spec (.of k))) (x : T ⟶ B.toOver), x ≫ F n B = 1 →
      x.left ≫ absoluteFrobeniusPow p k B.toOver n =
        (1 : T ⟶ B.toOver).left ≫ absoluteFrobeniusPow p k B.toOver n := by
    intro n
    induction n with
    | zero => intro B T x hx; rw [show x = 1 from (Category.comp_id x).symm.trans hx]
    | succ n ih =>
      intro B T x hx
      have e : (rF B).left ≫ Limits.pullback.fst B.toOver.hom
          (Frobenius.Construction.absoluteFrobenius p Fact.out (Spec (.of k)) hS) =
            Frobenius.Construction.absoluteFrobenius p Fact.out B.toOver.left
              (Frobenius.Construction.prime_eq_zero_of_map p hS B.toOver.hom) :=
        Frobenius.Construction.relativeFrobenius_comp_fst p Fact.out hS B.toOver
      have key : absoluteFrobeniusPow p k B.toOver (n + 1) = (rF B).left ≫
          absoluteFrobeniusPow p k (abelianFrobeniusTwist p k B).toOver n ≫
            Limits.pullback.fst B.toOver.hom (Frobenius.Construction.absoluteFrobenius p Fact.out
              (Spec (.of k)) hS) := by
        calc absoluteFrobeniusPow p k B.toOver (n + 1)
            = ((rF B).left ≫ Limits.pullback.fst B.toOver.hom
                (Frobenius.Construction.absoluteFrobenius p Fact.out (Spec (.of k)) hS)) ≫
                  absoluteFrobeniusPow p k B.toOver n := by rw [e]; rfl
          _ = _ := by
            refine (Category.assoc _ _ _).trans ?_
            exact congrArg ((rF B).left ≫ ·) (hnat (abelianFrobeniusTwist p k B).toOver B.toOver
              (Limits.pullback.fst B.toOver.hom (Frobenius.Construction.absoluteFrobenius p
                Fact.out (Spec (.of k)) hS)) n).symm
      have h := ih (abelianFrobeniusTwist p k B) T (x ≫ rF B) (by rw [Category.assoc]; exact hx)
      have := hrFmon B
      have h1 : (1 : T ⟶ (abelianFrobeniusTwist p k B).toOver) = (1 : T ⟶ B.toOver) ≫ rF B :=
        (MonObj.one_comp _).symm
      rw [h1] at h
      have h' := congrArg (· ≫ Limits.pullback.fst B.toOver.hom
        (Frobenius.Construction.absoluteFrobenius p Fact.out (Spec (.of k)) hS)) h
      simp only [Over.comp_left, Category.assoc] at h'
      rw [key]
      exact h'
  -- Descent along `F^N`: write a point of `A^{(p^N)}[p]` locally as `F^N z`.
  refine ⟨N, hN, fun T y hy => ?_⟩
  obtain ⟨hfl, hsu, hqc⟩ := hFprop N A
  have := hFmon N A
  let P : Over (Spec (.of k)) := Over.mk (Limits.pullback.fst y.left (F N A).left ≫ T.hom)
  let π : P ⟶ T := Over.homMk (Limits.pullback.fst y.left (F N A).left) rfl
  let z : P ⟶ A.toOver := Over.homMk (Limits.pullback.snd y.left (F N A).left) (by
    change Limits.pullback.snd _ _ ≫ A.toOver.hom = Limits.pullback.fst _ _ ≫ T.hom
    rw [← Over.w (F N A), ← Category.assoc, ← Limits.pullback.condition, Category.assoc,
      Over.w y])
  have hπz : π ≫ y = z ≫ F N A := Over.OverMorphism.ext Limits.pullback.condition
  have : Flat π.left := inferInstanceAs (Flat (Limits.pullback.fst y.left (F N A).left))
  have : Surjective π.left :=
    inferInstanceAs (Surjective (Limits.pullback.fst y.left (F N A).left))
  have : QuasiCompact π.left :=
    inferInstanceAs (QuasiCompact (Limits.pullback.fst y.left (F N A).left))
  have : EffectiveEpi π := GroupDescent.Construction.effectiveEpi_over_of_fpqc π
  have hzF : (z ^ p) ≫ F N A = 1 := by
    rw [MonObj.pow_comp, ← hπz, ← MonObj.comp_pow, hy, MonObj.comp_one]
  have hz : (z ^ p) ^ (p ^ (N - 1)) = 1 := hK P (z ^ p) (hFrob N A P (z ^ p) hzF)
  rw [← pow_mul, ← pow_succ', Nat.sub_add_cancel hN] at hz
  apply (cancel_epi π).mp
  rw [← Category.assoc, hπz, Category.assoc, hFV, MonObj.comp_pow, Category.comp_id, hz,
    MonObj.comp_one]

end SectionConjecture.Standard

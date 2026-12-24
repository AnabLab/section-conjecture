import SectionConjecture.PartI.NormalizedAbel
import SectionConjecture.PartI.CoverTransition
import SectionConjecture.PartI.SpecialFibrePoints

/-!
# Normalized Abel points along the tower of covers

For a tower `𝒞 : CoverTower f p` of covers `C_n → X` over `K`, an algebraically closed field
`k/K`, and compatible embeddings `ι_n : K(C_n) → k` of the function fields, fix one function `x`
on the base curve `X`, transcendental over `K`. The normalized Abel points
`b_n = normalizedAbel (𝒞.𝒥 n) (𝒞.ηC n) _ ι_n x` of the levels (`PartI/NormalizedAbel.lean`) have
the three properties that the proof of Theorem 7.5 (cuttest.tex, `eq:mv`, and l.64–70) asks of the
generic values of the levels (`CoverTower.exists_normalizedAbel`):
* each is a nonzero multiple of a generic Abel value at a point over `K̄`, up to a point of
  `J_n(K̄)` (`exists_normalizedAbel_eq`);
* each is fixed by the automorphisms of `k` over `K` that fix `ι_n(K(C_n))`
  (`map_normalizedAbel`);
* for `m ≤ n`, the pushforward along the transition map `C_n → C_m` carries `b_n` to
  `[K(C_n) : K(C_m)] · b_m` (`homPoint_pushforward_normalizedAbel`).

Here the Abel points are taken with values in the fraction field of `k ⊗_K K(C_n)`, a domain
because `C_n` is geometrically integral (`SmoothProjCurve.isDomain_tensor`).
-/

noncomputable section

namespace SectionConjecture

open AlgebraicGeometry CategoryTheory SAV ConstantExtension
open scoped TensorProduct

variable {K F : Type} [Field K] [Field F] [Algebra K F]

namespace CoverTower

variable {f : GK K F → Pi1 K F} {p : ℕ} [Fact p.Prime]

/-- **Normalized Abel points of the levels of the tower, and their norms** (cuttest.tex,
`eq:mv`, and l.64–70). Let `ι_n : K(C_n) → k` be embeddings into an algebraically closed field,
compatible with the inclusions `K(C_m) ⊆ K(C_n)`, and let every `K(C_n)` be finite over `F = K(X)`.
Then there are points `b_n ∈ J_n(k)` such that
* `b_n = m • AJ_{η_n}(κ q) + κ(t)` along `ι_n`, with `m ≠ 0`, `q ∈ C_n(K̄)`, `κ : K̄ → k` and
  `t ∈ J_n(K̄)`;
* `σ(b_n) = b_n` for every `σ ∈ Aut(k/K)` with `σ ∘ ι_n = ι_n`;
* for `m ≤ n` there are a homomorphism `h : J_n → J_m` (the pushforward along the transition map
  `C_n → C_m`) and `d ≠ 0` (the degree `[K(C_n) : K(C_m)]`) with `h(b_n) = d • b_m`.

Proof: `b_n` is the normalized Abel point of `(ι_n, x)` for one function `x ∈ F` transcendental
over `K` (there is one, as `F` is a function field over `K`:
`SmoothProjCurve.isFunctionField_of_flat_mono`). The three properties are
`exists_normalizedAbel_eq`, `map_normalizedAbel` and `homPoint_pushforward_normalizedAbel`
along `CoverTower.transition`. -/
theorem exists_normalizedAbel [PerfectField K] (𝒞 : CoverTower f p) (k : Type) [Field k]
    [Algebra K k] [IsAlgClosed k] (hfin : ∀ n, FiniteDimensional F (coverField f p n))
    (ι : ∀ n, coverField f p n →ₐ[K] k)
    (hι : ∀ m n (h : m ≤ n), (ι n).comp (fieldInclusion f p h) = ι m) :
    ∃ b : ∀ n, (ofTC (𝒞.𝒥 n).J).Point k,
      (∀ n, ∃ (m : ℤ) (_ : m ≠ 0) (q : spec K (AlgebraicClosure K) ⟶ (𝒞.C n).toOver)
        (κ : AlgebraicClosure K →ₐ[K] k) (t : (ofTC (𝒞.𝒥 n).J).Point (AlgebraicClosure K)),
        b n = m • abelValue (ofTC (𝒞.𝒥 n).J) ((𝒞.𝒥 n).genericAbel (𝒞.ηC n)) (ι n)
          (specMap κ ≫ q) + (ofTC (𝒞.𝒥 n).J).map κ t) ∧
      (∀ n (σ : k ≃ₐ[K] k), σ.toAlgHom.comp (ι n) = ι n →
        (ofTC (𝒞.𝒥 n).J).map σ.toAlgHom (b n) = b n) ∧
      ∀ m n, m ≤ n → ∃ (h : (ofTC (𝒞.𝒥 n).J).sch ⟶ (ofTC (𝒞.𝒥 m).J).sch) (_ : IsMonHom h)
        (d : ℕ), d ≠ 0 ∧ AV.homPoint h k (b n) = d • b m := by
  -- one function on `X`, transcendental over `K`
  obtain ⟨x, hx⟩ :=
    (𝒞.X.isFunctionField_of_flat_mono 𝒞.ηX ⟨𝒞.flat_ηX, 𝒞.mono_ηX⟩).exists_transcendental
  have hx0 : x ≠ 0 := fun h ↦ hx (h ▸ isAlgebraic_zero)
  let xn (n : ℕ) : (coverField f p n)ˣ :=
    Units.map (algebraMap F (coverField f p n) : F →* coverField f p n) (Units.mk0 x hx0)
  have hxn (n : ℕ) : Transcendental K ((xn n : coverField f p n)) :=
    (transcendental_algebraMap_iff (algebraMap F (coverField f p n)).injective).mpr hx
  -- the fraction fields of `k ⊗_K K(C_n)`
  have hdom (n : ℕ) : IsDomain (k ⊗[K] coverField f p n) :=
    SmoothProjCurve.isDomain_tensor (𝒞.C n) (𝒞.ηC n) (𝒞.flat_ηC n) (𝒞.mono_ηC n) k
  have hL (n : ℕ) : letI := hdom n
      TauCeti.IsFunctionField k (FractionRing (k ⊗[K] coverField f p n)) :=
    letI := hdom n
    SmoothProjCurve.isFunctionField_tensor (𝒞.C n) (𝒞.ηC n) (𝒞.flat_ηC n) (𝒞.mono_ηC n) k _
  let b (n : ℕ) : (ofTC (𝒞.𝒥 n).J).Point k :=
    letI := hdom n
    normalizedAbel (𝒞.𝒥 n) (𝒞.ηC n) (hL n) (ι n) (xn n)
  refine ⟨b, fun n ↦ ?_, fun n σ hσ ↦ ?_, fun m n hmn ↦ ?_⟩
  · let := hdom n
    exact exists_normalizedAbel_eq (𝒞.𝒥 n) (𝒞.ηC n) (𝒞.flat_ηC n) (𝒞.mono_ηC n) (hL n) (ι n)
      (xn n) (hxn n)
  · let := hdom n
    exact map_normalizedAbel (𝒞.𝒥 n) (𝒞.ηC n) (hL n) (ι n) (xn n) σ hσ
  · -- the inclusion `K(C_m) ⊆ K(C_n)`, as an algebra
    let : Algebra (coverField f p m) (coverField f p n) :=
      (fieldInclusion f p hmn).toRingHom.toAlgebra
    have : IsScalarTower K (coverField f p m) (coverField f p n) :=
      .of_algebraMap_eq fun c ↦ ((fieldInclusion f p hmn).commutes c).symm
    have : IsScalarTower F (coverField f p m) (coverField f p n) :=
      .of_algebraMap_eq fun _ ↦ rfl
    have := hfin n
    have : FiniteDimensional (coverField f p m) (coverField f p n) :=
      FiniteDimensional.right F (coverField f p m) (coverField f p n)
    have hinc : IsScalarTower.toAlgHom K (coverField f p m) (coverField f p n) =
        fieldInclusion f p hmn := AlgHom.ext fun _ ↦ rfl
    have hπ : 𝒞.ηC n ≫ 𝒞.transition hmn =
        specMap (IsScalarTower.toAlgHom K (coverField f p m) (coverField f p n)) ≫ 𝒞.ηC m := by
      rw [hinc]
      exact 𝒞.ηC_transition hmn
    have hxmn : Units.map (algebraMap (coverField f p m) (coverField f p n) :
        coverField f p m →* coverField f p n) (xn m) = xn n := Units.ext rfl
    let := hdom m
    let := hdom n
    refine ⟨TauCeti.AlgebraicGeometry.AbelianVariety.Hom.toOverHom
      ((𝒞.𝒥 n).pushforward (𝒞.𝒥 m) (𝒞.transition hmn)), inferInstance,
      Module.finrank (coverField f p m) (coverField f p n), Module.finrank_pos.ne', ?_⟩
    have h := homPoint_pushforward_normalizedAbel (k := k) (𝒞.𝒥 m) (𝒞.𝒥 n) (𝒞.transition hmn)
      (𝒞.ηC m) (𝒞.flat_ηC m) (𝒞.mono_ηC m) (𝒞.ηC n) (𝒞.flat_ηC n) (𝒞.mono_ηC n) hπ (hL m)
      (hL n) (ι n) (xn m)
    rw [hxmn, hinc, hι] at h
    exact h

end CoverTower

end SectionConjecture

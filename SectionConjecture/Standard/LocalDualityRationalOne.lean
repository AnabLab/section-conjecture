import Mathlib.FieldTheory.AbsoluteGaloisGroup
import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.NumberTheory.Padics.PadicNumbers
import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Cohomology
import SectionConjecture.Standard.LocalDualityLatticeOne

/-!
# Local Tate duality in degree one, rationally

Let `k` be a finite extension of `ℚ_ℓ` and `H = G_L` an open subgroup of `G_k`, for a finite
extension `L` of `k`. For finite dimensional continuous `ℚ_p`-representations `W`, `W'` of `G_L`
(`p` may equal `ℓ`) with a perfect pairing `W × W' → ℚ_p(1)`, local Tate duality says that the cup
product `H¹(L, W) × H¹(L, W') → H²(L, ℚ_p(1)) ≅ ℚ_p` is perfect. In particular a nonzero class of
`H¹(L, W)` pairs nontrivially with some class of `H¹(L, W')`
(`exists_cup_ne_zero_of_cyclotomic_pairing`).

The draft uses this for `W = W' = V_p J`, the rational Tate module of the Jacobian of a curve over
`L`, with its Weil pairing (draft §5, splitglobal.tex l.340–342, "The middle piece is
`H¹(L_{j,w}, V_p J_n)` with its local Tate pairing. The canonical polarization identifies the
dual."), in `exists_cup_ne_zero_of_resGeomTwist_eq_zero` (`PartI/LocalPDOpen.lean`).
-/

namespace SectionConjecture.Standard

open TauCeti

/-- **Standard result.** Local Tate duality in degree one, for `ℚ_p`-coefficients. Let `k` be a
finite extension of `ℚ_ℓ`, `H` an open subgroup of `G_k` (the absolute Galois group of a finite
extension `L` of `k`), and `W`, `W'` finite dimensional continuous `ℚ_p`-representations of `H`,
for primes `ℓ` and `p`, possibly equal. Let `C` be a representation of `H` on a line, on which
`h` acts by the `p`-adic cyclotomic character `χ(h)` (through `c : C ≅ ℚ_p`), so `C ≅ ℚ_p(1)`,
and `B : W × W' → C` an equivariant pairing that is nondegenerate on both sides, so that
`W' ≅ Hom(W, ℚ_p(1))`. Then every nonzero class of `H¹(H, W)` has nonzero cup product along `B`
with some class of `H¹(H, W')`.

The cup product `H¹(L, W) × H¹(L, W') → H²(L, ℚ_p(1)) ≅ ℚ_p` is perfect. For finite coefficients
this is J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Springer,
2008, Theorem 7.2.6, J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., Corollary I.2.3, and
J.-P. Serre, *Galois Cohomology*, Ch. II, §5.2, Theorem 2. For `ℚ_p`-coefficients choose an
`H`-stable lattice `T ⊆ W` and let `T' ⊆ W'` be the lattice of `w'` with `c (B T w') ⊆ ℤ_p`; then
`B` induces perfect pairings `T/p^m × T'/p^m → μ_{p^m}`. The groups `H^i(L, T/p^m)` are finite,
so `H^i(L, T) = lim H^i(L, T/p^m)`, the limit pairing is perfect modulo torsion, and
`H^i(L, W) = H^i(L, T) ⊗ ℚ` (NSW Corollary 2.7.6; U. Jannsen, *Continuous étale cohomology*,
Math. Ann. 280 (1988), 207–245, §2–3; J. Tate, *Relations between `K₂` and Galois cohomology*,
Invent. Math. 36 (1976), 257–274, §2).

Searched Mathlib, TauCeti and openai/math for a Lean proof: none has local Tate duality with
`ℚ_p`-coefficients. This project proves it for finite coefficients over `G_L` for a local field
`L` (`Standard.eq_zero_of_forall_inv_cup_eq_zero`, `Standard/TateDuality.lean`, from TauCeti's
Tate duality in `Standard/FiniteLocalDualityOne.lean`), and states the degree-two vanishing with
`ℚ_p`-coefficients (`Standard.subsingleton_continuousCohomology_two_of_hom_cyclotomic_eq_zero`,
`Standard/LocalDualityRational.lean`). This needs further decomposition. -/
theorem exists_cup_ne_zero_of_cyclotomic_pairing (ℓ : ℕ) [Fact ℓ.Prime]
    (k : Type) [Field k] [Algebra ℚ_[ℓ] k] [FiniteDimensional ℚ_[ℓ] k] (p : ℕ) [Fact p.Prime]
    (H : Subgroup (Field.absoluteGaloisGroup k))
    (hH : IsOpen (H : Set (Field.absoluteGaloisGroup k)))
    (W W' C : TopRep.{0} ℚ_[p] H) [FiniteDimensional ℚ_[p] W.V] [T2Space W.V]
    [FiniteDimensional ℚ_[p] W'.V] [T2Space W'.V]
    (hWc : Continuous fun x : H × W.V ↦ W.ρ x.1 x.2)
    (hW'c : Continuous fun x : H × W'.V ↦ W'.ρ x.1 x.2)
    (c : C.V ≃L[ℚ_[p]] ℚ_[p])
    (hc : ∀ (h : H) (z : C.V), c (C.ρ h z) =
      (((cyclotomicCharacter (AlgebraicClosure k) p
        (AlgEquiv.toRingEquiv (h : Field.absoluteGaloisGroup k)) : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) *
          c z)
    (B : TopPairing W W' C) (hl : ∀ v, (∀ w, B.bil v w = 0) → v = 0)
    (hr : ∀ w, (∀ v, B.bil v w = 0) → w = 0)
    (x : continuousCohomology 1 W) (hx : x ≠ 0) :
    ∃ y : continuousCohomology 1 W', B.cup 1 1 x y ≠ 0 := by
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap ℚ_[ℓ] k).injective
  obtain ⟨L, _, _, _, e, he⟩ := exists_galoisEquiv_of_isOpen p k H hH
  let : Algebra ℚ_[ℓ] L := ((algebraMap k L).comp (algebraMap ℚ_[ℓ] k)).toAlgebra
  have : IsScalarTower ℚ_[ℓ] k L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : FiniteDimensional ℚ_[ℓ] L := Module.Finite.trans k L
  let := TauCeti.finiteExtensionValuativeRel ℚ_[ℓ] L
  let := TauCeti.finiteExtensionNormedFieldTopology ℚ_[ℓ] L
  have := TauCeti.finiteExtension_isNonarchimedeanLocalField ℚ_[ℓ] L
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ_[ℓ] L).injective
  let φ : Field.absoluteGaloisGroup L →ₜ* H := ContinuousMonoidHom.toContinuousMonoidHom e
  let W₁ := TopRep.res (φ : Field.absoluteGaloisGroup L →* H) W
  let W₁' := TopRep.res (φ : Field.absoluteGaloisGroup L →* H) W'
  let C₁ := TopRep.res (φ : Field.absoluteGaloisGroup L →* H) C
  have : FiniteDimensional ℚ_[p] W₁.V := inferInstanceAs (FiniteDimensional ℚ_[p] W.V)
  have : T2Space W₁.V := inferInstanceAs (T2Space W.V)
  have : FiniteDimensional ℚ_[p] W₁'.V := inferInstanceAs (FiniteDimensional ℚ_[p] W'.V)
  have : T2Space W₁'.V := inferInstanceAs (T2Space W'.V)
  let B₁ : TopPairing W₁ W₁' C₁ :=
    { bil := B.bil
      cont := B.cont
      equivariant := fun g ↦ B.equivariant (φ g) }
  have hc₁ (g : Field.absoluteGaloisGroup L) (z : C₁.V) :
      c (C₁.ρ g z) = ((LatticeLevels.cyclo p L g : ℤ_[p]) : ℚ_[p]) * c z := by
    rw [LatticeLevels.cyclo_apply, he]
    exact hc (e g) z
  have hW := bijective_map_res e W 1
  have hW' := bijective_map_res e W' 1
  obtain ⟨y₁, hy₁⟩ := LatticeLevels.exists_cup_ne_zero_of_cyclo W₁ W₁' C₁
    (hWc.comp ((e.continuous.comp continuous_fst).prodMk continuous_snd))
    (hW'c.comp ((e.continuous.comp continuous_fst).prodMk continuous_snd)) c hc₁ B₁ hl hr _
    fun h ↦ hx (hW.1 (h.trans (map_zero _).symm))
  obtain ⟨y, rfl⟩ := hW'.2 y₁
  refine ⟨y, fun h0 ↦ hy₁ ?_⟩
  open CategoryTheory in
  rw [← TopPairing.cup_map B B₁ φ (𝟙 _) (𝟙 _) (𝟙 _) (fun _ _ ↦ rfl) 1 1 x y, h0, map_zero]

end SectionConjecture.Standard

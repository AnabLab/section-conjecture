import SectionConjecture.PartI.MetroComparison
import SectionConjecture.PartI.RetainedComparison
import SectionConjecture.PartI.MetroComparisonLocal
import SectionConjecture.Foundations.AbelJacobiBaseChange
import SectionConjecture.Foundations.AbVarBaseChange
import SectionConjecture.Foundations.HochschildSerreRestriction
import SectionConjecture.PartI.KummerComparison
import SectionConjecture.PartI.KummerGraphLocal
import SectionConjecture.PartI.KummerPairs
import SectionConjecture.PartI.KummerPartner

/-!
# The comparisons send Kummer pairs to partners

Draft §5, splitglobal.tex l.141–150 and l.174–183; splitlocal.tex l.21–74. The comparisons
`e : V(T/p^n, m) ≃ J_n[p^m](K̄)` of `exists_deckComparison_isGlobalKummerPair` and
`eZ : V(T_{b,n}, m) ≃ J'_n[p^m](k̄)` of `exists_localLevelComparisonZ_isLocalKummerPair` are
"Shapiro's lemma followed by Kummer theory": they send a class to its Kummer partner
(`IsGlobalKummerPair`, `IsLocalKummerPair`). This file proves the algebra of Kummer pairs that
those statements use, and states the rest.

* `IsLocalKummerPair.add`, `IsGlobalKummerPair.add`: pairs add (multiply the functions `a`, add
  the divisors `D`).
* `IsLocalKummerPair.cast`, `IsGlobalKummerPair.cast`: if `(u, x)` is a pair at `m'`, then
  `(u mod p^m, p^{m'-m} x)` is a pair at `m ≤ m'` (the same function `a`, the divisor
  `p^{m'-m} D`), for a compatible system `ζ` of roots of unity.
* `IsGlobalKummerPair.exists_partner`: every class has a global Kummer partner (Hilbert 90 and
  Abel's theorem).
* `exists_deckComparison_eq_of_isGlobalKummerPair`: there is a `DeckComparison` whose `e` sends
  every global Kummer pair `(v, x)` to `x`. The comparison `e` is the partner map; the properties
  of Kummer pairs it uses are in `KummerComparison.lean`.
* `exists_localKummerGraph`: for the right `θ` and `φ_n`, the local Kummer pairs along
  `J_n(K̄) → J'_n(k̄)` are the graph of a bijection `V(T_{b,n}, m) ≃ J'_n[p^m](k̄)` that is
  equivariant for `Π_v` and carries `N_W` to `|W| − smallE`.
-/

noncomputable section

namespace SectionConjecture

open CategoryTheory AlgebraicGeometry SAV TauCeti TauCeti.ContCohomology SplitLocal LocalCover
  Standard.GeometricTower
open scoped Semidirect

local notation "k̄" => AlgebraicClosure

section Roots

variable {K F : Type} [Field K] [Field F] [Algebra K F]

/-- An automorphism trivial on the constants fixes every root of unity of `Ω`. -/
theorem apply_eq_of_mem_ker_res_of_pow_eq_one {σ : Gal(Ω F/F)} (hσ : σ ∈ (res K F).ker) {N : ℕ}
    (hN : 0 < N) {ξ : Ω F} (hξ : ξ ^ N = 1) : σ ξ = ξ :=
  (Standard.mem_ker_res_iff K F σ).mp hσ ξ ⟨Polynomial.X ^ N - Polynomial.C 1,
    Polynomial.X_pow_sub_C_ne_zero hN 1, by simp [hξ]⟩

/-- `ζ_{m+j}^{p^j} = ζ_m` for a compatible system of roots of unity. -/
theorem zeta_add_pow_pow_eq {p : ℕ} {ζ : ℕ → Ω F} (hζp : ∀ m, ζ (m + 1) ^ p = ζ m) (m j : ℕ) :
    ζ (m + j) ^ p ^ j = ζ m := by
  induction j with
  | zero => rw [Nat.add_zero, pow_zero, pow_one]
  | succ j ih => rw [← Nat.add_assoc, pow_succ', pow_mul, hζp, ih]

end Roots

section Algebra

variable {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero K] [CharZero F]
  {f : GK K F → Pi1 K F} {p : ℕ} [Fact p.Prime] (𝒞 : CoverTower f p)
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ρ : G →* ContinuousOut (GeomProP K F p)} (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ)
  (hD : IsTopologicallyFinitelyGenerated (GeomProP K F p)) (hρ : Continuous ρ) (hχ : Continuous χ)
  (ι : Kbar K F ≃ₐ[K] AlgebraicClosure K) (hE : ∀ n, IsCurveFunctionField K (coverField f p n))
  {k : Type} [Field k] (ιG : Field.absoluteGaloisGroup k →* G) (hιc : Continuous ιG)
  {L : Subgroup (TopologicalAbelianization (GeomProP K F p))} (hL : IsImageStable (ρ.comp ιG) L)
  (b : ℕ) (ζ : ℕ → Ω F) (n : ℕ)
  [Finite (Gamma (ρ.comp ιG) ⧸ localLevel (ρ.comp ιG) p hL b n)]
  (hH : IsOpen (localLevel (ρ.comp ιG) p hL b n : Set (Gamma (ρ.comp ιG))))
  {M : Type} [AddCommGroup M] (g : (ofTC (𝒞.𝒥 n).J).Point (AlgebraicClosure K) →+ M)

omit [CharZero K] in
/-- `Sh` is additive: `Sh(u + u') = Sh(u) + Sh(u')` at every point. -/
theorem stabValue_add (H : Subgroup (Gamma ρ)) [Finite (Gamma ρ ⧸ H)]
    (hH : IsOpen (H : Set (Gamma ρ))) (hHG : ∀ g : tateImage ρ, SemidirectProduct.inr g ∈ H)
    (m : ℕ) (u u' : (levelEdgeCoeffs p s χ H m hρ hχ hH).V) (σ : Gal(Ω F/F))
    (hσ : σ ∈ geomPreimage K F p (geomStab s H)) :
    stabValue s χ hD hρ hχ H hH hHG m (u + u') σ hσ =
      stabValue s χ hD hρ hχ H hH hHG m u σ hσ + stabValue s χ hD hρ hχ H hH hHG m u' σ hσ := by
  simp only [stabValue, map_add]
  rfl

omit [CharZero K] in
/-- `Sh` commutes with the reductions `ℤ/p^{m'} → ℤ/p^m` (`levelShapiro_cast`). -/
theorem stabValue_cast (H : Subgroup (Gamma ρ)) [Finite (Gamma ρ ⧸ H)]
    (hH : IsOpen (H : Set (Gamma ρ))) (hHG : ∀ g : tateImage ρ, SemidirectProduct.inr g ∈ H)
    {m m' : ℕ} (h : m ≤ m') (u : (levelEdgeCoeffs p s χ H m' hρ hχ hH).V) (σ : Gal(Ω F/F))
    (hσ : σ ∈ geomPreimage K F p (geomStab s H)) :
    stabValue s χ hD hρ hχ H hH hHG m ((levelEdgeCoeffsCast p s χ H hρ hχ hH h).u u) σ hσ =
      ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m))
        (stabValue s χ hD hρ hχ H hH hHG m' u σ hσ) := by
  have := totallyDisconnectedSpace_geomKernel ρ hD
  exact levelShapiro_cast p s χ H hρ hχ hH hHG h u _

omit [IsTopologicalGroup G] in
variable {ζ n} in
/-- **Local Kummer pairs add**: for `(u, x)` with witness `(a, D)` and `(u', x')` with witness
`(a', D')`, `(u + u', x + x')` is a pair with witness `(a a', D + D')`. The `p^m`-th roots of
`a a'` are `α α' ξ` with `ξ^{p^m} = 1`, and `Gal(Ω/B_H)` fixes `ξ ∈ K̄`. -/
theorem IsLocalKummerPair.add {m : ℕ} (hζ : ζ m ^ p ^ m = 1)
    {u u' : (levelEdgeCoeffs p (s.comap ιG hιc) (χ.comp ιG) (localLevel (ρ.comp ιG) p hL b n) m
      (hρ.comp hιc) (hχ.comp hιc) hH).V} {x x' : TateModuleLevel p M m}
    (h : IsLocalKummerPair 𝒞 s χ hD hρ hχ ι hE ιG hιc hL b ζ n m hH g u x)
    (h' : IsLocalKummerPair 𝒞 s χ hD hρ hχ ι hE ιG hιc hL b ζ n m hH g u' x') :
    IsLocalKummerPair 𝒞 s χ hD hρ hχ ι hE ιG hιc hL b ζ n m hH g (u + u') (x + x') := by
  obtain ⟨a, D, hD₁, hD₂, hD₃⟩ := h
  obtain ⟨a', D', hD₁', hD₂', hD₃'⟩ := h'
  refine ⟨a * a', D + D', ?_, ?_, ?_⟩
  · rw [TauCeti.Divisor.principal_mul, ← hD₁, ← hD₁', divisorRestrict, Finsupp.mapDomain_add,
      smul_add]
    rfl
  · rw [map_add, map_add, map_add, hD₂, hD₂', AddSubgroup.coe_add]
  · intro γ hγ σ hσ
    have hp : 0 < p ^ m := pow_pos (Fact.out : p.Prime).pos m
    obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq ((a.1 : _) : Ω F) hp
    obtain ⟨α', hα'⟩ := IsAlgClosed.exists_pow_nat_eq ((a'.1 : _) : Ω F) hp
    have ha : ((a.1 : _) : Ω F) ≠ 0 := by simp
    have ha' : ((a'.1 : _) : Ω F) ≠ 0 := by simp
    have hα0 : α ≠ 0 := fun h0 ↦ ha (by rw [← hα, h0, zero_pow hp.ne'])
    have hα0' : α' ≠ 0 := fun h0 ↦ ha' (by rw [← hα', h0, zero_pow hp.ne'])
    have hγ' : γ ^ p ^ m = ((a.1 : _) : Ω F) * ((a'.1 : _) : Ω F) := by
      rw [hγ]
      simp
    have hξ : (γ / (α * α')) ^ p ^ m = 1 := by
      rw [div_pow, mul_pow, hα, hα', hγ', div_self (mul_ne_zero ha ha')]
    have hσξ := apply_eq_of_mem_ker_res_of_pow_eq_one (geomPreimage_le_ker_res _ hσ) hp hξ
    have hγα : γ = α * α' * (γ / (α * α')) := by
      rw [mul_div_cancel₀ _ (mul_ne_zero hα0 hα0')]
    rw [hγα, map_mul, map_mul, hD₃ α hα σ hσ, hD₃' α' hα' σ hσ, hσξ, stabValue_add,
      ZMod.val_add, ← pow_eq_pow_mod _ hζ, pow_add]
    ring

omit [IsTopologicalGroup G] in
variable {ζ n} in
/-- **Local Kummer pairs reduce**: if `(u, x)` is a pair at `m + j` with witness `(a, D)`, then
`(u mod p^m, p^j x)` is a pair at `m` with witness `(a, p^j D)`, for a compatible system `ζ`:
a `p^m`-th root `β` of `a` is `α^{p^j}` for a `p^{m+j}`-th root `α`, and
`ζ_{m+j}^{p^j} = ζ_m`. -/
theorem IsLocalKummerPair.cast (hζp : ∀ m, ζ (m + 1) ^ p = ζ m) {m m' : ℕ}
    (hζ : ζ m ^ p ^ m = 1) (hm : m ≤ m')
    {u : (levelEdgeCoeffs p (s.comap ιG hιc) (χ.comp ιG) (localLevel (ρ.comp ιG) p hL b n) m'
      (hρ.comp hιc) (hχ.comp hιc) hH).V} {x : TateModuleLevel p M m'}
    (h : IsLocalKummerPair 𝒞 s χ hD hρ hχ ι hE ιG hιc hL b ζ n m' hH g u x) :
    ∃ y : TateModuleLevel p M m, (y : M) = p ^ (m' - m) • (x : M) ∧
      IsLocalKummerPair 𝒞 s χ hD hρ hχ ι hE ιG hιc hL b ζ n m hH g
        ((levelEdgeCoeffsCast p (s.comap ιG hιc) (χ.comp ιG) (localLevel (ρ.comp ιG) p hL b n)
          (hρ.comp hιc) (hχ.comp hιc) hH hm).u u) y := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_sub_cancel_left]
  have hy : p ^ j • (x : M) ∈ AddSubgroup.torsionBy M ((p ^ m : ℕ) : ℤ) := by
    refine AddSubgroup.torsionBy.nsmul_iff.mpr ?_
    rw [smul_smul, ← pow_add]
    exact AddSubgroup.torsionBy.nsmul_iff.mp x.2
  refine ⟨⟨_, hy⟩, rfl, ?_⟩
  obtain ⟨a, D, hD₁, hD₂, hD₃⟩ := h
  refine ⟨a, ((p ^ j : ℕ) : ℤ) • D, ?_, ?_, ?_⟩
  · rw [← hD₁, divisorRestrict, Finsupp.mapDomain_smul, smul_smul]
    congr 1
    push_cast
    rw [← pow_add]
  · rw [map_zsmul, map_zsmul, map_zsmul, hD₂, natCast_zsmul]
  · intro β hβ σ hσ
    have hp : 0 < p ^ j := pow_pos (Fact.out : p.Prime).pos j
    obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq β hp
    have hαa : α ^ p ^ (m + j) = ((a.1 : _) : Ω F) := by
      rw [pow_add, Nat.mul_comm, pow_mul, hα, hβ]
    have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    rw [← hα, map_pow, hD₃ α hαa σ hσ, mul_pow, ← pow_mul, Nat.mul_comm _ (p ^ j), pow_mul,
      zeta_add_pow_pow_eq hζp m j, stabValue_cast, ZMod.castHom_apply, ZMod.cast_eq_val,
      ZMod.val_natCast, ← pow_eq_pow_mod _ hζ]

end Algebra

section Global

variable {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero K] [CharZero F]
  {f : GK K F → Pi1 K F} {p : ℕ} [Fact p.Prime] (𝒞 : CoverTower f p)
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ρ : G →* ContinuousOut (GeomProP K F p)} (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ)
  [∀ n : ℕ, Finite (Gamma ρ ⧸ gammaLevel ρ (p ^ n))]

/-- **Global Kummer pairs add**: for `(v, x)` with witness `(a, D)` and `(v', x')` with witness
`(a', D')`, `(v + v', x + x')` is a pair with witness `(a a', D + D')`. The `p^m`-th roots of
`a a'` are `α α' ξ` with `ξ^{p^m} = 1`, and `Gal(Ω/K̄ · F_n)` fixes `ξ ∈ K̄`. -/
theorem IsGlobalKummerPair.add (hD : IsTopologicallyFinitelyGenerated (GeomProP K F p))
    (hρ : Continuous ρ) (hχ : Continuous χ) (ι : Kbar K F ≃ₐ[K] k̄ K)
    (hE : ∀ n, IsCurveFunctionField K (coverField f p n)) {ζ : ℕ → Ω F} {n m : ℕ}
    (hq : IsOpen (gammaLevel ρ (p ^ n) : Set (Gamma ρ))) (hζ : ζ m ^ p ^ m = 1)
    {v v' : (levelEdgeCoeffs p s χ (gammaLevel ρ (p ^ n)) m hρ hχ hq).V}
    {x x' : TateModuleLevel p ((ofTC (𝒞.𝒥 n).J).Point (k̄ K)) m}
    (h : IsGlobalKummerPair 𝒞 s χ hD hρ hχ ι hE ζ n m hq v x)
    (h' : IsGlobalKummerPair 𝒞 s χ hD hρ hχ ι hE ζ n m hq v' x') :
    IsGlobalKummerPair 𝒞 s χ hD hρ hχ ι hE ζ n m hq (v + v') (x + x') := by
  obtain ⟨a, D, hD₁, hD₂, hD₃⟩ := h
  obtain ⟨a', D', hD₁', hD₂', hD₃'⟩ := h'
  refine ⟨a * a', D + D', ?_, ?_, ?_⟩
  · rw [TauCeti.Divisor.principal_mul, ← hD₁, ← hD₁', smul_add]
  · rw [map_add, map_add, hD₂, hD₂', AddSubgroup.coe_add]
  · intro γ hγ σ hσ
    have hp : 0 < p ^ m := pow_pos (Fact.out : p.Prime).pos m
    obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq ((a : coverGeomField f p n) : Ω F) hp
    obtain ⟨α', hα'⟩ := IsAlgClosed.exists_pow_nat_eq ((a' : coverGeomField f p n) : Ω F) hp
    have ha : ((a : coverGeomField f p n) : Ω F) ≠ 0 := by simp
    have ha' : ((a' : coverGeomField f p n) : Ω F) ≠ 0 := by simp
    have hα0 : α ≠ 0 := fun h0 ↦ ha (by rw [← hα, h0, zero_pow hp.ne'])
    have hα0' : α' ≠ 0 := fun h0 ↦ ha' (by rw [← hα', h0, zero_pow hp.ne'])
    have hγ' : γ ^ p ^ m =
        ((a : coverGeomField f p n) : Ω F) * ((a' : coverGeomField f p n) : Ω F) := by
      rw [hγ]
      simp
    have hξ : (γ / (α * α')) ^ p ^ m = 1 := by
      rw [div_pow, mul_pow, hα, hα', hγ', div_self (mul_ne_zero ha ha')]
    have hσξ := apply_eq_of_mem_ker_res_of_pow_eq_one (geomPreimage_le_ker_res _ hσ) hp hξ
    have hγα : γ = α * α' * (γ / (α * α')) := by
      rw [mul_div_cancel₀ _ (mul_ne_zero hα0 hα0')]
    rw [hγα, map_mul, map_mul, hD₃ α hα σ hσ, hD₃' α' hα' σ hσ, hσξ, stabValue_add,
      ZMod.val_add, ← pow_eq_pow_mod _ hζ, pow_add]
    ring

/-- **Global Kummer pairs reduce**: if `(v, x)` is a pair at `m + j` with witness `(a, D)`, then
`(v mod p^m, p^j x)` is a pair at `m` with witness `(a, p^j D)`, for a compatible system `ζ`:
a `p^m`-th root `β` of `a` is `α^{p^j}` for a `p^{m+j}`-th root `α`, and
`ζ_{m+j}^{p^j} = ζ_m`. -/
theorem IsGlobalKummerPair.cast (hD : IsTopologicallyFinitelyGenerated (GeomProP K F p))
    (hρ : Continuous ρ) (hχ : Continuous χ) (ι : Kbar K F ≃ₐ[K] k̄ K)
    (hE : ∀ n, IsCurveFunctionField K (coverField f p n)) {ζ : ℕ → Ω F}
    (hζp : ∀ m, ζ (m + 1) ^ p = ζ m) {n m m' : ℕ}
    (hq : IsOpen (gammaLevel ρ (p ^ n) : Set (Gamma ρ))) (hζ : ζ m ^ p ^ m = 1) (hm : m ≤ m')
    {v : (levelEdgeCoeffs p s χ (gammaLevel ρ (p ^ n)) m' hρ hχ hq).V}
    {x : TateModuleLevel p ((ofTC (𝒞.𝒥 n).J).Point (k̄ K)) m'}
    (h : IsGlobalKummerPair 𝒞 s χ hD hρ hχ ι hE ζ n m' hq v x) :
    ∃ y : TateModuleLevel p ((ofTC (𝒞.𝒥 n).J).Point (k̄ K)) m,
      (y : (ofTC (𝒞.𝒥 n).J).Point (k̄ K)) =
        p ^ (m' - m) • (x : (ofTC (𝒞.𝒥 n).J).Point (k̄ K)) ∧
      IsGlobalKummerPair 𝒞 s χ hD hρ hχ ι hE ζ n m hq
        ((levelEdgeCoeffsCast p s χ (gammaLevel ρ (p ^ n)) hρ hχ hq hm).u v) y := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_sub_cancel_left]
  have hy : p ^ j • (x : (ofTC (𝒞.𝒥 n).J).Point (k̄ K)) ∈
      AddSubgroup.torsionBy ((ofTC (𝒞.𝒥 n).J).Point (k̄ K)) ((p ^ m : ℕ) : ℤ) := by
    refine AddSubgroup.torsionBy.nsmul_iff.mpr ?_
    rw [smul_smul, ← pow_add]
    exact AddSubgroup.torsionBy.nsmul_iff.mp x.2
  refine ⟨⟨_, hy⟩, rfl, ?_⟩
  obtain ⟨a, D, hD₁, hD₂, hD₃⟩ := h
  refine ⟨a, ((p ^ j : ℕ) : ℤ) • D, ?_, ?_, ?_⟩
  · rw [← hD₁, smul_smul]
    congr 1
    push_cast
    rw [← pow_add]
  · rw [map_zsmul, map_zsmul, hD₂, natCast_zsmul]
  · intro β hβ σ hσ
    have hp : 0 < p ^ j := pow_pos (Fact.out : p.Prime).pos j
    obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq β hp
    have hαa : α ^ p ^ (m + j) = ((a : coverGeomField f p n) : Ω F) := by
      rw [pow_add, Nat.mul_comm, pow_mul, hα, hβ]
    have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    rw [← hα, map_pow, hD₃ α hαa σ hσ, mul_pow, ← pow_mul, Nat.mul_comm _ (p ^ j), pow_mul,
      zeta_add_pow_pow_eq hζp m j, stabValue_cast, ZMod.castHom_apply, ZMod.cast_eq_val,
      ZMod.val_natCast, ← pow_eq_pow_mod _ hζ]

/-- **Every class has a global Kummer partner** (draft §5, splitglobal.tex l.141–150), in the
setting of `exists_deckComparison_isGlobalKummerPair`: for a primitive `p^m`-th root of unity
`ζ_m` and `v ∈ V(T/p^n, m)` there are `a ∈ (K̄ · F_n)ˣ` and a divisor `D` of `K̄ · F_n` with
`p^m D = div a`, `a` with the Kummer character `ζ_m^{Sh(v)}` on `Gal(Ω/K̄ · F_n)`, and
`ι(Σ D) ∈ J_n[p^m](K̄)` (`IsGlobalKummerPair`).

Proof sketch. The stabilizer of the level `T/p^n` is `Δ_n` (`geomStab_gammaLevel`), and
`geomPreimage Δ_n = Gal(Ω/K̄ · F_n)` (`geomPreimage_geomTateLevel`). The character `σ ↦ ζ_m^{Sh(v)(σ̄)}` of `Gal(Ω/K̄ · F_n)` is
continuous, so by Hilbert 90 (`Standard.KummerFixing.exists_kummerChar_eq`) it is the Kummer
character of some `a ∈ (K̄ · F_n)ˣ`. It is trivial on `towerKernel ⊆ geomPreimage Δ_n`
(`towerKernel_le_geomPreimage`), which contains the inertia groups, so `p^m` divides the order
of `a` at every place (`Standard.KummerCharacters.ker_toDelta_le_iff`, for the function field
`K̄ · F_n`), i.e. `div a = p^m D`. Then `deg D = 0`, and `p^m (Σ D) = Σ div a = 0` by Abel's
theorem (`JacobianData.abel_jacobi`; J. S. Milne, *Étale cohomology*, Princeton, 1980,
III.4.11, for the whole correspondence).

Proof: from `exists_hasShapiroKummer` and `mem_divisibleUnits_of_inertia_fixes`. -/
theorem IsGlobalKummerPair.exists_partner (hF : IsCurveFunctionField K F)
    (hg : 2 ≤ genus K F) (hcont : Continuous f) (hres : ∀ g, pi1Res K F (f g) = g)
    (hab : ∀ g h n, f (g * h) * (f g * f h)⁻¹ ∈ abelianLevel K F p n)
    (π : GK K F →* G) (hπ : ρ.comp (π.comp (pi1Res K F)) = outerPi1 K F p)
    (hs : ∀ g, s.toHom (toDescended ρ (π.comp (pi1Res K F)) hπ (f g)) =
      SemidirectProduct.inr (π g))
    (hcyc : ∀ g, χ (π g) = cyclotomicCharacter (Kbar K F) p g.toRingEquiv)
    (hρ : Continuous ρ) (hχ : Continuous χ)
    (hq : ∀ n : ℕ, IsOpen (gammaLevel ρ (p ^ n) : Set (Gamma ρ))) (ι : Kbar K F ≃ₐ[K] k̄ K)
    (hE : ∀ n, IsCurveFunctionField K (coverField f p n)) (ζ : ℕ → Ω F) {m : ℕ}
    (hζ : IsPrimitiveRoot (ζ m) (p ^ m)) (n : ℕ)
    (v : (levelEdgeCoeffs p s χ (gammaLevel ρ (p ^ n)) m hρ hχ (hq n)).V) :
    ∃ x, IsGlobalKummerPair 𝒞 s χ (LevelEdgeLim.isTopologicallyFinitelyGenerated p hF) hρ hχ ι
      hE ζ n m (hq n) v x := by
  have hp : p ^ m ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have : NeZero (p ^ m) := ⟨hp⟩
  -- Hilbert 90: `a` with the Kummer character `ζ_m^{Sh(v)}` on `Gal(Ω/K̄ · F_n)`
  obtain ⟨a, ha⟩ := exists_hasShapiroKummer s χ hF hcont hres (hab · · n)
    (LevelEdgeLim.isTopologicallyFinitelyGenerated p hF) hρ hχ (hq n) ζ hζ.pow_eq_one v
  -- the inertia kernel fixes the `p^m`-th roots of `a`, so `div a = p^m D`
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq ((a : coverGeomField f p n) : Ω F)
    (Nat.pos_of_ne_zero hp)
  have hdiv := mem_divisibleUnits_of_inertia_fixes hF (hE n) a hα fun τ hτ ↦
    HasShapiroKummer.apply_eq_of_mem_inertiaKernel s χ _ hρ hχ _ (hq n) _ ζ m v ha hα hτ
  let D := Standard.divisorQuot (⟨a, hdiv⟩ : Standard.divisibleUnits _ (p ^ m))
  have hD : ((p ^ m : ℕ) : ℤ) • D =
      TauCeti.Divisor.principal (isFunctionField_coverGeomField (hE n)) a :=
    Standard.zsmul_divisorQuot _
  -- `p^m (Σ D) = Σ div a = 0` by Abel's theorem
  have hx : (ofTC (𝒞.𝒥 n).J).map ι.toAlgHom (AbelKummer.abelSum (coverAbel 𝒞 ι hE n) D) ∈
      AddSubgroup.torsionBy ((ofTC (𝒞.𝒥 n).J).Point (k̄ K)) ((p ^ m : ℕ) : ℤ) := by
    refine (Submodule.mem_torsionBy_iff _ _).2 ?_
    have h0 := congrArg ((ofTC (𝒞.𝒥 n).J).map ι.toAlgHom)
      (abelSum_coverAbel_principal 𝒞 ι hE n a)
    rw [← hD, map_zsmul, map_zsmul, map_zero] at h0
    exact h0
  exact ⟨⟨_, hx⟩, a, D, hD, rfl, ha⟩

/-- **The global comparison sends Kummer pairs to partners** (draft §5, splitglobal.tex
l.141–150), in the setting of `exists_deckComparison_isGlobalKummerPair`: there are a
compatible system `ζ` of primitive `p^m`-th roots of unity and a `DeckComparison` `𝒟` for
`r = toDescended` with `e n m v = x` for every global Kummer pair `(v, x)`
(`IsGlobalKummerPair`). With `IsGlobalKummerPair.exists_partner` this is
`exists_deckComparison_isGlobalKummerPair`.

Proof sketch. Shapiro (`levelShapiro`) identifies `V_{n,m}` with `Hom(Δ_n, ℤ/p^m)`. If `(a, D)`
and `(a', D')` are witnesses for the same `v`, then `a'/a` has trivial Kummer character on
`Gal(Ω/K̄ · F_n)`, so `a' = a c^{p^m}` with `c ∈ (K̄ · F_n)ˣ`, `D' = D + div c`, and
`Σ D' = Σ D` by Abel's theorem (`JacobianData.abel_jacobi`). So the partner of `v` is unique;
let `e n m v` be it. It is additive (multiply the `a`, add the `D`), and bijective onto
`Pic⁰(C_{n,K̄})[p^m] = J_n[p^m](K̄)` by Kummer theory (J. S. Milne, *Étale cohomology*,
Princeton, 1980, III.4.11). `galois`, `cast` and `push` are the naturality of Shapiro and Kummer
theory (`hcyc` for the twist; the norm for `push`, #1500), and `θT`, `θ`, `deck` come from
`θT : Δ^ab ⊗ ℤ_p ≅ T_pJ_X` (S. Lang, *Abelian varieties*, Interscience, 1959, Chapter VI,
Theorem 3), under which `Δ/Δ_n = Gal(K̄ · F_n/K̄ · F)` is the deck group `J_X[p^n]` of
`C_{n,K̄}/X_{K̄}`.

needs further decomposition

Proof: from `IsGlobalKummerPair.exists_partner`, `IsGlobalKummerPair.unique`,
`IsGlobalKummerPair.add`, `IsGlobalKummerPair.cast`, `IsGlobalKummerPair.eq_zero`,
`IsGlobalKummerPair.exists_class`, `IsGlobalKummerPair.galois`,
`IsGlobalKummerPair.push_transition` and `exists_deckData_isGlobalKummerPair`. -/
theorem exists_deckComparison_eq_of_isGlobalKummerPair (hF : IsCurveFunctionField K F)
    (hg : 2 ≤ genus K F) (hcont : Continuous f) (hres : ∀ g, pi1Res K F (f g) = g)
    (hab : ∀ g h n, f (g * h) * (f g * f h)⁻¹ ∈ abelianLevel K F p n)
    (π : GK K F →* G) (hπ : ρ.comp (π.comp (pi1Res K F)) = outerPi1 K F p)
    (hs : ∀ g, s.toHom (toDescended ρ (π.comp (pi1Res K F)) hπ (f g)) =
      SemidirectProduct.inr (π g))
    (hcyc : ∀ g, χ (π g) = cyclotomicCharacter (Kbar K F) p g.toRingEquiv)
    (hρ : Continuous ρ) (hχ : Continuous χ)
    (hq : ∀ n : ℕ, IsOpen (gammaLevel ρ (p ^ n) : Set (Gamma ρ))) (ι : Kbar K F ≃ₐ[K] k̄ K)
    (hE : ∀ n, IsCurveFunctionField K (coverField f p n)) :
    ∃ ζ : ℕ → Ω F, (∀ m, IsPrimitiveRoot (ζ m) (p ^ m)) ∧ (∀ m, ζ (m + 1) ^ p = ζ m) ∧
      ∃ 𝒟 : DeckComparison 𝒞 s χ hρ hχ hq (toDescended ρ (π.comp (pi1Res K F)) hπ) ι,
        ∀ (n m : ℕ) (v : (levelEdgeCoeffs p s χ (gammaLevel ρ (p ^ n)) m hρ hχ (hq n)).V)
          (x : TateModuleLevel p ((ofTC (𝒞.𝒥 n).J).Point (k̄ K)) m),
          IsGlobalKummerPair 𝒞 s χ (LevelEdgeLim.isTopologicallyFinitelyGenerated p hF) hρ hχ ι
            hE ζ n m (hq n) v x → 𝒟.e n m v = x := by
  have hD := LevelEdgeLim.isTopologicallyFinitelyGenerated p hF
  obtain ⟨ζ, hζ, hζp⟩ := exists_compatible_primitiveRoots (Ω F) p
  -- the partner map `E`, well defined by uniqueness of partners
  choose E hEv using fun (n m : ℕ)
    (v : (levelEdgeCoeffs p s χ (gammaLevel ρ (p ^ n)) m hρ hχ (hq n)).V) ↦
    IsGlobalKummerPair.exists_partner 𝒞 s χ hF hg hcont hres hab π hπ hs hcyc hρ hχ hq ι hE ζ
      (hζ m) n v
  have hEq : ∀ (n m : ℕ) (v : (levelEdgeCoeffs p s χ (gammaLevel ρ (p ^ n)) m hρ hχ (hq n)).V)
      (x : TateModuleLevel p ((ofTC (𝒞.𝒥 n).J).Point (k̄ K)) m),
      IsGlobalKummerPair 𝒞 s χ hD hρ hχ ι hE ζ n m (hq n) v x → E n m v = x :=
    fun n m v _ h ↦ IsGlobalKummerPair.unique 𝒞 s χ hF hcont hres hab hρ hχ hq ι hE ζ
      (hEv n m v) h
  have hadd : ∀ (n m : ℕ) (v v' : (levelEdgeCoeffs p s χ (gammaLevel ρ (p ^ n)) m hρ hχ
      (hq n)).V), E n m (v + v') = E n m v + E n m v' := fun n m v v' ↦
    hEq n m _ _ (IsGlobalKummerPair.add 𝒞 s χ hD hρ hχ ι hE (hq n) (hζ m).pow_eq_one
      (hEv n m v) (hEv n m v'))
  -- `E` is bijective: injective by `IsGlobalKummerPair.eq_zero`, onto by `exists_class`
  have hbij : ∀ n m : ℕ, Function.Bijective (AddMonoidHom.mk' (E n m) (hadd n m)) := by
    intro n m
    refine ⟨(injective_iff_map_eq_zero _).mpr fun v hv ↦ ?_, fun x ↦ ?_⟩
    · have h0 := hEv n m v
      rw [show E n m v = 0 from hv] at h0
      exact IsGlobalKummerPair.eq_zero 𝒞 s χ hF hcont hres hab hρ hχ hq ι hE ζ (hζ m) h0
    · obtain ⟨v, hv⟩ := IsGlobalKummerPair.exists_class 𝒞 s χ hF hg hcont hres hab hρ hχ hq ι
        hE ζ (hζ m) x
      exact ⟨v, hEq n m v x hv⟩
  obtain ⟨θT, θ, hθmk, hθgal, ε, hdeck⟩ := exists_deckData_isGlobalKummerPair 𝒞 s χ hF hg
    hcont hres hab π hπ hs hcyc hρ hχ hq ι hE ζ hζ
  refine ⟨ζ, hζ, hζp,
    { e := fun n m ↦ AddEquiv.ofBijective (AddMonoidHom.mk' (E n m) (hadd n m)) (hbij n m)
      galois := fun n m y v ↦ hEq n m _ _ (IsGlobalKummerPair.galois 𝒞 s χ hF hcont hres hab π
        hπ hs hcyc hρ hχ hq ι hE ζ (hζ m) y (hEv n m v))
      cast := fun n m m' hm v ↦ ?_
      push := fun {n n'} hn m v ↦ hEq n m _ _ (IsGlobalKummerPair.push_transition 𝒞 s χ hF hcont
        hres hab hρ hχ hq ι hE ζ hn (hζ m) (hEv n' m v))
      θT := θT
      θ := θ
      θ_mk := hθmk
      θ_galois := hθgal
      ε := ε
      deck := fun n m x v ↦ hEq n m _ _ (hdeck n m x v _ (hEv n m v)) },
    fun n m v x h ↦ hEq n m v x h⟩
  obtain ⟨y, hy, h⟩ := IsGlobalKummerPair.cast 𝒞 s χ hD hρ hχ ι hE hζp (hq n)
    (hζ m).pow_eq_one hm (hEv n m' v)
  exact (congrArg Subtype.val (hEq n m _ y h)).trans hy

end Global

section Graph

variable {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero K] [CharZero F]
  {f : GK K F → Pi1 K F} {p : ℕ} [Fact p.Prime] (𝒞 : CoverTower f p)
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ρ : G →* ContinuousOut (GeomProP K F p)} (s : AbelianSplitting ρ) (χ : G →* ℤ_[p]ˣ)
  [∀ n : ℕ, Finite (Gamma ρ ⧸ gammaLevel ρ (p ^ n))]

/-- **The local Kummer pairs are the graph of an equivariant bijection** (draft §5,
splitglobal.tex l.174–183; splitlocal.tex l.21–74), in the setting of
`exists_localLevelComparisonZ_isLocalKummerPair`: there is `θ : T = Δ^ab ≃ T_pJ(Ω)` such that
`L = θ⁻¹(L')` and `W = θ⁻¹(W')` are stable under `Γ_v`, and, for every `b` and all choices of
`Z_n`, `C_n` and of the Jacobians, isomorphisms `φ_n : C_{n,k} ≅ C_n` such that the local Kummer
pairs `(u, x)` (`IsLocalKummerPair`) along `g : J_n(K̄) → J_n(k̄) = J_{n,k}(k̄) → J_{C_n}(k̄) →
J'_n(k̄)` (along `ι_K = ι_v ∘ ι⁻¹`, `φ_n` and the norm along `C_n → Z_n`) are the graph of a
bijection `e : V(T_{b,n}, m) ≃ J'_n[p^m](k̄)` that is equivariant for `Π_v` and carries
`N_W = Σ_{w ∈ W} [p^{b-1} w]` to `|W| − smallE`.

With `IsLocalKummerPair.add` and `IsLocalKummerPair.cast` this gives
`exists_localLevelComparisonZ_isLocalKummerPair`: `e` is additive and compatible with the
reductions. It also says that every `u` has a partner, which is what makes `e` well defined
from the pairs.

Proof sketch (draft, l.174–183). `θ` is `θT : Δ^ab ⊗ ℤ_p ≅ T_pJ_X` (S. Lang, *Abelian
varieties*, Interscience, 1959, Chapter VI, Theorem 3) followed by `T_pJ_X(K̄) → T_pJ_{X_k}(Ω)`
along `ι_K` and an embedding `k̄ → Ω`; it is `G_k`-equivariant, so `L` and `W` are `Γ_v`-stable
since `L'` and `W'` are Galois stable. `φ_n` comes from `CoverTower.existsUnique_localCoverIso`
and `isoC n`. Under `θ` and `φ_n`, `B_H ⊗_{K̄} k̄` is the function field of `Z_{n,k̄}` for the
geometric stabilizer `Δ_H` of the origin of `T_{b,n}`, and the norm of divisors to `B_H`
(`divisorRestrict`) is the Jacobian norm along `C_n → Z_n`. Kummer theory on `Z_{n,K̄}`
(J. S. Milne, *Étale cohomology*, Princeton, 1980, III.4.11), with Hilbert 90 on `Gal(Ω/B_H)`
(`Standard.KummerFixing.exists_kummerChar_eq`), and Shapiro (`levelShapiro`, an isomorphism
`V(T_{b,n}, m) ≃ Hom(Δ_H, ℤ/p^m)`) make the pairs the graph of a bijection. Equivariance is the
naturality of Shapiro and Kummer theory. For `N_W`, the translations of `T_{b,n}` act through the
deck transformations of `Z_n` (up to inversion, which does not change the sum over `W`), so
`N_W = |W| − |W| E`, and `|W| E` is the base change of `smallE` since `L'` and `W'` are Galois
stable (`exists_smallE_descent`).

needs further decomposition

Proof: from `exists_localKummerGraph_geom` and `exists_equiv_isLocalKummerPair`. -/
theorem exists_localKummerGraph (hF : IsCurveFunctionField K F)
    (hg : 2 ≤ genus K F) (hcont : Continuous f) (hres : ∀ g, pi1Res K F (f g) = g)
    (hab : ∀ g h n, f (g * h) * (f g * f h)⁻¹ ∈ abelianLevel K F p n)
    (π : GK K F →* G) (hπ : ρ.comp (π.comp (pi1Res K F)) = outerPi1 K F p)
    (hs : ∀ g, s.toHom (toDescended ρ (π.comp (pi1Res K F)) hπ (f g)) =
      SemidirectProduct.inr (π g))
    (hcyc : ∀ g, χ (π g) = cyclotomicCharacter (Kbar K F) p g.toRingEquiv)
    (hρ : Continuous ρ) (hχ : Continuous χ)
    (hq : ∀ n : ℕ, IsOpen (gammaLevel ρ (p ^ n) : Set (Gamma ρ))) (ι : Kbar K F ≃ₐ[K] k̄ K)
    (hE : ∀ n, IsCurveFunctionField K (coverField f p n))
    {k : Type} [Field k] [CharZero k] [Algebra K k] (ιv : Kbar K F →ₐ[K] k̄ k)
    (ιG : Field.absoluteGaloisGroup k →* G)
    (hιG : ιG = π.comp (Standard.decompHom ιv).toMonoidHom) (hιc : Continuous ιG)
    {z : (𝒞.X.baseChangeCurve k).Point k}
    (hz : ∀ n, ∃ z' : ((𝒞.C n).baseChangeCurve k).Point k,
      z' ≫ (baseChangeOver k k).map ((baseChangeOver K k).map (𝒞.π n)) = z)
    {O : ValuationSubring k} (𝒢 : GoodModels (𝒞.𝒥X.baseChange k) z O)
    {Ωv : Type} [Field Ωv] [IsAlgClosed Ωv] [Algebra k Ωv] {V : ValuationSubring Ωv}
    (hV : V.comap (algebraMap k Ωv) = O)
    (W' : Submodule ℤ_[p] (tate (𝒞.𝒥X.baseChange k) Ωv p))
    (hW'L : W' ≤ connected (𝒞.𝒥X.baseChange k) z 𝒢 hV p)
    (hL' : ∀ σ : Ωv ≃ₐ[k] Ωv, ∀ t ∈ connected (𝒞.𝒥X.baseChange k) z 𝒢 hV p,
      galoisTate (𝒞.𝒥X.baseChange k) p σ t ∈ connected (𝒞.𝒥X.baseChange k) z 𝒢 hV p)
    (hW' : ∀ σ : Ωv ≃ₐ[k] Ωv, ∀ w ∈ W', galoisTate (𝒞.𝒥X.baseChange k) p σ w ∈ W')
    (ζ : ℕ → Ω F) (hζ : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m)) (hζp : ∀ m, ζ (m + 1) ^ p = ζ m) :
    ∃ θ : Additive (TopologicalAbelianization (GeomProP K F p)) ≃+
        tate (𝒞.𝒥X.baseChange k) Ωv p,
      ∀ (L W : Subgroup (TopologicalAbelianization (GeomProP K F p)))
        (_ : ∀ t, t ∈ L ↔ θ (Additive.ofMul t) ∈ connected (𝒞.𝒥X.baseChange k) z 𝒢 hV p)
        (_ : ∀ t, t ∈ W ↔ θ (Additive.ofMul t) ∈ W'),
      ∃ (hL : IsImageStable (ρ.comp ιG) L) (hW : IsImageStable (ρ.comp ιG) W),
      ∀ (b : ℕ) (qZ : ∀ n : ℕ, ZQuotient (𝒞.𝒥X.baseChange k) z 𝒢 Ωv hV p b n)
        (𝒥Z : ∀ n : ℕ, (qZ n).curve.AbelJacobiSystem) (Cn : ℕ → SmoothProjCurve k)
        (isoC : ∀ n : ℕ, (Cn n).toOver ≅ cover (𝒞.𝒥X.baseChange k) z (p ^ n))
        (𝒥C : ∀ n : ℕ, (Cn n).AbelJacobiSystem)
        [∀ n : ℕ, Finite (Gamma (ρ.comp ιG) ⧸ localLevel (ρ.comp ιG) p hL b n)]
        [∀ n : ℕ, Finite (Gamma (ρ.comp ιG) ⧸ gammaSubgroup (ρ.comp ιG)
          (bnwSubgroup p L W b n) (isImageStable_bnwSubgroup hL hW b n))]
        (hH : ∀ n : ℕ, IsOpen (localLevel (ρ.comp ιG) p hL b n : Set (Gamma (ρ.comp ιG)))),
        ∃ φ : ∀ n : ℕ, ((𝒞.C n).baseChangeCurve k).toOver ≅ (Cn n).toOver,
          ∀ n m : ℕ, ∃ e : (levelEdgeCoeffs p (s.comap ιG hιc) (χ.comp ιG)
              (localLevel (ρ.comp ιG) p hL b n) m (hρ.comp hιc) (hχ.comp hιc) (hH n)).V ≃
              TateModuleLevel p ((ofTC (𝒥Z n).J).Point (k̄ k)) m,
            (∀ u x, IsLocalKummerPair 𝒞 s χ (LevelEdgeLim.isTopologicallyFinitelyGenerated p hF)
              hρ hχ ι hE ιG hιc hL b ζ n m (hH n)
              ((AbelianVariety.pointHom ((𝒥C n).pushforward (𝒥Z n) ((isoC n).hom ≫ (qZ n).π))
                (k̄ k)).comp ((AbelianVariety.pointHom
                  (((𝒞.𝒥 n).baseChange k).pushforward (𝒥C n) (φ n).hom) (k̄ k)).comp
                  ((AV.toBaseChange (k := k) (L := k̄ k) (ofTC (𝒞.𝒥 n).J)).comp
                    ((ofTC (𝒞.𝒥 n).J).map (ιv.comp ι.symm.toAlgHom)))))
              u x ↔ e u = x) ∧
            (∀ (y : OuterPullback (ρ.comp ιG)) u,
              e ((QuotientGroup.mk y : OuterPullback (ρ.comp ιG) ⧸ geomKernel (ρ.comp ιG)) • u) =
                TateModule.levelMap
                  ((ofTC (𝒥Z n).J).map (OuterPullback.proj (ρ.comp ιG) y).toAlgHom) m (e u)) ∧
            (∀ u, e ((levelEdgeCoeffsPushPull p (s.comap ιG hιc) (χ.comp ιG) m
                (gammaSubgroup_mono _ (isImageStable_bnwSubgroup hL hW b n)
                  (bnSubgroup_le_bnwSubgroup L W b n)) (hρ.comp hιc) (hχ.comp hιc) (hH n)).u u) =
              TateModule.levelMap (AbelianVariety.pointHom
                (AlgebraicGeometry.AbelianVariety.End.toHom
                  ((Nat.card (wImage 𝒢 hV p b n W') : ℤ) • 1 - smallE (qZ n) (𝒥Z n) W')) (k̄ k)) m
                (e u)) := by
  obtain ⟨θ, hθ⟩ := exists_localKummerGraph_geom 𝒞 s χ hF hg hcont hres hab π hπ hs hcyc hρ hχ hq
    ι hE ιv ιG hιG hιc hz 𝒢 hV W' hW'L hL' hW' ζ hζ hζp
  refine ⟨θ, fun L W hLθ hWθ ↦ ?_⟩
  obtain ⟨hL, hW, H⟩ := hθ L W hLθ hWθ
  refine ⟨hL, hW, fun b qZ 𝒥Z Cn isoC 𝒥C _ _ hH ↦ ?_⟩
  obtain ⟨φ, hφ⟩ := H b qZ 𝒥Z Cn isoC 𝒥C hH
  refine ⟨φ, fun n m ↦ ?_⟩
  obtain ⟨h₁, h₂, h₃, hgal, hpp⟩ := hφ n
  obtain ⟨e, he⟩ := exists_equiv_isLocalKummerPair 𝒞 s χ _ hρ hχ ι hE ιG hιc hL b ζ n (hH n) hF
    hg hcont hres (fun g h ↦ hab g h n) (hζ m) _ h₁ h₂ (h₃ m)
  exact ⟨e, he, fun y u ↦ (he _ _).mp (hgal m y u _ ((he u _).mpr rfl)),
    fun u ↦ (he _ _).mp (hpp m u _ ((he u _).mpr rfl))⟩

end Graph

end SectionConjecture

end

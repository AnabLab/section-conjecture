import SectionConjecture.Standard.GoodReductionValuations
import SectionConjecture.Standard.ArtinSchreier
import SectionConjecture.PartI.MetroLevels
import SectionConjecture.PartI.MetroArtinSchreier
import SectionConjecture.Foundations.FundamentalInequality
import SectionConjecture.Foundations.FrobeniusTwist

/-!
# The Artin–Schreier valuations over one Gauss point (§3, D3.7)

The heart of D3.7 (draft §3, `metrodisks.tex` l.145–200, eq:asredmetro), in the language of
valuation subrings, for `exists_artinSchreier_extensions` (`MetroResidueDisk.lean`, #1130).

Setting: `V` is a valuation subring of a field `F ⊇ ℂ_p` over `𝒪_{ℂ_p}` with residue field
`κ(s̄)`, `s̄` transcendental over `κ = 𝔽̄_p`. For `1 ≤ j ≤ N`, `ζ` a primitive `p^N`-th root of
unity and `ε = ζ^{p^{N−j}} − 1`, `(1 + εX)^{p^N} − 1 = λ Q(X)` with `Q ∈ 𝒪_{ℂ_p}[X]` and
`Q̄ = e (X^p − X)^{p^{j−1}}`, `e ≠ 0`. `g ∈ V` has residue `P(s̄)`, `1 ≤ deg P < p`, and
`F_D = F(y)` has degree `p^N` over `F`, with `y^{p^N} = 1 + λ g`.

* `exists_artinSchreier_valuations`: there are `p^{N−j}` distinct valuation subrings of `F_D` over
  `V` whose residue fields are function fields over `κ` of genus `(p − 1)(deg P − 1)/2` and
  `p`-rank `0`.

Proof. For `0 ≤ i < p^{N−j}`, `θ_i = (ζ^{−i} y − 1)/ε` is a root of `Q(X) − g ∈ V[X]`, whose
reduction `h̄ = e (X^p − X)^{p^{j−1}} − P(s̄)` is irreducible of degree `p^j` over `κ(s̄)`
(`irreducible_artinSchreier_twist`, #1168). So some valuation subring `w_i` of `F_D` over `V`
contains `θ_i`, with `h̄(θ̄_i) = 0` (`FundamentalInequality.exists_valuationSubring_aeval_eq_zero`),
and `[κ(w_i) : κ(V)] ≥ p^j`. The `w_i` are distinct: if `w_i = w_{i'}` with `i < i'`, then
`(1 − ζ^{i'−i})/ε = ζ^{i'−i} θ_{i'} − θ_i` lies in `w_i ∩ ℂ_p = 𝒪_{ℂ_p}`, while
`‖ζ^d − 1‖ > ‖ε‖` for `0 < d < p^{N−j}` (`norm_sub_one_lt`). By the fundamental inequality
(`FundamentalInequality.sum_finrank_le`), `Σ_i [κ(w_i) : κ(V)] ≤ p^N`, so `κ(w_i) = κ(V)(θ̄_i)`
has degree `p^j`. In it, `(θ̄^p − θ̄)^{p^{j−1}} = P(s̄)/e`, so `s̄ = σ^{p^{j−1}}` and
`θ̄^p − θ̄ = (P/e)^{(p^{1−j})}(σ)` for some `σ ∈ κ(w_i)` (`FrobeniusTwist`), and
`κ(w_i) = κ(σ, θ̄)` is the function field of an Artin–Schreier curve, of genus
`(p − 1)(deg P − 1)/2` and `p`-rank `0` (S4, #872: `Standard.two_mul_genus_artinSchreier`,
`Standard.pRank_artinSchreier_eq_zero`). This is `residueField_artinSchreier`.
-/

noncomputable section

open Polynomial IsLocalRing

namespace SectionConjecture.ArtinSchreierExtensions

variable {p : ℕ} [hp : Fact p.Prime]

local notation "𝒪" => PadicComplexInt p

/-! ### Distances between roots of unity -/

/-- `‖ε_b‖ < ‖ε_a‖` for `1 ≤ b < a`, where `ε_a = ζ_{p^a} − 1`: `‖ε_b‖ = ‖ε_a‖^{p^{a−b}}`. -/
theorem norm_eps_lt {a b : ℕ} (hb : 1 ≤ b) (hab : b < a) :
    ‖MetroLevels.eps p b‖ < ‖MetroLevels.eps p a‖ := by
  have ha : 1 ≤ a := hb.trans hab.le
  have h1 := MetroLevels.norm_eps_pow_eq (p := p) ha
  have h2 := MetroLevels.norm_eps_pow_eq (p := p) hb
  have hpow : ‖MetroLevels.eps p b‖ = ‖MetroLevels.eps p a‖ ^ p ^ (a - b) := by
    have : p ^ (a - 1) = p ^ (a - b) * p ^ (b - 1) := by rw [← pow_add]; congr 1; omega
    rw [this, pow_mul] at h1
    exact (pow_left_inj₀ (norm_nonneg _) (by positivity) (pow_ne_zero _ hp.out.ne_zero)).mp
      (h2.trans h1.symm)
  rw [hpow]
  exact pow_lt_self_of_lt_one₀ (MetroLevels.norm_eps_pos ha) (MetroLevels.norm_eps_lt_one ha)
    (Nat.one_lt_pow (by omega) hp.out.one_lt)

/-- **The roots in one coset of `μ_{p^j}` are far apart** (draft §3, `metrodisks.tex`
l.174–200). For `ζ` a primitive `p^N`-th root of unity, `1 ≤ j ≤ N` and `0 < d < p^{N−j}`,
`‖ζ^{p^{N−j}} − 1‖ < ‖ζ^d − 1‖`: if `d = p^t u` with `p ∤ u`, then `t < N − j` and `ζ^d` is a
primitive `p^{N−t}`-th root of unity. -/
theorem norm_sub_one_lt {N j d : ℕ} {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ (p ^ N)) (hj : 1 ≤ j)
    (hjN : j ≤ N) (hd0 : 0 < d) (hd : d < p ^ (N - j)) :
    ‖ζ ^ p ^ (N - j) - 1‖ < ‖ζ ^ d - 1‖ := by
  obtain ⟨t, u, hpu, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hd0.ne' p hp.out.one_lt.ne'
  have htN : t < N - j := by
    have hu0 : 0 < u := Nat.pos_of_ne_zero (by rintro rfl; simp at hd0)
    exact (Nat.pow_lt_pow_iff_right hp.out.one_lt).mp
      (lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hu0) hd)
  have hpos : 0 < p ^ N := pow_pos hp.out.pos N
  have hj' : IsPrimitiveRoot (ζ ^ p ^ (N - j)) (p ^ j) :=
    hζ.pow hpos (by rw [← pow_add, Nat.sub_add_cancel hjN])
  have ht : IsPrimitiveRoot (ζ ^ p ^ t) (p ^ (N - t)) :=
    hζ.pow hpos (by rw [← pow_add, Nat.add_sub_cancel' (by omega)])
  have hd' : IsPrimitiveRoot (ζ ^ (p ^ t * u)) (p ^ (N - t)) := by
    rw [pow_mul]
    exact ht.pow_of_coprime u (Nat.Coprime.pow_right _
      ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr hpu).symm)
  rw [MetroLevels.norm_sub_one_eq hj', MetroLevels.norm_sub_one_eq hd']
  exact norm_eps_lt hj (by omega)

/-! ### Residue fields -/

section Residue

variable {F FD : Type} [Field F] [Field FD] [Algebra ℂ_[p] F] [Algebra F FD] [Algebra ℂ_[p] FD]
  [IsScalarTower ℂ_[p] F FD]

/-- A valuation subring of `F_D` over a valuation subring `V` of `F` over `𝒪_{ℂ_p}` lies over
`𝒪_{ℂ_p}`. -/
theorem comap_eq {V : ValuationSubring F} (hV : V.comap (algebraMap ℂ_[p] F) = 𝒪)
    {w : ValuationSubring FD} (hw : w.comap (algebraMap F FD) = V) :
    w.comap (algebraMap ℂ_[p] FD) = 𝒪 := by
  rw [IsScalarTower.algebraMap_eq ℂ_[p] F FD, ← ValuationSubring.comap_comap, hw, hV]

/-- **The residue fields form a tower** `κ → κ(V) → κ(w)` for `w` over `V` over `𝒪_{ℂ_p}`,
with S1's `Standard.residueAlgebra` and `FundamentalInequality.residueAlgebra`. -/
theorem isScalarTower_residueField {V : ValuationSubring F}
    (hV : V.comap (algebraMap ℂ_[p] F) = 𝒪) {w : ValuationSubring FD}
    (hw : w.comap (algebraMap F FD) = V) (hw' : w.comap (algebraMap ℂ_[p] FD) = 𝒪) :
    letI := Standard.residueAlgebra hV
    letI := FundamentalInequality.residueAlgebra hw
    letI := Standard.residueAlgebra hw'
    IsScalarTower (ResidueField 𝒪) (ResidueField V) (ResidueField w) := by
  let := Standard.residueAlgebra hV
  let := FundamentalInequality.residueAlgebra hw
  let := Standard.residueAlgebra hw'
  refine IsScalarTower.of_algebraMap_eq fun c ↦ ?_
  obtain ⟨a, rfl⟩ := residue_surjective c
  have := Standard.isLocalHom_integralMap hV
  have := Standard.isLocalHom_integralMap hw'
  have := FundamentalInequality.isLocalHom_toMap hw
  change ResidueField.map (integralMap hw') (residue 𝒪 a) =
    ResidueField.map (FundamentalInequality.toMap hw)
      (ResidueField.map (integralMap hV) (residue 𝒪 a))
  rw [ResidueField.map_residue, ResidueField.map_residue, ResidueField.map_residue]
  congr 1
  exact Subtype.ext (IsScalarTower.algebraMap_apply ℂ_[p] F FD a)

end Residue

/-- **A function field without `p`-torsion in `Pic⁰` has `p`-rank `0`**: its Tate module
`T_p Pic⁰` is `0`. -/
theorem funFieldPRank_eq_zero {kk L : Type} [Field kk] [IsAlgClosed kk] [Field L] [Algebra kk L]
    (hF : TauCeti.IsFunctionField kk L)
    (h : ∀ c : WeilPairing.Pic0 hF, p • c = 0 → c = 0) : Standard.funFieldPRank p hF = 0 := by
  have hpow : ∀ (n : ℕ) (c : WeilPairing.Pic0 hF), p ^ n • c = 0 → c = 0 := by
    intro n
    induction n with
    | zero => intro c hc; simpa using hc
    | succ n ih =>
      intro c hc
      rw [pow_succ, ← smul_smul] at hc
      exact h c (ih _ hc)
  have : Subsingleton (TauCeti.TateModule p (WeilPairing.Pic0 hF)) := by
    refine ⟨fun x y ↦ TauCeti.TateModule.ext fun n ↦ Subtype.ext ?_⟩
    have h0 : ∀ z : TauCeti.TateModule p (WeilPairing.Pic0 hF),
        ((TauCeti.TateModule.proj n z : TauCeti.TateModuleLevel p _ n) :
          WeilPairing.Pic0 hF) = 0 := fun z ↦
      hpow n _ (AddSubgroup.torsionBy.nsmul_iff.mp (TauCeti.TateModule.proj n z).2)
    exact (h0 x).trans (h0 y).symm
  exact Module.finrank_zero_of_subsingleton

/-! ### The twisted Artin–Schreier polynomial -/

/-- The degree of `e (X^p − X)^{p^m} − a` is `p^{m+1}`. -/
theorem natDegree_twist {K : Type*} [Field K] {e : K} (he : e ≠ 0) (a : K) (m : ℕ) :
    (C e * (X ^ p - X) ^ p ^ m - C a).natDegree = p ^ (m + 1) := by
  have hdegX : (X ^ p - X : K[X]).natDegree = p := by
    rw [natDegree_sub_eq_left_of_natDegree_lt] <;> simp [hp.out.one_lt]
  rw [natDegree_sub_C, natDegree_C_mul he, natDegree_pow, hdegX, pow_succ]

section Twist

variable {kk K : Type*} [Field kk] [CharP kk p] [Field K] [Algebra kk K] {t : K}

/-- **A root of `e (X^p − X)^{p^m} − P(t)` has degree `p^{m+1}`** over `K = k(t)`, by
`irreducible_artinSchreier_twist` (#1168). -/
theorem finrank_adjoin_twist (htr : Transcendental kk t)
    (hgen : IntermediateField.adjoin kk {t} = ⊤) (m : ℕ) {e : kk} (he : e ≠ 0) {P : kk[X]}
    (hd1 : 1 ≤ P.natDegree) (hdp : P.natDegree < p) {L : Type*} [Field L] [Algebra K L]
    {ϑ : L} (hint : IsIntegral K ϑ)
    (hϑ : aeval ϑ (C (algebraMap kk K e) * (X ^ p - X) ^ p ^ m - C (aeval t P)) = 0) :
    Module.finrank K (IntermediateField.adjoin K {ϑ}) = p ^ (m + 1) := by
  have hirr := irreducible_artinSchreier_twist p htr hgen he P hd1 hdp m
  have he' : algebraMap kk K e ≠ 0 := (_root_.map_ne_zero _).mpr he
  rw [IntermediateField.adjoin.finrank hint, ← minpoly.eq_of_irreducible hirr hϑ,
    natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.mpr hirr.ne_zero)),
    natDegree_twist he']

/-- **An extension containing a root of `e (X^p − X)^{p^m} − P(t)` has degree at least
`p^{m+1}`** over `K = k(t)`. -/
theorem le_finrank_of_aeval_twist (htr : Transcendental kk t)
    (hgen : IntermediateField.adjoin kk {t} = ⊤) (m : ℕ) {e : kk} (he : e ≠ 0) {P : kk[X]}
    (hd1 : 1 ≤ P.natDegree) (hdp : P.natDegree < p) {L : Type*} [Field L] [Algebra K L]
    [FiniteDimensional K L] {ϑ : L}
    (hϑ : aeval ϑ (C (algebraMap kk K e) * (X ^ p - X) ^ p ^ m - C (aeval t P)) = 0) :
    p ^ (m + 1) ≤ Module.finrank K L := by
  calc p ^ (m + 1) = Module.finrank K (IntermediateField.adjoin K {ϑ}) :=
        (finrank_adjoin_twist htr hgen m he hd1 hdp (IsIntegral.of_finite K ϑ) hϑ).symm
    _ ≤ Module.finrank K (⊤ : IntermediateField K L) :=
        IntermediateField.finrank_le_of_le_right le_top
    _ = Module.finrank K L := IntermediateField.finrank_top'

end Twist

/-- **The residue fields are Frobenius twists of Artin–Schreier curves** (draft §3,
`metrodisks.tex` l.174–200, eq:asredmetro). Let `k` be algebraically closed of characteristic
`p`, `K = k(t)` with `t` transcendental, and `L ⊇ K` of degree at most `p^{m+1}` containing a root
`ϑ` of `e (X^p − X)^{p^m} − P(t)`, where `e ≠ 0` and `1 ≤ deg P < p`. Then `L` is a function field
over `k` of genus `(p − 1)(deg P − 1)/2` whose `Pic⁰` has no `p`-torsion.

Proof: `L = K(ϑ)` by `finrank_adjoin_twist`. Since `(ϑ^p − ϑ)^{p^m} = P(t)/e`,
`t = σ^{p^m}` and `ϑ^p − ϑ = (P/e)^{(p^{−m})}(σ)` for some `σ ∈ L`
(`FrobeniusTwist.exists_pow_eq_of_pow_eq_aeval`). So `L = k(σ, ϑ)` is an Artin–Schreier field,
and S4 (#872) applies. -/
theorem residueField_artinSchreier {kk K L : Type} [Field kk] [IsAlgClosed kk] [CharP kk p]
    [Field K] [Field L] [Algebra kk K] [Algebra K L] [Algebra kk L] [IsScalarTower kk K L]
    {t : K} (htr : Transcendental kk t) (hgen : IntermediateField.adjoin kk {t} = ⊤) (m : ℕ)
    {e : kk} (he : e ≠ 0) {P : kk[X]} (hd1 : 1 ≤ P.natDegree) (hdp : P.natDegree < p)
    [FiniteDimensional K L] (hdeg : Module.finrank K L ≤ p ^ (m + 1)) {ϑ : L}
    (hϑ : aeval ϑ (C (algebraMap kk K e) * (X ^ p - X) ^ p ^ m - C (aeval t P)) = 0) :
    ∃ hF : TauCeti.IsFunctionField kk L,
      2 * TauCeti.genus kk L = (p - 1) * (P.natDegree - 1) ∧
      ∀ c : WeilPairing.Pic0 hF, p • c = 0 → c = 0 := by
  classical
  have hint : IsIntegral K ϑ := IsIntegral.of_finite K ϑ
  -- `L = K(ϑ)`
  have htop : IntermediateField.adjoin K {ϑ} = ⊤ :=
    IntermediateField.eq_of_le_of_finrank_le le_top (by
      rw [IntermediateField.finrank_top', finrank_adjoin_twist htr hgen m he hd1 hdp hint hϑ]
      exact hdeg)
  -- `(ϑ^p − ϑ)^{p^m} = (P/e)(t)`
  have hrel : (ϑ ^ p - ϑ) ^ p ^ m = aeval (algebraMap K L t) (C e⁻¹ * P) := by
    have h := hϑ
    simp only [map_sub, map_mul, aeval_C, map_pow, aeval_X] at h
    rw [← IsScalarTower.algebraMap_apply, ← aeval_algebraMap_apply, sub_eq_zero] at h
    rw [map_mul, aeval_C, ← h, ← mul_assoc, ← map_mul, inv_mul_cancel₀ he, map_one, one_mul]
  have hPe : (C e⁻¹ * P).natDegree = P.natDegree := natDegree_C_mul (inv_ne_zero he)
  obtain ⟨σ, hσ, hσϑ⟩ := FrobeniusTwist.exists_pow_eq_of_pow_eq_aeval (p := p) m
    (hPe ▸ hd1) (hPe ▸ hdp) hrel
  set P' := (C e⁻¹ * P).map (iterateFrobeniusEquiv kk p m).symm.toRingHom with hP'
  have hP'deg : P'.natDegree = P.natDegree := by
    rw [hP', natDegree_map_eq_of_injective (iterateFrobeniusEquiv kk p m).symm.injective, hPe]
  have hP'p : ¬ p ∣ P'.natDegree := by
    rw [hP'deg]
    exact Nat.not_dvd_of_pos_of_lt hd1 hdp
  -- `σ` is transcendental over `k`
  have htL : Transcendental kk (algebraMap K L t) :=
    (transcendental_algebraMap_iff (algebraMap K L).injective).mpr htr
  have hσtr : Transcendental kk σ := fun hσa ↦ htL (hσ ▸ hσa.pow (p ^ m))
  -- `L = k(σ, ϑ)`
  have hE : IntermediateField.adjoin kk {σ, ϑ} = ⊤ := by
    set E := IntermediateField.adjoin kk {σ, ϑ}
    have hσE : σ ∈ E := IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)
    have hϑE : ϑ ∈ E := IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ rfl)
    have hK : ∀ a : K, algebraMap K L a ∈ E := by
      intro a
      have ha : a ∈ IntermediateField.adjoin kk {t} := hgen ▸ IntermediateField.mem_top
      induction ha using IntermediateField.adjoin_induction with
      | mem x hx =>
        rw [Set.mem_singleton_iff.mp hx, ← hσ]
        exact pow_mem hσE _
      | algebraMap x =>
        rw [← IsScalarTower.algebraMap_apply]
        exact E.algebraMap_mem x
      | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
      | inv x _ hx => rw [map_inv₀]; exact inv_mem hx
      | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
    have hL : ∀ x : L, x ∈ E := by
      intro x
      have hx : x ∈ IntermediateField.adjoin K {ϑ} := htop ▸ IntermediateField.mem_top
      induction hx using IntermediateField.adjoin_induction with
      | mem x hx => rw [Set.mem_singleton_iff.mp hx]; exact hϑE
      | algebraMap x => exact hK x
      | add x y _ _ hx hy => exact add_mem hx hy
      | inv x _ hx => exact inv_mem hx
      | mul x y _ _ hx hy => exact mul_mem hx hy
    exact eq_top_iff.mpr fun x _ ↦ hL x
  -- `L` is a function field over `k`
  have hFK : TauCeti.IsFunctionField kk K :=
    ⟨t, htr, by rw [hgen]; exact Module.Finite.top_left _ _⟩
  have hF : TauCeti.IsFunctionField kk L := hFK.finite_extension
  refine ⟨hF, ?_, fun c hc ↦
    Standard.pRank_artinSchreier_eq_zero (p := p) hF hσtr hE hP'p hσϑ c hc⟩
  have h := Standard.two_mul_genus_artinSchreier (p := p) hF hσtr hE hP'p hσϑ
  rwa [hP'deg] at h

/-! ### The valuations -/

/-- **The Artin–Schreier valuations over one Gauss point** (draft §3, `metrodisks.tex`
l.145–200, eq:asredmetro; the heart of D3.7). This is `exists_artinSchreier_extensions`
(`MetroResidueDisk.lean`) for a valuation subring `V` of `F` with `hV : V ∩ ℂ_p = 𝒪_{ℂ_p}`:
`V` has `p^{N−j}` distinct extensions `w` to `F_D` whose residue fields are function fields over
`κ` of genus `(p − 1)(deg P − 1)/2` and `p`-rank `0`. See the module docstring for the proof. -/
theorem exists_artinSchreier_valuations {F : Type} [Field F] [Algebra ℂ_[p] F]
    {V : ValuationSubring F} (hV : V.comap (algebraMap ℂ_[p] F) = 𝒪) {s : F} (hs : s ∈ V)
    (htr : letI := Standard.residueAlgebra hV
      Transcendental (ResidueField 𝒪) (residue V ⟨s, hs⟩))
    (hgen : letI := Standard.residueAlgebra hV
      IntermediateField.adjoin (ResidueField 𝒪) {residue V ⟨s, hs⟩} = ⊤)
    {N j : ℕ} (hj : 1 ≤ j) (hjN : j ≤ N) {ζ : ℂ_[p]} (hζ : IsPrimitiveRoot ζ (p ^ N))
    {lam : ℂ_[p]} (Q : 𝒪[X])
    (hQ : Q.map (algebraMap 𝒪 ℂ_[p]) * C lam = (1 + C (ζ ^ (p ^ (N - j)) - 1) * X) ^ (p ^ N) - 1)
    (hQred : ∃ e : ResidueField 𝒪, e ≠ 0 ∧
      Q.map (residue 𝒪) = C e * (X ^ p - X) ^ (p ^ (j - 1)))
    {g : F} (hg : g ∈ V) (P : (ResidueField 𝒪)[X]) (hd1 : 1 ≤ P.natDegree)
    (hdp : P.natDegree < p)
    (hgP : letI := Standard.residueAlgebra hV
      residue V ⟨g, hg⟩ = aeval (residue V ⟨s, hs⟩) P)
    {FD : Type} [Field FD] [Algebra F FD] [Algebra ℂ_[p] FD] [IsScalarTower ℂ_[p] F FD]
    (hdeg : Module.finrank F FD = p ^ N) (y : FD)
    (hy : y ^ (p ^ N) = algebraMap F FD (1 + algebraMap ℂ_[p] F lam * g))
    (hgen_y : IntermediateField.adjoin F {y} = ⊤) :
    ∃ w : Fin (p ^ (N - j)) → ValuationSubring FD, Function.Injective w ∧
      ∀ i, (w i).comap (algebraMap F FD) = V ∧
        ∀ hw : (w i).comap (algebraMap ℂ_[p] FD) = 𝒪,
          letI := Standard.residueAlgebra hw
          ∃ hF : TauCeti.IsFunctionField (ResidueField 𝒪) (ResidueField (w i)),
            2 * TauCeti.genus (ResidueField 𝒪) (ResidueField (w i)) =
              (p - 1) * (P.natDegree - 1) ∧
            Standard.funFieldPRank p hF = 0 := by
  classical
  let := Standard.residueAlgebra hV
  have : CharP (ResidueField 𝒪) p := MetroLevels.charP_residueField
  have hpp := hp.out
  have hfin : FiniteDimensional F FD := Module.finite_of_finrank_pos (hdeg ▸ pow_pos hpp.pos _)
  -- `ε ≠ 0` and `λ ≠ 0`
  set ε : ℂ_[p] := ζ ^ p ^ (N - j) - 1 with hε
  have hζj : IsPrimitiveRoot (ζ ^ p ^ (N - j)) (p ^ j) :=
    hζ.pow (pow_pos hpp.pos _) (by rw [← pow_add, Nat.sub_add_cancel hjN])
  have hε0 : ε ≠ 0 := sub_ne_zero.mpr (hζj.ne_one (Nat.one_lt_pow (by omega) hpp.one_lt))
  have hlam : lam ≠ 0 := by
    rintro rfl
    have h := congrArg (eval (-ε⁻¹)) hQ
    rw [C_0, mul_zero, eval_zero, eval_sub, eval_pow, eval_add, eval_one, eval_mul, eval_C,
      eval_X, mul_neg, mul_inv_cancel₀ hε0, add_neg_cancel,
      zero_pow (pow_ne_zero _ hpp.ne_zero), zero_sub] at h
    exact one_ne_zero (neg_eq_zero.mp h.symm)
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (pow_ne_zero _ hpp.ne_zero)
  have hcε : algebraMap ℂ_[p] FD ε ≠ 0 := (_root_.map_ne_zero _).mpr hε0
  have hclam : algebraMap ℂ_[p] FD lam ≠ 0 := (_root_.map_ne_zero _).mpr hlam
  -- the roots `θ_i = (ζ^{-i} y - 1)/ε` of `Q - g`
  let θ : ℕ → FD := fun i ↦
    algebraMap ℂ_[p] FD ε⁻¹ * (algebraMap ℂ_[p] FD (ζ ^ i)⁻¹ * y - 1)
  have hθy : ∀ i, 1 + algebraMap ℂ_[p] FD ε * θ i = algebraMap ℂ_[p] FD (ζ ^ i)⁻¹ * y :=
    fun i ↦ by
      simp only [θ, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hε0, map_one, one_mul,
        add_sub_cancel]
  have hθQ : ∀ i, aeval (θ i) (Q.map (algebraMap 𝒪 ℂ_[p])) = algebraMap F FD g := fun i ↦ by
    have h := congrArg (aeval (θ i)) hQ
    have hζi : ((ζ ^ i)⁻¹) ^ p ^ N = 1 := by
      rw [inv_pow, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, inv_one]
    simp only [map_mul, aeval_C, map_sub, map_pow, map_add, map_one, aeval_X] at h
    rw [hθy, mul_pow, ← map_pow, hζi, map_one, one_mul, hy, map_add, map_one, map_mul,
      ← IsScalarTower.algebraMap_apply, add_sub_cancel_left] at h
    exact mul_right_cancel₀ hclam (h.trans (mul_comm _ _))
  -- `Q - g ∈ V[X]`
  have hloc := Standard.isLocalHom_integralMap hV
  set G : V[X] := Q.map (integralMap hV) - C ⟨g, hg⟩ with hG
  have hcomp : (algebraMap V F).comp (integralMap hV) =
      (algebraMap ℂ_[p] F).comp (algebraMap 𝒪 ℂ_[p]) := RingHom.ext fun _ ↦ rfl
  have hGF : G.map (algebraMap V F) =
      (Q.map (algebraMap 𝒪 ℂ_[p])).map (algebraMap ℂ_[p] F) - C g := by
    rw [hG, Polynomial.map_sub, Polynomial.map_map, hcomp, ← Polynomial.map_map, map_C]
    rfl
  have hGθ : ∀ i, aeval (θ i) (G.map (algebraMap V F)) = 0 := fun i ↦ by
    rw [hGF, map_sub, aeval_map_algebraMap, hθQ, aeval_C, sub_self]
  have hQdeg : Q.natDegree ≤ p ^ N := by
    have h := congrArg natDegree hQ
    rw [natDegree_mul_C hlam, natDegree_map_eq_of_injective Subtype.coe_injective] at h
    rw [h]
    refine (natDegree_sub_le _ _).trans (max_le ?_ (by simp))
    have h1 : (1 + C ε * X : ℂ_[p][X]).natDegree ≤ 1 := by compute_degree
    refine (natDegree_pow_le_of_le _ h1).trans ?_
    rw [mul_one]
  have hθtop : ∀ i, IntermediateField.adjoin F {θ i} = ⊤ := fun i ↦ by
    have hcmem : ∀ z : ℂ_[p], algebraMap ℂ_[p] FD z ∈ IntermediateField.adjoin F {θ i} :=
      fun z ↦ by
        rw [IsScalarTower.algebraMap_apply ℂ_[p] F FD]
        exact IntermediateField.algebraMap_mem _ _
    have hyθ : y = algebraMap ℂ_[p] FD (ζ ^ i) * (1 + algebraMap ℂ_[p] FD ε * θ i) := by
      rw [hθy, ← mul_assoc, ← map_mul, mul_inv_cancel₀ (pow_ne_zero _ hζ0), map_one, one_mul]
    rw [eq_top_iff, ← hgen_y, IntermediateField.adjoin_simple_le_iff, hyθ]
    exact mul_mem (hcmem _) (add_mem (one_mem _)
      (mul_mem (hcmem _) (IntermediateField.mem_adjoin_simple_self F _)))
  have hGdeg : ∀ i, G.natDegree ≤ (minpoly F (θ i)).natDegree := fun i ↦ by
    rw [← IntermediateField.adjoin.finrank (IsIntegral.of_finite F _), hθtop i,
      IntermediateField.finrank_top', hdeg]
    exact (natDegree_sub_le _ _).trans (max_le (natDegree_map_le.trans hQdeg) (by simp))
  -- the reduction of `Q - g` is `h̄ = e (X^p - X)^{p^{j-1}} - P(s̄)`
  obtain ⟨e, he, hQe⟩ := hQred
  set hbar : (ResidueField V)[X] := C (algebraMap (ResidueField 𝒪) (ResidueField V) e) *
    (X ^ p - X) ^ p ^ (j - 1) - C (aeval (residue V ⟨s, hs⟩) P) with hhbar
  have hGred : G.map (residue V) = hbar := by
    have hres : (residue V).comp (integralMap hV) =
        (algebraMap (ResidueField 𝒪) (ResidueField V)).comp (residue 𝒪) :=
      (ResidueField.map_comp_residue _).symm
    rw [hG, Polynomial.map_sub, Polynomial.map_map, hres, ← Polynomial.map_map, hQe, map_C, hgP,
      hhbar]
    simp only [Polynomial.map_mul, map_C, Polynomial.map_pow, Polynomial.map_sub, map_X]
  have hbardeg : hbar.natDegree = p ^ j := by
    rw [hhbar, natDegree_twist ((_root_.map_ne_zero _).mpr he), Nat.sub_add_cancel hj]
  -- the valuations `w_i ∋ θ_i` over `V`, with `h̄(θ̄_i) = 0`
  have hE : ∀ i : Fin (p ^ (N - j)), ∃ w : ValuationSubring FD,
      ∃ hw : w.comap (algebraMap F FD) = V, ∃ hx : θ i ∈ w,
        letI := FundamentalInequality.residueAlgebra hw
        aeval (residue w ⟨θ i, hx⟩) hbar = 0 := fun i ↦ by
    obtain ⟨w, hw, hx, h⟩ := FundamentalInequality.exists_valuationSubring_aeval_eq_zero G
      (hGθ i) (hGdeg i) (by rw [hGred, hbardeg]; exact pow_pos hpp.pos _)
    exact ⟨w, hw, hx, hGred ▸ h⟩
  choose w hw hθw hroot using hE
  have hw' : ∀ i, (w i).comap (algebraMap ℂ_[p] FD) = 𝒪 := fun i ↦ comap_eq hV (hw i)
  -- the `w_i` are distinct
  have hinj : Function.Injective w := by
    have key : ∀ i i' : Fin (p ^ (N - j)), (i : ℕ) < i' → w i ≠ w i' := by
      intro i i' hii' heq
      set d := (i' : ℕ) - i with hd
      have hθ' : θ i' ∈ w i := heq ▸ hθw i'
      have hpow : ζ ^ (i' : ℕ) = ζ ^ (i : ℕ) * ζ ^ d := by
        rw [← pow_add, hd, Nat.add_sub_cancel' hii'.le]
      have hB : algebraMap ℂ_[p] FD (ζ ^ (i : ℕ))⁻¹ =
          algebraMap ℂ_[p] FD (ζ ^ d) * algebraMap ℂ_[p] FD (ζ ^ (i' : ℕ))⁻¹ := by
        rw [← map_mul, hpow, mul_inv, ← mul_assoc, mul_comm (ζ ^ d), mul_assoc,
          mul_inv_cancel₀ (pow_ne_zero _ hζ0), mul_one]
      have hmem : algebraMap ℂ_[p] FD ((1 - ζ ^ d) / ε) ∈ w i := by
        have h1 : algebraMap ℂ_[p] FD ((1 - ζ ^ d) / ε) =
            algebraMap ℂ_[p] FD (ζ ^ d) * θ i' - θ i := by
          refine mul_right_cancel₀ hcε ?_
          rw [← map_mul, div_mul_cancel₀ _ hε0, map_sub, map_one]
          linear_combination hθy i - algebraMap ℂ_[p] FD (ζ ^ d) * hθy i' + y * hB
        have hζw : algebraMap ℂ_[p] FD (ζ ^ d) ∈ w i := by
          have : ζ ^ d ∈ (w i).comap (algebraMap ℂ_[p] FD) := by
            rw [hw' i, MetroLevels.mem_iff_norm_le_one, norm_pow,
              MetroLevels.norm_eq_one_of_pow_eq_one hζ.pow_eq_one (pow_ne_zero _ hpp.ne_zero),
              one_pow]
          exact this
        rw [h1]
        exact sub_mem (mul_mem hζw hθ') (hθw i)
      have hle : ‖(1 - ζ ^ d) / ε‖ ≤ 1 := by
        have : (1 - ζ ^ d) / ε ∈ (w i).comap (algebraMap ℂ_[p] FD) := hmem
        rwa [hw' i, MetroLevels.mem_iff_norm_le_one] at this
      have hlt := norm_sub_one_lt hζ hj hjN (d := d) (by omega) (by omega)
      rw [norm_div, div_le_one (norm_pos_iff.mpr hε0), norm_sub_rev] at hle
      exact absurd hle (not_le.mpr hlt)
    intro i i' h
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · exact key i i' hlt h
    · exact key i' i hlt h.symm
  -- the residue degrees are `p^j`
  have hlow : ∀ i, letI := FundamentalInequality.residueAlgebra (hw i)
      p ^ j ≤ Module.finrank (ResidueField V) (ResidueField (w i)) := fun i ↦ by
    let := FundamentalInequality.residueAlgebra (hw i)
    have := FundamentalInequality.finiteDimensional (hw i)
    have h := le_finrank_of_aeval_twist htr hgen (j - 1) he hd1 hdp (hroot i)
    rwa [Nat.sub_add_cancel hj] at h
  have hsum := FundamentalInequality.sum_finrank_le hw hinj
  rw [hdeg] at hsum
  have hup : ∀ i, letI := FundamentalInequality.residueAlgebra (hw i)
      Module.finrank (ResidueField V) (ResidueField (w i)) ≤ p ^ j := by
    intro i
    by_contra! hlt
    have h := Finset.sum_lt_sum (s := Finset.univ) (fun i' _ ↦ hlow i') ⟨i, Finset.mem_univ _, hlt⟩
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← pow_add,
      Nat.sub_add_cancel hjN] at h
    omega
  -- the residue fields
  refine ⟨w, hinj, fun i ↦ ⟨hw i, fun hwi ↦ ?_⟩⟩
  let := FundamentalInequality.residueAlgebra (hw i)
  let := Standard.residueAlgebra hwi
  have := isScalarTower_residueField hV (hw i) hwi
  have := FundamentalInequality.finiteDimensional (hw i)
  have hdeg_i : Module.finrank (ResidueField V) (ResidueField (w i)) ≤ p ^ (j - 1 + 1) := by
    rw [Nat.sub_add_cancel hj]
    exact hup i
  obtain ⟨hF, hgenus, htors⟩ :=
    residueField_artinSchreier htr hgen (j - 1) he hd1 hdp hdeg_i (hroot i)
  exact ⟨hF, hgenus, funFieldPRank_eq_zero hF htors⟩

end SectionConjecture.ArtinSchreierExtensions

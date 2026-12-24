import SectionConjecture.PartI.LocalCovers
import SectionConjecture.PartI.Defect
import SectionConjecture.Standard.TateRank
import SectionConjecture.Foundations.AbVarBaseChange

/-!
# The prime-to-`p` torsion points `𝒯` and `𝒯_b` (#557, item L1)

Draft §2, `intnorms.tex` l.17–28: "Use the finite sets
`𝒯 = {x ∈ X(k̄) : ι(x) is torsion of order prime to p}`,
`𝒯_b = {(x, u) ∈ C_b(k̄) : u is torsion of order prime to p}`.
Finiteness follows from Manin–Mumford [...]. We have `#𝒯_b = M^{2g} #𝒯`, since multiplication by
`p` is bijective on prime-to-`p` torsion."

Points over an extension `L` of `k` are morphisms `Spec L → Y` over `Spec k`. The group law on
`A(L)` is the one on morphisms into the group object `A`, written multiplicatively.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry
open scoped CategoryTheory.MonObj TauCeti.AlgebraicGeometry.AbelianVariety.Hom

namespace SectionConjecture.LocalCover

/-! ### Prime-to-`p` torsion in a commutative group -/

section Group

variable {G : Type*} [CommGroup G] {p : ℕ}

/-- An element whose order divides a nonzero number prime to `p` is torsion of order prime
to `p`. -/
theorem orderOf_coprime_of_dvd {t : G} {a : ℕ} (h : orderOf t ∣ a) (ha : a ≠ 0)
    (hap : a.Coprime p) : orderOf t ≠ 0 ∧ (orderOf t).Coprime p :=
  ⟨fun h0 => ha (zero_dvd_iff.mp (h0 ▸ h)), hap.coprime_dvd_left h⟩

/-- If every group `G[n]` (`n ≥ 1`) has `n ^ r` elements, then for `M ≥ 1` prime to `p`, every
prime-to-`p` torsion element `w` is `u ^ (M p^b)` for a prime-to-`p` torsion element `u`. With
`m` the order of `w`, the map `u ↦ u ^ (M p^b)` sends `G[mM]` into `G[m]` with kernel `G[M]`, so
its image has `(mM)^r / M^r = m^r` elements and is all of `G[m]`. -/
theorem exists_pow_eq_of_card {r : ℕ}
    (hcard : ∀ n, 0 < n → Nat.card {x : G // x ^ n = 1} = n ^ r) {M : ℕ} (hM0 : 0 < M)
    (hM : M.Coprime p) (b : ℕ) {w : G} (hw0 : orderOf w ≠ 0) (hwp : (orderOf w).Coprime p) :
    ∃ u : G, u ^ (M * p ^ b) = w ∧ orderOf u ≠ 0 ∧ (orderOf u).Coprime p := by
  set m := orderOf w
  have hm : 0 < m := Nat.pos_of_ne_zero hw0
  let H := (powMonoidHom (α := G) (m * M)).ker
  let f : H →* G := (powMonoidHom (M * p ^ b)).comp H.subtype
  have hH : Nat.card H = (m * M) ^ r := by
    rw [← hcard _ (Nat.mul_pos hm hM0)]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun x => MonoidHom.mem_ker)
  have hgcd : Nat.gcd (m * M) (M * p ^ b) = M := by
    rw [mul_comm m M, Nat.gcd_mul_left, (hwp.pow_right b).gcd_eq_one, mul_one]
  have hker : Nat.card f.ker = M ^ r := by
    rw [← hcard M hM0]
    refine Nat.card_congr
      { toFun := fun x => ⟨x.1.1, ?_⟩
        invFun := fun x => ⟨⟨x.1, ?_⟩, ?_⟩
        left_inv := fun x => rfl
        right_inv := fun x => rfl }
    · have h1 : orderOf x.1.1 ∣ m * M := orderOf_dvd_of_pow_eq_one x.1.2
      have h2 : orderOf x.1.1 ∣ M * p ^ b := orderOf_dvd_of_pow_eq_one x.2
      have := Nat.dvd_gcd h1 h2
      rw [hgcd] at this
      exact orderOf_dvd_iff_pow_eq_one.mp this
    · change x.1 ^ (m * M) = 1
      rw [mul_comm, pow_mul, x.2, one_pow]
    · change x.1 ^ (M * p ^ b) = 1
      rw [pow_mul, x.2, one_pow]
  have hrange : Nat.card f.range = m ^ r := by
    have h := f.ker.card_mul_index
    rw [Subgroup.index_ker, hker, hH, mul_pow] at h
    exact (Nat.eq_of_mul_eq_mul_left (pow_pos hM0 r) (h.trans (mul_comm _ _)))
  let T := (powMonoidHom (α := G) m).ker
  have hT : Nat.card T = m ^ r := by
    rw [← hcard _ hm]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun x => MonoidHom.mem_ker)
  have hle : f.range ≤ T := by
    rintro _ ⟨x, rfl⟩
    change (x.1 ^ (M * p ^ b)) ^ m = 1
    rw [← pow_mul, show M * p ^ b * m = m * M * p ^ b by ring, pow_mul,
      show x.1 ^ (m * M) = 1 from x.2, one_pow]
  have : Finite T := Nat.finite_of_card_ne_zero (by rw [hT]; positivity)
  have heq : f.range = T := Subgroup.eq_of_le_of_card_ge hle (by rw [hT, hrange])
  have hw : w ∈ f.range := by
    rw [heq]
    exact pow_orderOf_eq_one w
  obtain ⟨x, hx⟩ := hw
  exact ⟨x.1, hx, orderOf_coprime_of_dvd (orderOf_dvd_of_pow_eq_one x.2)
    (Nat.mul_pos hm hM0).ne' (Nat.coprime_mul_iff_left.mpr ⟨hwp, hM⟩)⟩

/-- The prime-to-`p` torsion solutions of `u ^ (M p^b) = w` form a torsor under `G[M]`: given
one solution `u₀`, `u ↦ u₀⁻¹ u` identifies them with `G[M]`. -/
def fibreEquiv {M b : ℕ} (hM0 : M ≠ 0) (hM : M.Coprime p) {u₀ w : G} (hu₀ : u₀ ^ (M * p ^ b) = w)
    (h0 : orderOf u₀ ≠ 0) (hp0 : (orderOf u₀).Coprime p) :
    {u : G // u ^ (M * p ^ b) = w ∧ orderOf u ≠ 0 ∧ (orderOf u).Coprime p} ≃
      {v : G // v ^ M = 1} where
  toFun u := ⟨u₀⁻¹ * u.1, by
    have hd : orderOf (u₀⁻¹ * u.1) ∣ orderOf u₀ * orderOf u.1 := by
      rw [← orderOf_inv u₀]
      exact (Commute.all _ _).orderOf_mul_dvd_mul_orderOf
    have hc := orderOf_coprime_of_dvd ((orderOf_pow_dvd M).trans hd)
      (mul_ne_zero h0 u.2.2.1) (Nat.coprime_mul_iff_left.mpr ⟨hp0, u.2.2.2⟩)
    have ht : ((u₀⁻¹ * u.1) ^ M) ^ p ^ b = 1 := by
      rw [← pow_mul, mul_pow, inv_pow, hu₀, u.2.1, inv_mul_cancel]
    exact orderOf_eq_one_iff.mp
      (Nat.Coprime.eq_one_of_dvd (hc.2.pow_right b) (orderOf_dvd_of_pow_eq_one ht))⟩
  invFun v := ⟨u₀ * v.1, by
    rw [mul_pow, hu₀, pow_mul, v.2, one_pow, mul_one], orderOf_coprime_of_dvd
      ((Commute.all _ _).orderOf_mul_dvd_mul_orderOf.trans
        (mul_dvd_mul_left _ (orderOf_dvd_of_pow_eq_one v.2)))
      (mul_ne_zero h0 hM0)
      (Nat.coprime_mul_iff_left.mpr ⟨hp0, hM⟩)⟩
  left_inv u := Subtype.ext (mul_inv_cancel_left u₀ u.1)
  right_inv v := Subtype.ext (inv_mul_cancel_left u₀ v.1)

end Group

variable {K : Type} [Field K] {X : SmoothProjCurve K} (𝒥 : X.AbelJacobiSystem)
  {k : Type} [Field k] [Algebra K k] (z : X.Point k) (L : Type) [Field L] [Algebra k L]

/-- `𝒯 = {x ∈ X(L) : ι(x) is torsion of order prime to p}` (draft §2 l.18), for `L = k̄`. -/
def torsionPoints (p : ℕ) : Set (SAV.spec k L ⟶ X.baseChange k) :=
  {x | orderOf (x ≫ abelEmbedding 𝒥 z) ≠ 0 ∧ (orderOf (x ≫ abelEmbedding 𝒥 z)).Coprime p}

/-- `𝒯_b = {(x, u) ∈ C_b(L) : u is torsion of order prime to p}` (draft §2 l.19), for `L = k̄`,
where `C_b = X ×_{A,[M p^b]} A`. -/
def coverTorsionPoints (M p b : ℕ) : Set (SAV.spec k L ⟶ level 𝒥 z M p b) :=
  {y | orderOf (y ≫ toJac 𝒥 z _) ≠ 0 ∧ (orderOf (y ≫ toJac 𝒥 z _)).Coprime p}

/-- **`𝒯` is finite** (draft §2 l.20–21). For genus `g ≥ 2` in characteristic zero, only
finitely many points of `X(k̄)` map to torsion points of `A` under the Abel embedding: this is
the Manin–Mumford conjecture, proved by M. Raynaud, *Courbes sur une variété abélienne et points
de torsion*, Invent. Math. 71 (1983), 207–233, Théorème 1. -/
theorem finite_torsionPoints [CharZero k] [IsAlgClosed L] (hg : 2 ≤ (ofTC 𝒥.J).dimNat)
    (p : ℕ) : (torsionPoints 𝒥 z L p).Finite := by
  sorry

/-! ### The count -/

variable (k) in
/-- On points, `[N]` is the `N`-th power for the group law on morphisms into `A`. -/
theorem comp_mulMap {T : Over (Spec (.of k))} (u : T ⟶ (jac 𝒥 k).toOver) (N : ℕ) :
    u ≫ mulMap 𝒥 k N = u ^ N := by
  induction N with
  | zero =>
    rw [pow_zero, mulMap, Nat.cast_zero, AbelianVariety.mulBy_zero,
      AbelianVariety.Hom.toOverHom_one, MonObj.comp_one]
  | succ N ih =>
    rw [pow_succ, ← ih, mulMap, Nat.cast_succ, AbelianVariety.mulBy_add,
      AbelianVariety.Hom.toOverHom_mul, AbelianVariety.mulBy_one,
      AbelianVariety.Hom.toOverHom_id, MonObj.comp_mul, Category.comp_id]

/-- **`#A[n](L) = n^{2g}`** for `n ≥ 1` and `L` algebraically closed of characteristic zero
(`Standard.card_torsion_eq`, with `dim A_k = dim A` by `AV.baseChange_dim`). -/
theorem card_pow_eq_one [CharZero k] [IsAlgClosed L] {n : ℕ} (hn : 0 < n) :
    Nat.card {u : SAV.spec k L ⟶ (jac 𝒥 k).toOver // u ^ n = 1} =
      n ^ (2 * (ofTC 𝒥.J).dimNat) := by
  have hd : (ofTC (jac 𝒥 k)).dimNat = (ofTC 𝒥.J).dimNat := by
    unfold SAV.AbVar.dimNat
    rw [show (ofTC (jac 𝒥 k)).dim = ((ofTC 𝒥.J).baseChange k).dim from rfl, AV.baseChange_dim]
  rw [← hd, ← Standard.card_torsion_eq (ofTC (jac 𝒥 k)) L hn]
  exact Nat.card_congr (Equiv.subtypeEquiv Additive.ofMul fun u => Iff.rfl)

/-- A point `(x, u)` of `C_N` from `x ∈ X(L)` and `u ∈ A(L)` with `ι(x) = [N] u`. -/
def liftPoint {N : ℕ} (x : SAV.spec k L ⟶ X.baseChange k) (u : SAV.spec k L ⟶ (jac 𝒥 k).toOver)
    (h : x ≫ abelEmbedding 𝒥 z = u ^ N) : SAV.spec k L ⟶ cover 𝒥 z N :=
  pullback.lift x u (h.trans (comp_mulMap 𝒥 k u N).symm)

@[simp]
theorem liftPoint_toCurve {N : ℕ} (x : SAV.spec k L ⟶ X.baseChange k)
    (u : SAV.spec k L ⟶ (jac 𝒥 k).toOver) (h : x ≫ abelEmbedding 𝒥 z = u ^ N) :
    liftPoint 𝒥 z L x u h ≫ toCurve 𝒥 z N = x :=
  pullback.lift_fst _ _ _

@[simp]
theorem liftPoint_toJac {N : ℕ} (x : SAV.spec k L ⟶ X.baseChange k)
    (u : SAV.spec k L ⟶ (jac 𝒥 k).toOver) (h : x ≫ abelEmbedding 𝒥 z = u ^ N) :
    liftPoint 𝒥 z L x u h ≫ toJac 𝒥 z N = u :=
  pullback.lift_snd _ _ _

/-- `ι(x) = [N] u` for a point `(x, u)` of `C_N`. -/
theorem toCurve_abelEmbedding_pow {N : ℕ} (y : SAV.spec k L ⟶ cover 𝒥 z N) :
    (y ≫ toCurve 𝒥 z N) ≫ abelEmbedding 𝒥 z = (y ≫ toJac 𝒥 z N) ^ N := by
  rw [Category.assoc, toCurve_abelEmbedding, ← Category.assoc, comp_mulMap]

/-- **`#𝒯_b = M^{2g} #𝒯`** (draft §2 l.26–28), for `M` prime to `p`. The map
`(x, u) ↦ x` sends `𝒯_b` onto `𝒯`. Its fibre over `x` is the set of prime-to-`p` torsion `u`
with `[M p^b] u = ι(x)`. As `[p^b]` is bijective on prime-to-`p` torsion and every solution of
`[M] v = w` is prime-to-`p` torsion when `w` is, the fibre is a torsor under `A[M](k̄)`, which has
`M^{2g}` points in characteristic zero. -/
theorem card_coverTorsionPoints [CharZero k] [IsAlgClosed L] {M p : ℕ} [Fact p.Prime]
    (hM : M.Coprime p) (b : ℕ) :
    Nat.card (coverTorsionPoints 𝒥 z L M p b) =
      M ^ (2 * (ofTC 𝒥.J).dimNat) * Nat.card (torsionPoints 𝒥 z L p) := by
  have hp : p.Prime := Fact.out
  have hM0 : M ≠ 0 := by
    rintro rfl
    exact hp.one_lt.ne' (Nat.coprime_zero_left p |>.mp hM)
  have hcard := fun n (hn : 0 < n) => card_pow_eq_one 𝒥 L (k := k) hn
  let F : torsionPoints 𝒥 z L p → Type := fun x =>
    {u : SAV.spec k L ⟶ (jac 𝒥 k).toOver //
      u ^ (M * p ^ b) = x.1 ≫ abelEmbedding 𝒥 z ∧ orderOf u ≠ 0 ∧ (orderOf u).Coprime p}
  let e₁ : coverTorsionPoints 𝒥 z L M p b ≃ Σ x : torsionPoints 𝒥 z L p, F x :=
    { toFun := fun y => ⟨⟨y.1 ≫ toCurve 𝒥 z _, by
          change orderOf (_ ≫ _) ≠ 0 ∧ (orderOf (_ ≫ _)).Coprime p
          rw [toCurve_abelEmbedding_pow]
          exact orderOf_coprime_of_dvd (orderOf_pow_dvd _) y.2.1 y.2.2⟩,
        ⟨y.1 ≫ toJac 𝒥 z _, (toCurve_abelEmbedding_pow 𝒥 z L y.1).symm, y.2⟩⟩
      invFun := fun x => ⟨liftPoint 𝒥 z L x.1.1 x.2.1 x.2.2.1.symm, by
          change orderOf (_ ≫ _) ≠ 0 ∧ (orderOf (_ ≫ _)).Coprime p
          rw [liftPoint_toJac]
          exact x.2.2.2⟩
      left_inv := fun y => Subtype.ext (by ext <;> simp)
      right_inv := fun x => Sigma.subtype_ext
        (Subtype.ext (liftPoint_toCurve 𝒥 z L _ _ x.2.2.1.symm))
        (liftPoint_toJac 𝒥 z L _ _ x.2.2.1.symm) }
  have hroot (x : torsionPoints 𝒥 z L p) : Nonempty (F x) := by
    obtain ⟨u, hu⟩ := exists_pow_eq_of_card hcard (Nat.pos_of_ne_zero hM0) hM b x.2.1 x.2.2
    exact ⟨⟨u, hu⟩⟩
  let e₂ (x : torsionPoints 𝒥 z L p) :
      F x ≃ {v : SAV.spec k L ⟶ (jac 𝒥 k).toOver // v ^ M = 1} :=
    let u₀ := Classical.choice (hroot x)
    fibreEquiv hM0 hM u₀.2.1 u₀.2.2.1 u₀.2.2.2
  rw [Nat.card_congr (e₁.trans ((Equiv.sigmaCongrRight e₂).trans (Equiv.sigmaEquivProd _ _))),
    Nat.card_prod, hcard M (Nat.pos_of_ne_zero hM0), mul_comm]

end SectionConjecture.LocalCover

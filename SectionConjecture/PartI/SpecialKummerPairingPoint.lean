import SectionConjecture.Standard.TateModuleH1
import SectionConjecture.Standard.WeilPairingTate

/-!
# The point of a character nonzero on `T_mult`

The argument of `SplitPieces.exists_weilPairing_point` (`PartI/SpecialKummerPairing.lean`;
`splitlocal.tex` l.98–104, `metrodisks.tex` l.28–47) for an abelian variety `A` with a good model
`𝒜` and an algebraically closed field `Ω`:

* `Standard.exists_mem_connectedTate_proj_one_eq`: a point of `A[p](Ω)` that reduces to `0` is
  the image of an element of the connected part `L` of the Tate module;
* `Standard.pow_smul_ne_of_isUnit`: if a character of `M[p^b]` takes a unit value at `t`, then
  `p^{b-1} t` is not `p^{b-1} s` for any `s` in its kernel;
* `Standard.AbelIso.exists_weilPairing_ne_zero_of_isUnit`: so some `P ∈ M[p]` is orthogonal to
  `p^{b-1} ker χ` and not to `p^{b-1} t`;
* `Standard.exists_weilPairing_point_of_orthogonal`: if `t ∈ T` is orthogonal to `L`, then `P` can
  be chosen not to reduce to `0`.

`AbelIso.tateForm_eq_zero_of_mem_multTate` (`Standard/WeilPairingTate.lean`) says that the elements
of `T_mult` are orthogonal to `L`.
-/

noncomputable section

open TauCeti SectionConjecture.AbelKummer

namespace SectionConjecture.Standard

/-- For `N = n`, the points of `M[N]` are those of `M[n]`. -/
theorem exists_coe_torsionBy_eq {M : Type*} [AddCommGroup M] {N n : ℕ} (h : N = n)
    (x : AddSubgroup.torsionBy M (N : ℤ)) :
    ∃ y : AddSubgroup.torsionBy M (n : ℤ), (y : M) = x := by
  subst h
  exact ⟨x, rfl⟩

/-- A point of `A[p](Ω)` that reduces to `0` is the image of an element of the connected part
`L ⊆ T` (`metrodisks.tex` l.28–47): lift it to `u ∈ T`. The reduction of `u` is `p w` with `w ∈ U`,
and `w` is the reduction of some `v ∈ T`, so `u - p v ∈ L`. -/
theorem exists_mem_connectedTate_proj_one_eq {k Ω : Type} [Field k] [CharZero k] [Field Ω]
    [Algebra k Ω] [IsAlgClosed Ω] {A : SAV.AbVar k} {O : ValuationSubring k} (𝒜 : A.GoodModel O)
    {W : ValuationSubring Ω} (hW : W.comap (algebraMap k Ω) = O) (p : ℕ) [Fact p.Prime]
    (P : TateModuleLevel p (A.Point Ω) 1) (hP : 𝒜.reduction hW (P : A.Point Ω) = 0) :
    ∃ l ∈ 𝒜.connectedTate hW p, TateModule.proj 1 l = P := by
  obtain ⟨r, hr⟩ := AV.tate_card A Ω p
  obtain ⟨u, rfl⟩ := TateModule.proj_surjective (fun i ↦
    TateModule.tateModuleTransition_surjective_of_natCard (Fact.out : p.Prime).ne_zero hr i) 1 P
  obtain ⟨w, hw⟩ := (TateModule.proj_eq_zero_iff 1 (𝒜.tateReduction hW p u)).1 (Subtype.ext hP)
  obtain ⟨v, rfl⟩ := tateReduction_surjective 𝒜 hW p w
  refine ⟨u - (p : ℤ_[p]) ^ 1 • v, ?_, ?_⟩
  · change 𝒜.tateReduction hW p _ = 0
    rw [map_sub, map_smul, hw, sub_self]
  · rw [map_sub, (TateModule.proj_eq_zero_iff 1 _).2 ⟨v, rfl⟩, sub_zero]

/-- If a character `χ` of `M[p^b]`, `b ≥ 1`, takes a unit value at `t`, then `p^{b-1} t` differs
from `p^{b-1} s` for every `s ∈ ker χ`: otherwise `p^{b-1} χ(t) = 0` in `ℤ/p^b`. -/
theorem pow_smul_ne_of_isUnit {M : Type*} [AddCommGroup M] {p b : ℕ} (hp : p.Prime) (hb : 1 ≤ b)
    (χ : AddSubgroup.torsionBy M ((p ^ b : ℕ) : ℤ) →+ ZMod (p ^ b))
    {t s : AddSubgroup.torsionBy M ((p ^ b : ℕ) : ℤ)} (ht : IsUnit (χ t)) (hs : χ s = 0) :
    p ^ (b - 1) • (s : M) ≠ p ^ (b - 1) • (t : M) := by
  intro h
  have h' : p ^ (b - 1) • s = p ^ (b - 1) • t := Subtype.ext h
  have h0 := congrArg χ h'
  rw [map_nsmul, map_nsmul, hs, smul_zero, nsmul_eq_mul, eq_comm, ht.mul_left_eq_zero,
    ZMod.natCast_eq_zero_iff, Nat.pow_dvd_pow_iff_le_right hp.one_lt] at h0
  omega

/-- **Separating a character of `M[p^b]` by the Weil pairing** (`splitlocal.tex` l.98–104): if
`M[p]` is finite and a character `χ` of `M[p^b]`, `b ≥ 1`, takes a unit value at `t`, there is
`P ∈ M[p]` with `e_p(p^{b-1} t, P) ≠ 0` and `e_p(p^{b-1} s, P) = 0` for every `s ∈ ker χ`. Indeed
the image of `ker χ` under `p^{b-1}` does not contain `p^{b-1} t` (`pow_smul_ne_of_isUnit`), and
`e_p` is nondegenerate (`AbelIso.exists_forall_mem_weilPairing_eq_zero`). -/
theorem AbelIso.exists_weilPairing_ne_zero_of_isUnit {Ω F : Type} [Field Ω] [Field F]
    [Algebra Ω F] {hF : IsFunctionField Ω F} [IsAlgClosed Ω] {M : Type*} [AddCommGroup M]
    (ab : AbelIso hF M) {p b : ℕ} [Fact p.Prime] [NeZero (p : Ω)]
    [Finite (AddSubgroup.torsionBy M (p : ℤ))] (hb : 1 ≤ b)
    (χ : AddSubgroup.torsionBy M ((p ^ b : ℕ) : ℤ) →+ ZMod (p ^ b))
    {t : AddSubgroup.torsionBy M ((p ^ b : ℕ) : ℤ)} (ht : IsUnit (χ t))
    {t₁ : AddSubgroup.torsionBy M (p : ℤ)} (ht₁ : (t₁ : M) = p ^ (b - 1) • (t : M)) :
    ∃ P, ab.weilPairing p t₁ P ≠ 0 ∧
      ∀ s : AddSubgroup.torsionBy M ((p ^ b : ℕ) : ℤ), χ s = 0 →
        ∀ x : AddSubgroup.torsionBy M (p : ℤ), (x : M) = p ^ (b - 1) • (s : M) →
          ab.weilPairing p x P = 0 := by
  let q := (nsmulAddMonoidHom (α := M) (p ^ (b - 1))).comp
    ((AddSubgroup.torsionBy M ((p ^ b : ℕ) : ℤ)).subtype.comp χ.ker.subtype)
  let H := q.range.comap (AddSubgroup.torsionBy M (p : ℤ)).subtype
  have htH : t₁ ∉ H := by
    rintro ⟨⟨s, hs⟩, h⟩
    exact pow_smul_ne_of_isUnit Fact.out hb χ ht hs (h.trans ht₁)
  obtain ⟨P, hPH, hPt⟩ := ab.exists_forall_mem_weilPairing_eq_zero p H htH
  exact ⟨P, hPt, fun s hs x hx ↦ hPH x ⟨⟨s, hs⟩, hx.symm⟩⟩

/-- **The point of a character nonzero on the orthogonal of `L`** (`splitlocal.tex` l.98–104,
`metrodisks.tex` l.28–47), over any algebraically closed `Ω`. Let `t ∈ T` be orthogonal to the
connected part `L` for the Weil pairing of Abel data with values in `A(Ω)`. If a character `χ` of
`A[p^b](Ω)` takes a unit value on the image `t_b` of `t`, there is `P ∈ A[p](Ω)` that does not
reduce to `0` with `e_p(p^{b-1} s, P) = 0` for every `s ∈ ker χ`.

Proof. Some `P` is orthogonal to `p^{b-1} ker χ` and not to `t_1 = p^{b-1} t_b`
(`AbelIso.exists_weilPairing_ne_zero_of_isUnit`). If `P` reduced to `0`, it would be the image
of some `l ∈ L` (`exists_mem_connectedTate_proj_one_eq`), and `e(l, t) = 0` would give
`e_p(t_1, P) = 0`. -/
theorem exists_weilPairing_point_of_orthogonal {K Ω : Type} [Field K] [CharZero K] [Field Ω]
    [Algebra K Ω] [IsAlgClosed Ω] [CharZero Ω] {A : SAV.AbVar K} {O : ValuationSubring K}
    (𝒜 : A.GoodModel O) {W : ValuationSubring Ω} (hW : W.comap (algebraMap K Ω) = O)
    (p : ℕ) [Fact p.Prime] {b : ℕ} (hb : 1 ≤ b)
    (χ : AddSubgroup.torsionBy (A.Point Ω) ((p ^ b : ℕ) : ℤ) →+ ZMod (p ^ b))
    {F : Type} [Field F] [Algebra Ω F] {hF : IsFunctionField Ω F} (ab : AbelIso hF (A.Point Ω))
    {t : TateModule p (A.Point Ω)} (ht : ∀ l ∈ 𝒜.connectedTate hW p, ab.tateForm p l t = 0)
    (hunit : IsUnit (χ (TateModule.proj b t))) [NeZero (p : Ω)] :
    ∃ P : AddSubgroup.torsionBy (A.Point Ω) (p : ℤ), 𝒜.reduction hW (P : A.Point Ω) ≠ 0 ∧
      ∀ s : AddSubgroup.torsionBy (A.Point Ω) ((p ^ b : ℕ) : ℤ), χ s = 0 →
        ∀ x : AddSubgroup.torsionBy (A.Point Ω) (p : ℤ),
          (x : A.Point Ω) = p ^ (b - 1) • (s : A.Point Ω) → ab.weilPairing p x P = 0 := by
  have hp : p.Prime := Fact.out
  have : NeZero ((p ^ 1 : ℕ) : Ω) := by rwa [pow_one]
  obtain ⟨r, hr⟩ := AV.tate_card A Ω p
  have : Finite (AddSubgroup.torsionBy (A.Point Ω) (p : ℤ)) := by
    have h : Finite (AddSubgroup.torsionBy (A.Point Ω) ((p ^ 1 : ℕ) : ℤ)) :=
      Nat.finite_of_card_ne_zero (by rw [hr 1]; exact (pow_pos (pow_pos hp.pos 1) r).ne')
    rwa [pow_one] at h
  -- `A[p]` and the first level of the Tate module have the same points
  obtain ⟨t₁, ht₁⟩ := exists_coe_torsionBy_eq (pow_one p) (TateModule.proj 1 t)
  obtain ⟨P, hPt, hP⟩ := ab.exists_weilPairing_ne_zero_of_isUnit hb χ hunit
    (ht₁.trans (TateModule.coe_proj_eq_pow_sub_nsmul t hb))
  obtain ⟨P', hP'⟩ := exists_coe_torsionBy_eq (pow_one p).symm P
  refine ⟨P, fun hP0 ↦ hPt ?_, hP⟩
  rw [← hP'] at hP0
  obtain ⟨l, hl, rfl⟩ := exists_mem_connectedTate_proj_one_eq 𝒜 hW p P' hP0
  exact (ab.weilPairing_eq_zero_comm p).1 (ab.weilPairing_eq_zero_of_eq (pow_one p)
    hP' ht₁.symm (ab.weilPairing_proj_eq_zero p (ht l hl) 1))

end SectionConjecture.Standard

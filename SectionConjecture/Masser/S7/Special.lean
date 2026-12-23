import SectionConjecture.Masser.S4.GEq
import SectionConjecture.Masser.S7.Philippon
import SectionConjecture.Masser.S7.Subgroups
import SectionConjecture.Masser.S5.Coordinates
import SectionConjecture.Masser.S7.Special.Dim

/-!
# S7c. Masser's special zero estimate (Masser 1984, §2, Proposition)

We apply the zero estimate S7b to `𝔾_a × E` (`ProjGroup.gaProd`) with
`Σ = {s (1, P) : s ≤ S₁}`, `S₁ = ⌈c⌉ D ^ (g + 1)`, and the homogenization `segreHom ℓ D Q`
of `Q` in Segre coordinates. Since `dim (𝔾_a × E) ≤ g + 1` (`dim_gaProd_le`), the sums of
`dim (𝔾_a × E)` elements of `Σ` are among the `s (1, P)` with `s ≤ (g + 1) S₁`. Let `H` be
the subgroup given by S7b.

* If `π_ℂ(H)` is finite, it is `0`; the `s (1, P)` are distinct modulo `H`, and
  `S₁ + 1 ≤ #(Σ mod H) · deg H ≤ c D ^ (g + 1) ≤ S₁`, a contradiction.
* Otherwise `H = ℂ × B` with `B` finite (`eq_prod_of_infinite_fst`), and
  `#{s P : s ≤ S₁} ≤ #B · #(Σ mod H) ≤ deg H · #(Σ mod H) ≤ S₁`, so two of the `s P` with
  `s ≤ S₁` coincide.
-/

open scoped SectionConjecture.Masser.PS SectionConjecture.Masser.Hilbert

open scoped Pointwise
open MvPolynomial

namespace SectionConjecture.Masser

noncomputable section

variable {σ : Type} [Fintype σ]

namespace S7c

/-- Sums of `k` elements of `{m • γ : m ≤ S}` are multiples `m • γ` with `m ≤ k S`. -/
theorem exists_eq_nsmul_of_mem_nsmul {G : Type*} [AddCommMonoid G] (γ : G) (S k : ℕ) {x : G}
    (hx : x ∈ k • ((fun m : ℕ => m • γ) '' Set.Iio (S + 1))) : ∃ m ≤ k * S, x = m • γ := by
  induction k generalizing x with
  | zero =>
    rw [zero_nsmul, Set.mem_zero] at hx
    exact ⟨0, by simp, by rw [hx, zero_nsmul]⟩
  | succ k ih =>
    rw [succ_nsmul, Set.mem_add] at hx
    obtain ⟨a, ha, b, ⟨m', hm', rfl⟩, rfl⟩ := hx
    obtain ⟨m, hm, rfl⟩ := ih ha
    rw [Set.mem_Iio] at hm'
    exact ⟨m + m', by rw [Nat.succ_mul]; exact Nat.add_le_add hm (by omega), by rw [add_nsmul]⟩

/-- A finite image of an additive subgroup of `ℂ × G` in `ℂ` is `0`. -/
theorem fst_eq_zero_of_finite {G : Type*} [AddCommGroup G] (H : AddSubgroup (ℂ × G))
    (hH : (Prod.fst '' (H : Set (ℂ × G))).Finite) {p : ℂ × G} (hp : p ∈ H) : p.1 = 0 := by
  by_contra hne
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ => (k • p).1) (fun a b h => ?_)
    (fun k => show (k • p).1 ∈ Prod.fst '' (H : Set (ℂ × G)) from
      ⟨k • p, H.nsmul_mem hp k, rfl⟩) hH
  simpa [hne] using h

/-- The zero estimate S7b for `𝔾_a × E`, stated on `ℂ × E.G`. -/
theorem zero_estimate_gaProd (E : ProjGroup σ) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ D : ℕ, 1 ≤ D → ∀ T : Finset (ℂ × E.G), 0 ∈ T →
      ∀ p : MvPolynomial (Fin 2 × σ) ℂ, (∃ m ≤ D, p.IsHomogeneous m) →
      (∀ x ∈ PS.dim (Set.range E.gaProdι) • (T : Set (ℂ × E.G)),
        eval (E.gaProdι x).rep p = 0) →
      (∃ x : ℂ × E.G, eval (E.gaProdι x).rep p ≠ 0) →
      ∃ H : AddSubgroup (ℂ × E.G), E.gaProd.IsAlgSubgroup H ∧ H ≠ ⊤ ∧
        (((QuotientAddGroup.mk : ℂ × E.G → (ℂ × E.G) ⧸ H) '' (T : Set (ℂ × E.G))).ncard : ℝ) *
            PS.deg (E.gaProdι '' H) ≤
          c * (D : ℝ) ^ (PS.dim (Set.range E.gaProdι) - PS.dim (E.gaProdι '' H)) :=
  ProjGroup.zero_estimate E.gaProd

end S7c

open S7c PS

theorem special_zero_estimate (E : ProjGroup σ) (hE : E.IsSimple) (U : Uniformization E)
    (ℓ : Fin (U.g + 1) → σ → ℤ)
    (hℓ : ∀ Q : MvPolynomial (Fin U.g) ℂ, Q ≠ 0 → ∃ x : E.G, PS.lin (ℓ 0) (E.ι x) ≠ 0 ∧
      MvPolynomial.eval (fun i => PS.lin (ℓ i.succ) (E.ι x) / PS.lin (ℓ 0) (E.ι x)) Q ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ D : ℕ, 1 ≤ D → ∀ (P : E.G) (Q : MvPolynomial (Option (Fin U.g)) ℂ),
      Q ≠ 0 → Q.totalDegree ≤ D →
      (∀ s : ℕ, (s : ℝ) ≤ C * (D : ℝ) ^ (U.g + 1) →
        PS.lin (ℓ 0) (E.ι (s • P)) ≠ 0 ∧
        MvPolynomial.eval (Option.elim · (s : ℂ) fun i =>
          PS.lin (ℓ i.succ) (E.ι (s • P)) / PS.lin (ℓ 0) (E.ι (s • P))) Q = 0) →
      ∃ s₀ : ℕ, 1 ≤ s₀ ∧ (s₀ : ℝ) ≤ C * (D : ℝ) ^ (2 * U.g + 1) ∧ s₀ • P = 0 := by
  classical
  obtain ⟨c, hc1, hc⟩ := zero_estimate_gaProd E
  set n := dim (Set.range E.gaProdι)
  have hn : n ≤ U.g + 1 := by
    have : n ≤ dim (Set.range E.ι) + 1 := dim_gaProd_le E
    rwa [← U.g_eq] at this
  refine ⟨(U.g + 1) * (c + 1), by positivity, fun D hD P Q hQ0 hQD hvan => ?_⟩
  by_contra hcon
  push Not at hcon
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  set S₁ := ⌈c⌉₊ * D ^ (U.g + 1) with hS₁def
  have hS₁le : (S₁ : ℝ) ≤ (c + 1) * (D : ℝ) ^ (U.g + 1) := by
    rw [hS₁def, Nat.cast_mul, Nat.cast_pow]
    gcongr
    exact (Nat.ceil_lt_add_one (by linarith)).le
  have hS₁ge : c * (D : ℝ) ^ (U.g + 1) ≤ S₁ := by
    rw [hS₁def, Nat.cast_mul, Nat.cast_pow]
    gcongr
    exact Nat.le_ceil c
  have hDpow : ∀ e ≤ U.g + 1, (D : ℝ) ^ e ≤ (D : ℝ) ^ (U.g + 1) := fun e he =>
    pow_le_pow_right₀ hD1 he
  -- the polynomial and the set `Σ`
  set p := segreHom ℓ D Q
  have hp : p.IsHomogeneous D := isHomogeneous_segreHom ℓ hQD
  set T : Finset (ℂ × E.G) := (Finset.range (S₁ + 1)).image fun m : ℕ => m • ((1 : ℂ), P)
  have hT0 : (0 : ℂ × E.G) ∈ T := Finset.mem_image.mpr ⟨0, by simp, zero_nsmul _⟩
  have hsmul : ∀ m : ℕ, m • ((1 : ℂ), P) = ((m : ℂ), m • P) := fun m => by
    rw [Prod.smul_mk, nsmul_eq_mul, mul_one]
  -- the value of `p` at `(z, x)`
  have heval : ∀ (z : ℂ) (x : E.G), PS.lin (ℓ 0) (E.ι x) ≠ 0 →
      (eval (E.gaProdι (z, x)).rep p = 0 ↔
        eval (Option.elim · z fun i => PS.lin (ℓ i.succ) (E.ι x) / PS.lin (ℓ 0) (E.ι x)) Q =
          0) := by
    intro z x hx
    show eval (PS.mk _ (E.gaProdRep_ne_zero z x)).rep p = 0 ↔ _
    rw [PS.eval_mk_rep_eq_zero_iff hp, gaProdRep_eq_segreVec,
      eval_segreVec_segreHom ℓ hQD z _ hx, mul_eq_zero,
      or_iff_right (pow_ne_zero _ (show (∑ i, (ℓ 0 i : ℂ) * (E.ι x).rep i) ≠ 0 from hx))]
    rfl
  have hvanT : ∀ x ∈ n • (T : Set (ℂ × E.G)), eval (E.gaProdι x).rep p = 0 := by
    intro x hx
    have hx' : x ∈ n • ((fun m : ℕ => m • ((1 : ℂ), P)) '' Set.Iio (S₁ + 1)) := by
      rw [Finset.coe_image, Finset.coe_range] at hx
      exact hx
    obtain ⟨m, hm, rfl⟩ := exists_eq_nsmul_of_mem_nsmul _ _ _ hx'
    have hmR : (m : ℝ) ≤ (U.g + 1) * (c + 1) * (D : ℝ) ^ (U.g + 1) := by
      have h1 : (m : ℝ) ≤ (U.g + 1 : ℕ) * S₁ := by
        exact_mod_cast hm.trans (Nat.mul_le_mul_right _ hn)
      calc (m : ℝ) ≤ (U.g + 1 : ℕ) * S₁ := h1
        _ ≤ (U.g + 1 : ℕ) * ((c + 1) * (D : ℝ) ^ (U.g + 1)) := by gcongr
        _ = (U.g + 1) * (c + 1) * (D : ℝ) ^ (U.g + 1) := by push_cast; ring
    obtain ⟨hl0, hQm⟩ := hvan m hmR
    rw [hsmul]
    exact (heval _ _ hl0).mpr hQm
  have hne : ∃ x : ℂ × E.G, eval (E.gaProdι x).rep p ≠ 0 := by
    obtain ⟨z, x, hx, hQx⟩ := exists_eval_ne_zero (fun x : E.G => PS.lin (ℓ 0) (E.ι x) ≠ 0)
      (fun x i => PS.lin (ℓ i.succ) (E.ι x) / PS.lin (ℓ 0) (E.ι x)) hℓ hQ0
    exact ⟨(z, x), fun h => hQx ((heval z x hx).mp h)⟩
  obtain ⟨H, hHalg, hHtop, hcount⟩ := hc D hD T hT0 p ⟨D, le_rfl, hp⟩ hvanT hne
  have hcount' : (((QuotientAddGroup.mk : ℂ × E.G → (ℂ × E.G) ⧸ H) ''
      (T : Set (ℂ × E.G))).ncard : ℝ) * deg (E.gaProdι '' (H : Set (ℂ × E.G))) ≤
        c * (D : ℝ) ^ (U.g + 1) :=
    hcount.trans (mul_le_mul_of_nonneg_left (hDpow _ ((Nat.sub_le _ _).trans hn)) (by linarith))
  have hdeg0 : 0 ≤ deg (E.gaProdι '' (H : Set (ℂ × E.G))) := by
    obtain ⟨k, -, hk⟩ := exists_deg_eq (E.gaProdι '' (H : Set (ℂ × E.G)))
      ⟨_, 0, H.zero_mem, rfl⟩
    rw [hk]
    positivity
  rcases (Prod.fst '' (H : Set (ℂ × E.G))).finite_or_infinite with hfin | hinf
  · -- `π_ℂ(H) = 0`: the points of `Σ` are distinct modulo `H`
    have hinj : Set.InjOn (QuotientAddGroup.mk : ℂ × E.G → (ℂ × E.G) ⧸ H)
        (T : Set (ℂ × E.G)) := by
      intro a ha b hb hab
      simp only [T, Finset.coe_image, Set.mem_image, Finset.mem_coe] at ha hb
      obtain ⟨m, -, rfl⟩ := ha
      obtain ⟨m', -, rfl⟩ := hb
      have h0 := fst_eq_zero_of_finite H hfin (QuotientAddGroup.eq.mp hab)
      rw [hsmul, hsmul] at h0 ⊢
      simp only [Prod.fst_add, Prod.fst_neg, neg_add_eq_zero, Nat.cast_inj] at h0
      rw [h0]
    have hcard : (T : Set (ℂ × E.G)).ncard = S₁ + 1 := by
      rw [Set.ncard_coe_finset, Finset.card_image_of_injective _ fun a b h => ?_,
        Finset.card_range]
      have := congrArg Prod.fst h
      rw [hsmul, hsmul] at this
      simpa using this
    obtain ⟨k, hk, hdk⟩ := exists_deg_eq (E.gaProdι '' (H : Set (ℂ × E.G)))
      ⟨_, 0, H.zero_mem, rfl⟩
    rw [hinj.ncard_image, hcard, hdk] at hcount'
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have : ((S₁ + 1 : ℕ) : ℝ) ≤ ((S₁ + 1 : ℕ) : ℝ) * k := le_mul_of_one_le_right (by positivity) hk1
    push_cast at this hcount'
    linarith
  · -- `H = ℂ × B`, `B` finite
    obtain ⟨B, hBfin, rfl⟩ := ProjGroup.eq_prod_of_infinite_fst E hE H hHalg hHtop hinf
    have hdegB := ProjGroup.card_le_deg_gaProd_prod E B hBfin
    set A : Finset E.G := (Finset.range (S₁ + 1)).image fun m : ℕ => m • P
    let φ : E.G → (ℂ × E.G) ⧸ (⊤ : AddSubgroup ℂ).prod B := fun x => QuotientAddGroup.mk (0, x)
    have hφ : ∀ m : ℕ, φ (m • P) = QuotientAddGroup.mk (m • ((1 : ℂ), P)) := by
      intro m
      refine QuotientAddGroup.eq.mpr (AddSubgroup.mem_prod.mpr ⟨AddSubgroup.mem_top _, ?_⟩)
      rw [hsmul]
      simp
    have hset : (QuotientAddGroup.mk : ℂ × E.G → (ℂ × E.G) ⧸ (⊤ : AddSubgroup ℂ).prod B) ''
        (T : Set (ℂ × E.G)) = (A.image φ : Set _) := by
      ext q
      simp only [T, A, Finset.coe_image, Set.mem_image, Finset.mem_coe]
      constructor
      · rintro ⟨_, ⟨m, hm, rfl⟩, rfl⟩
        exact ⟨m • P, ⟨m, hm, rfl⟩, hφ m⟩
      · rintro ⟨_, ⟨m, hm, rfl⟩, rfl⟩
        exact ⟨_, ⟨m, hm, rfl⟩, (hφ m).symm⟩
    -- the multiples `m P`, `m ≤ S₁`, are distinct
    have hAcard : A.card = S₁ + 1 := by
      rw [Finset.card_image_of_injOn, Finset.card_range]
      intro a ha b hb hab
      simp only [Finset.coe_range, Set.mem_Iio] at ha hb
      by_contra hne
      have key : ∀ a b : ℕ, a < b → b < S₁ + 1 → a • P = b • P → False := by
        intro a b hab' hb' he
        obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_lt hab'
        refine hcon (s + 1) (by omega) ?_ ?_
        · calc ((s + 1 : ℕ) : ℝ) ≤ S₁ := by exact_mod_cast (by omega : s + 1 ≤ S₁)
            _ ≤ (c + 1) * (D : ℝ) ^ (U.g + 1) := hS₁le
            _ ≤ (c + 1) * (D : ℝ) ^ (2 * U.g + 1) := by
                gcongr
                omega
            _ ≤ (U.g + 1) * ((c + 1) * (D : ℝ) ^ (2 * U.g + 1)) :=
                le_mul_of_one_le_left (by positivity)
                  (by linarith [(Nat.cast_nonneg U.g : (0 : ℝ) ≤ U.g)])
            _ = (U.g + 1) * (c + 1) * (D : ℝ) ^ (2 * U.g + 1) := by ring
        · have : a • P + (s + 1) • P = a • P + 0 := by
            rw [add_zero, ← add_nsmul, ← add_assoc, ← he]
          exact add_left_cancel this
      rcases lt_or_gt_of_ne hne with h | h
      · exact key a b h hb hab
      · exact key b a h ha hab.symm
    -- fibres of `φ` on `A` have at most `#B` elements
    have hfib : A.card ≤ hBfin.toFinset.card * (A.image φ).card := by
      refine Finset.card_le_mul_card_image _ _ fun q hq => ?_
      obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.mp hq
      refine Finset.card_le_card_of_injOn (fun x => x - x₀) (fun x hx => ?_)
        (fun x _ y _ h => sub_left_injective h)
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx
      have := QuotientAddGroup.eq.mp hx.2
      simp only [Set.Finite.mem_toFinset, SetLike.mem_coe]
      have h2 := (AddSubgroup.mem_prod.mp this).2
      simp only [Prod.snd_add, Prod.snd_neg] at h2
      convert B.neg_mem h2 using 1
      abel
    rw [hset, Set.ncard_coe_finset] at hcount'
    rw [hAcard, ← Set.ncard_eq_toFinset_card _ hBfin] at hfib
    have h1 : ((S₁ + 1 : ℕ) : ℝ) ≤ (B : Set E.G).ncard * (A.image φ).card := by
      exact_mod_cast hfib
    have h2 : ((B : Set E.G).ncard : ℝ) * (A.image φ).card ≤
        (A.image φ).card * deg (E.gaProdι '' ((⊤ : AddSubgroup ℂ).prod B : Set (ℂ × E.G))) := by
      rw [mul_comm]
      gcongr
    push_cast at h1
    linarith

end

end SectionConjecture.Masser

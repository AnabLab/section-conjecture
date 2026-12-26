import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Tactic.LinearCombination

/-!
# Extending partial embeddings of valued fields of residue characteristic zero

Let `V`, `U` be valuation rings of the fields `L`, `M`, and `ψ` a homomorphism from the residue
field of `V` to that of `U`. A homomorphism `φ : F → M` on a subfield `F` of `L` is `Good` if it maps
`F ∩ V` to `U` and induces `ψ` on residues. We extend good homomorphisms to `F(x)` in two cases,
which are the first two steps in the proof of the embedding theorem of Ax–Kochen and Ershov
(L. van den Dries, *Lectures on the model theory of valued fields*, LNM 2111, §5):

* for an element `x` that generates a given extension of the residue field, if `V` and `U` satisfy
  Hensel's lemma (`Good.exists_residue`);
* for an element `x` whose value is not a rational multiple of a value of `F`, if the image is
  chosen in the corresponding cut (`Good.exists_value`).
-/

namespace SectionConjecture.Standard.PartialEmbedding

open Polynomial

variable {L M : Type*} [Field L] [Field M]

/-- A relation on `F' × M` that respects the ring operations and is functional is the graph of a
ring homomorphism. -/
theorem exists_ringHom_of_rel (F' : Subfield L) (R : L → M → Prop) (h0 : ∀ m, R 0 m → m = 0)
    (h1 : R 1 1) (hadd : ∀ a b m n, R a m → R b n → R (a + b) (m + n))
    (hmul : ∀ a b m n, R a m → R b n → R (a * b) (m * n)) (hneg : ∀ a m, R a m → R (-a) (-m))
    (htot : ∀ a ∈ F', ∃ m, R a m) :
    ∃ φ : F' →+* M, (∀ a : F', R a (φ a)) ∧ ∀ (a : F') m, R a m → φ a = m := by
  choose! φ hφ using htot
  have huniq : ∀ a ∈ F', ∀ m, R a m → φ a = m := fun a ha m hm ↦ by
    have := hadd _ _ _ _ (hφ a ha) (hneg _ _ hm)
    rw [add_neg_cancel] at this
    exact add_neg_eq_zero.mp (h0 _ this)
  exact ⟨{  toFun := fun a ↦ φ a
            map_one' := huniq _ (one_mem F') _ h1
            map_mul' := fun a b ↦ huniq _ (mul_mem a.2 b.2) _ (hmul _ _ _ _ (hφ a a.2) (hφ b b.2))
            map_zero' := h0 _ (hφ 0 (zero_mem F'))
            map_add' := fun a b ↦
              huniq _ (add_mem a.2 b.2) _ (hadd _ _ _ _ (hφ a a.2) (hφ b b.2)) },
    fun a ↦ hφ a a.2, fun a ↦ huniq a a.2⟩

variable (V : ValuationSubring L) (U : ValuationSubring M) (ψ : V →+* IsLocalRing.ResidueField U)

/-- `b ∈ V` and `m ∈ U` have corresponding residues. -/
def Rel (b : L) (m : M) : Prop :=
  ∃ (hb : b ∈ V) (hm : m ∈ U), IsLocalRing.residue U ⟨m, hm⟩ = ψ ⟨b, hb⟩

/-- The homomorphism `φ` maps `F ∩ V` to `U` and induces `ψ` on residues. -/
def Good {F : Subfield L} (φ : F →+* M) : Prop := ∀ b : F, (b : L) ∈ V → Rel V U ψ b (φ b)

variable {V U ψ}

theorem residue_eq_zero_iff {m : M} (hm : m ∈ U) :
    IsLocalRing.residue U ⟨m, hm⟩ = 0 ↔ U.valuation m < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]

namespace Rel

variable {a b : L} {m n : M}

theorem one : Rel V U ψ 1 1 := ⟨one_mem _, one_mem _, (map_one (IsLocalRing.residue U)).trans
  (map_one ψ).symm⟩

theorem zero : Rel V U ψ 0 0 := ⟨zero_mem _, zero_mem _, (map_zero (IsLocalRing.residue U)).trans
  (map_zero ψ).symm⟩

theorem add (h : Rel V U ψ a m) (h' : Rel V U ψ b n) : Rel V U ψ (a + b) (m + n) := by
  obtain ⟨ha, hm, h⟩ := h
  obtain ⟨hb, hn, h'⟩ := h'
  refine ⟨add_mem ha hb, add_mem hm hn, ?_⟩
  rw [show (⟨m + n, _⟩ : U) = ⟨m, hm⟩ + ⟨n, hn⟩ from rfl, map_add, h, h', ← map_add]; rfl

theorem mul (h : Rel V U ψ a m) (h' : Rel V U ψ b n) : Rel V U ψ (a * b) (m * n) := by
  obtain ⟨ha, hm, h⟩ := h
  obtain ⟨hb, hn, h'⟩ := h'
  refine ⟨mul_mem ha hb, mul_mem hm hn, ?_⟩
  rw [show (⟨m * n, _⟩ : U) = ⟨m, hm⟩ * ⟨n, hn⟩ from rfl, map_mul, h, h', ← map_mul]; rfl

theorem neg (h : Rel V U ψ a m) : Rel V U ψ (-a) (-m) := by
  obtain ⟨ha, hm, h⟩ := h
  refine ⟨neg_mem ha, neg_mem hm, ?_⟩
  rw [show (⟨-m, _⟩ : U) = -⟨m, hm⟩ from rfl, map_neg, h, ← map_neg]; rfl

theorem sub (h : Rel V U ψ a m) (h' : Rel V U ψ b n) : Rel V U ψ (a - b) (m - n) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact h.add h'.neg

theorem pow (h : Rel V U ψ a m) (n : ℕ) : Rel V U ψ (a ^ n) (m ^ n) := by
  induction n with
  | zero => simpa using one
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul h

theorem sum {ι : Type*} (s : Finset ι) (f : ι → L) (g : ι → M)
    (h : ∀ i ∈ s, Rel V U ψ (f i) (g i)) : Rel V U ψ (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

variable (hψ : ∀ b : V, V.valuation (b : L) < 1 → ψ b = 0)
include hψ

theorem of_lt (ha : V.valuation a < 1) (hm : U.valuation m < 1) : Rel V U ψ a m :=
  ⟨V.mem_of_valuation_le_one _ ha.le, U.mem_of_valuation_le_one _ hm.le, by
    rw [hψ _ ha, residue_eq_zero_iff]; exact hm⟩

theorem lt_one_iff (h : Rel V U ψ a m) : U.valuation m < 1 ↔ V.valuation a < 1 := by
  obtain ⟨ha, hm, h⟩ := h
  rw [← residue_eq_zero_iff hm, h]
  refine ⟨fun h0 ↦ ?_, hψ ⟨a, ha⟩⟩
  by_contra hlt
  have h1 : V.valuation a = 1 := le_antisymm ((V.valuation_le_one_iff _).mpr ha) (not_lt.mp hlt)
  have ha0 : a ≠ 0 := by rintro rfl; simp at h1
  have ha' : a⁻¹ ∈ V := V.mem_of_valuation_le_one _ (by rw [map_inv₀, h1, inv_one])
  have h2 : ψ (⟨a, ha⟩ * ⟨a⁻¹, ha'⟩) = 1 := by
    rw [show (⟨a, ha⟩ * ⟨a⁻¹, ha'⟩ : V) = 1 from Subtype.ext (mul_inv_cancel₀ ha0), map_one]
  rw [map_mul, h0, zero_mul] at h2
  exact zero_ne_one h2

theorem eq_one_iff (h : Rel V U ψ a m) : U.valuation m = 1 ↔ V.valuation a = 1 := by
  have h1 := h.lt_one_iff hψ
  obtain ⟨ha, hm, -⟩ := h
  have ha := (V.valuation_le_one_iff _).mpr ha
  have hm := (U.valuation_le_one_iff _).mpr hm
  rw [← not_iff_not, ← Ne, ← Ne, ← lt_iff_le_and_ne.trans (and_iff_right hm),
    ← lt_iff_le_and_ne.trans (and_iff_right ha), h1]

theorem inv (h : Rel V U ψ a m) (ha : V.valuation a = 1) : Rel V U ψ a⁻¹ m⁻¹ := by
  have hm := (h.eq_one_iff hψ).mpr ha
  have ha0 : a ≠ 0 := by rintro rfl; simp at ha
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  have ha' : a⁻¹ ∈ V := V.mem_of_valuation_le_one _ (by rw [map_inv₀, ha, inv_one])
  have hm' : m⁻¹ ∈ U := U.mem_of_valuation_le_one _ (by rw [map_inv₀, hm, inv_one])
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨ha', hm', ?_⟩
  have h4 : ψ ⟨a, h1⟩ * ψ ⟨a⁻¹, ha'⟩ = 1 := by
    rw [← map_mul, show (⟨a, h1⟩ * ⟨a⁻¹, ha'⟩ : V) = 1 from Subtype.ext (mul_inv_cancel₀ ha0),
      map_one]
  have h5 : IsLocalRing.residue U ⟨m, h2⟩ * IsLocalRing.residue U ⟨m⁻¹, hm'⟩ = 1 := by
    rw [← map_mul, show (⟨m, h2⟩ * ⟨m⁻¹, hm'⟩ : U) = 1 from Subtype.ext (mul_inv_cancel₀ hm0),
      map_one]
  rw [h3] at h5
  exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one h4) (h5.trans h4.symm)

theorem of_sub_lt (h : Rel V U ψ a m) (hb : V.valuation (b - a) < 1) (hn : U.valuation (n - m) < 1) :
    Rel V U ψ b n := by
  have := h.add (of_lt hψ hb hn)
  rwa [add_sub_cancel, add_sub_cancel] at this

end Rel

namespace Good

variable {F : Subfield L} {φ : F →+* M} (hψ : ∀ b : V, V.valuation (b : L) < 1 → ψ b = 0)
  (hφ : Good V U ψ φ)
include hψ hφ

theorem le_iff (b c : F) : U.valuation (φ b) ≤ U.valuation (φ c) ↔
    V.valuation (b : L) ≤ V.valuation (c : L) := by
  have key : ∀ b c : F, V.valuation (b : L) < V.valuation (c : L) →
      U.valuation (φ b) < U.valuation (φ c) := by
    intro b c h
    have hc : 0 < V.valuation (c : L) := zero_le.trans_lt h
    have hc0 : (c : L) ≠ 0 := (Valuation.pos_iff _).mp hc
    have h1 : V.valuation ((b / c : F) : L) < 1 := by
      push_cast
      rwa [map_div₀, div_lt_one₀ hc]
    have h2 := ((hφ (b / c) (V.mem_of_valuation_le_one _ h1.le)).lt_one_iff hψ).mpr h1
    have hc' : 0 < U.valuation (φ c) := (Valuation.pos_iff _).mpr
      ((map_ne_zero φ).mpr fun h ↦ hc0 (congrArg Subtype.val h))
    rwa [map_div₀, map_div₀, div_lt_one₀ hc'] at h2
  constructor
  · intro h
    by_contra! h'
    exact (key _ _ h').not_ge h
  · intro h
    by_cases hc0 : c = 0
    · rw [hc0] at h ⊢
      have : (b : L) = 0 := by simpa using h
      rw [show b = 0 from Subtype.ext this]
    have hcL : (c : L) ≠ 0 := fun h ↦ hc0 (Subtype.ext h)
    have h1 : ((b / c : F) : L) ∈ V := by
      rw [← V.valuation_le_one_iff]; push_cast
      rw [map_div₀, div_le_one₀ ((Valuation.pos_iff _).mpr hcL)]; exact h
    obtain ⟨-, h2, -⟩ := hφ _ h1
    rwa [← U.valuation_le_one_iff, map_div₀, map_div₀,
      div_le_one₀ ((Valuation.pos_iff _).mpr ((map_ne_zero φ).mpr hc0))] at h2

theorem lt_iff (b c : F) : U.valuation (φ b) < U.valuation (φ c) ↔
    V.valuation (b : L) < V.valuation (c : L) := by
  rw [← not_le, ← not_le, hφ.le_iff hψ]

omit hφ in
/-- If the values of polynomials in `x` and in `y` correspond to each other, up to a set `S` of
corresponding values, then `φ` extends to `F(x)`. -/
theorem exists_extension {x : L} {y : M} (S : L → M → Prop)
    (h0 : ∀ f : F[X], f.eval₂ F.subtype x = 0 → f.eval₂ φ y = 0)
    (h1 : ∀ f : F[X], f.eval₂ F.subtype x ≠ 0 → ∃ s t, S s t ∧ s ≠ 0 ∧ t ≠ 0 ∧
      V.valuation (f.eval₂ F.subtype x / s) = 1 ∧
      Rel V U ψ (f.eval₂ F.subtype x / s) (f.eval₂ φ y / t))
    (hS : ∀ s t s' t', S s t → S s' t' → s ≠ 0 → s' ≠ 0 → s / s' ∈ V → Rel V U ψ (s / s') (t / t')) :
    ∃ (F' : Subfield L) (hF : F ≤ F') (φ' : F' →+* M), Good V U ψ φ' ∧
      (∀ a : F, φ' ⟨a, hF a.2⟩ = φ a) ∧ x ∈ F' ∧
      ∀ z ∈ F', z ≠ 0 → ∃ s t s' t', S s t ∧ S s' t' ∧ s ≠ 0 ∧ s' ≠ 0 ∧
        V.valuation z = V.valuation (s / s') := by
  let F' := (IntermediateField.adjoin F {x}).toSubfield
  have hF' : ∀ z ∈ F', ∃ f g : F[X], g.eval₂ F.subtype x ≠ 0 ∧
      z = f.eval₂ F.subtype x / g.eval₂ F.subtype x := by
    intro z hz
    obtain ⟨f, g, h⟩ := (IntermediateField.mem_adjoin_simple_iff F z).mp hz
    by_cases hg : aeval x g = 0
    · exact ⟨0, 1, by simp, by rw [h, hg]; simp⟩
    · exact ⟨f, g, hg, h⟩
  have h1' : ∀ f : F[X], f.eval₂ F.subtype x ≠ 0 → f.eval₂ φ y ≠ 0 := fun f hf h ↦ by
    obtain ⟨s, t, -, -, -, h2, h3⟩ := h1 f hf
    have := (h3.eq_one_iff hψ).mpr h2
    rw [h, zero_div, map_zero] at this
    exact zero_ne_one this
  let R : L → M → Prop := fun a m ↦ ∃ f g : F[X], g.eval₂ F.subtype x ≠ 0 ∧
    a = f.eval₂ F.subtype x / g.eval₂ F.subtype x ∧ m = f.eval₂ φ y / g.eval₂ φ y
  obtain ⟨φ', hφ', huniq⟩ := exists_ringHom_of_rel F' R
    (by
      rintro m ⟨f, g, hg, hf, rfl⟩
      rw [h0 f (by simpa [hg] using hf.symm), zero_div])
    ⟨1, 1, by simp, by simp, by simp⟩
    (by
      rintro _ _ _ _ ⟨f, g, hg, rfl, rfl⟩ ⟨f', g', hg', rfl, rfl⟩
      refine ⟨f * g' + g * f', g * g', ?_, ?_, ?_⟩
      · rw [eval₂_mul]; exact mul_ne_zero hg hg'
      · rw [eval₂_add, eval₂_mul, eval₂_mul, eval₂_mul, div_add_div _ _ hg hg']
      · rw [eval₂_add, eval₂_mul, eval₂_mul, eval₂_mul, div_add_div _ _ (h1' _ hg) (h1' _ hg')])
    (by
      rintro _ _ _ _ ⟨f, g, hg, rfl, rfl⟩ ⟨f', g', hg', rfl, rfl⟩
      refine ⟨f * f', g * g', ?_, ?_, ?_⟩
      · rw [eval₂_mul]; exact mul_ne_zero hg hg'
      · rw [eval₂_mul, eval₂_mul, div_mul_div_comm]
      · rw [eval₂_mul, eval₂_mul, div_mul_div_comm])
    (by
      rintro _ _ ⟨f, g, hg, rfl, rfl⟩
      exact ⟨-f, g, hg, by rw [eval₂_neg, neg_div], by rw [eval₂_neg, neg_div]⟩)
    (fun a ha ↦ by
      obtain ⟨f, g, hg, rfl⟩ := hF' a ha
      exact ⟨_, f, g, hg, rfl, rfl⟩)
  have hF : F ≤ F' := fun a ha ↦ (IntermediateField.adjoin F {x}).algebraMap_mem ⟨a, ha⟩
  refine ⟨F', hF, φ', ?_, ?_, IntermediateField.mem_adjoin_simple_self F x, ?_⟩
  · intro b hb
    obtain ⟨f, g, hg, hfg, hm⟩ := hφ' b
    rw [hm]
    by_cases hf : f.eval₂ F.subtype x = 0
    · rw [hfg, h0 f hf, hf, zero_div, zero_div]; exact Rel.zero
    obtain ⟨s, t, hst, hs, ht, h2, h3⟩ := h1 f hf
    obtain ⟨s', t', hst', hs', ht', h2', h3'⟩ := h1 g hg
    have h4 : s / s' ∈ V := by
      rw [← V.valuation_le_one_iff] at hb ⊢
      have h5 : (b : L) = (f.eval₂ F.subtype x / s) * (g.eval₂ F.subtype x / s')⁻¹ * (s / s') := by
        rw [hfg]; field_simp
      rwa [h5, map_mul, map_mul, map_inv₀, h2, h2', inv_one, one_mul, one_mul] at hb
    have h5 := (h3.mul (h3'.inv hψ h2')).mul (hS _ _ _ _ hst hst' hs hs' h4)
    convert h5 using 1
    · rw [hfg]; field_simp
    · have := h1' g hg
      field_simp
  · intro a
    exact huniq ⟨a, hF a.2⟩ (φ a) ⟨C a, 1, by simp, by simp, by simp⟩
  · intro z hz hz0
    obtain ⟨f, g, hg, rfl⟩ := hF' z hz
    obtain ⟨s, t, hst, hs, ht, h2, -⟩ := h1 f fun h ↦ hz0 (by rw [h, zero_div])
    obtain ⟨s', t', hst', hs', ht', h2', -⟩ := h1 g hg
    refine ⟨s, t, s', t', hst, hst', hs, hs', ?_⟩
    rw [map_div₀, div_eq_one_iff_eq ((_root_.map_ne_zero _).mpr hs)] at h2
    rw [map_div₀, div_eq_one_iff_eq ((_root_.map_ne_zero _).mpr hs')] at h2'
    rw [map_div₀, map_div₀, h2, h2']

/-- The case where all values of polynomials in `x` are values of `F`. -/
theorem exists_extension_of_forall {x : L} {y : M}
    (h0 : ∀ f : F[X], f.eval₂ F.subtype x = 0 → f.eval₂ φ y = 0)
    (h1 : ∀ f : F[X], f.eval₂ F.subtype x ≠ 0 → ∃ c : F, c ≠ 0 ∧
      V.valuation (f.eval₂ F.subtype x / c) = 1 ∧
      Rel V U ψ (f.eval₂ F.subtype x / c) (f.eval₂ φ y / φ c)) :
    ∃ (F' : Subfield L) (hF : F ≤ F') (φ' : F' →+* M), Good V U ψ φ' ∧
      (∀ a : F, φ' ⟨a, hF a.2⟩ = φ a) ∧ x ∈ F' ∧
      ∀ z ∈ F', z ≠ 0 → ∃ c : F, V.valuation z = V.valuation (c : L) := by
  obtain ⟨F', hF, φ', h2, h3, h4, h5⟩ := exists_extension (φ := φ) hψ (x := x) (y := y)
    (fun s t ↦ ∃ c : F, s = c ∧ t = φ c) h0
    (fun f hf ↦ by
      obtain ⟨c, hc, h, h'⟩ := h1 f hf
      exact ⟨c, φ c, ⟨c, rfl, rfl⟩, fun h ↦ hc (Subtype.ext h), (map_ne_zero φ).mpr hc, h, h'⟩)
    (by
      rintro _ _ _ _ ⟨c, rfl, rfl⟩ ⟨d, rfl, rfl⟩ _ _ h
      have := hφ (c / d) (by push_cast; exact h)
      rw [map_div₀] at this
      push_cast at this
      exact this)
  refine ⟨F', hF, φ', h2, h3, h4, fun z hz hz0 ↦ ?_⟩
  obtain ⟨_, _, _, _, ⟨c, rfl, rfl⟩, ⟨d, rfl, rfl⟩, -, -, h⟩ := h5 z hz hz0
  exact ⟨c / d, by rw [h]; push_cast; rfl⟩

end Good

end SectionConjecture.Standard.PartialEmbedding

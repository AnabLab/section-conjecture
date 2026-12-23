import SectionConjecture.Phase2.CollarSplit
import SectionConjecture.Standard.ProjectiveValuation

/-!
# Uniform valuation bounds on closed collars

For `prop:patching` in *The p-adic section conjecture*, a function regular
over the punctured line is bounded on every closed collar.
-/

namespace SectionConjecture.Phase2

private def invertInValuationSubring {M : Type*} [Field M]
    (V : ValuationSubring M) (q : M) (hq : q ∈ V) : ValuationSubring M :=
  V.ofLE
    { carrier := {z | ∃ n : ℕ, q ^ n * z ∈ V}
      zero_mem' := ⟨0, by simpa only [mul_zero] using V.zero_mem⟩
      one_mem' := ⟨0, by simpa only [pow_zero, one_mul] using V.one_mem⟩
      add_mem' := by
        rintro x y ⟨n, hn⟩ ⟨m, hm⟩
        refine ⟨n + m, ?_⟩
        rw [show q ^ (n + m) * (x + y) = q ^ m * (q ^ n * x) + q ^ n * (q ^ m * y) by
          rw [pow_add]
          ring]
        exact add_mem (mul_mem (pow_mem hq m) hn) (mul_mem (pow_mem hq n) hm)
      mul_mem' := by
        rintro x y ⟨n, hn⟩ ⟨m, hm⟩
        refine ⟨n + m, ?_⟩
        rw [show q ^ (n + m) * (x * y) = (q ^ n * x) * (q ^ m * y) by
          rw [pow_add]
          ring]
        exact mul_mem hn hm
      neg_mem' := by
        rintro x ⟨n, hn⟩
        exact ⟨n, by rw [mul_neg]; exact neg_mem hn⟩ }
    (fun z hz ↦ ⟨0, by rw [pow_zero, one_mul]; exact hz⟩)

variable {k F : Type} [Field k] [Field F] [Algebra k F]

local notation "K₀" => IntermediateField.adjoin F (Kbar k F : Set (Ω F))

/-- A single power of the residue prime bounds a function on all rank-one
valuations of the closed collar. The coarsening obtained by inverting the
residue prime is trivial on the algebraic constants. -/
theorem exists_uniform_pow_mul_mem_of_constants_bounded [CharZero k] (hF : IsCurveFunctionField k F)
    {p a b r : ℕ} (hr : 0 < r) (W : ValuationSubring (Ω F)) (hp : (p : Ω F)⁻¹ ∉ W)
    (hpow : ∀ c : Kbar k F, ∃ n : ℕ, (p : Ω F) ^ n * (c : Ω F) ∈ W)
    {t : K₀} {D : IntermediateField K₀ (Ω F)} (x : collarRing D t) :
    ∃ n : ℕ, ∀ V : ValuationSubring (Ω F), IsCoatom V →
      (∀ c : Kbar k F, (c : Ω F) ∈ V ↔ (c : Ω F) ∈ W) →
      V.valuation (p : Ω F) ^ b ≤ V.valuation (t : Ω F) ^ r →
      V.valuation (t : Ω F) ^ r ≤ V.valuation (p : Ω F) ^ a →
      (p : Ω F) ^ n * (x : Ω F) ∈ V := by
  classical
  by_contra! hbad
  let q : Ω F := p
  let s : Ω F := (t : Ω F) ^ r
  let g (n : ℕ) := q ^ n * (x : Ω F)
  have hq0 : q ≠ 0 := by
    intro hq
    exact hp (by change q⁻¹ ∈ W; rw [hq, inv_zero]; exact W.zero_mem)
  have hs0 : s ≠ 0 := by
    obtain ⟨V, _, _, hlow, _, _⟩ := hbad 0
    intro hs
    have hpos : 0 < V.valuation s := (pow_pos ((Valuation.pos_iff _).mpr hq0) b).trans_le
      (by rw [show s = (t : Ω F) ^ r from rfl, map_pow]; exact hlow)
    rw [hs, map_zero] at hpos
    exact (lt_irrefl 0) hpos
  let A : Set (Ω F) := ((Kbar k F : Set (Ω F)) ∩ (W : Set (Ω F))) ∪ {s, q ^ b / s}
  let pairs : Set (Ω F × Ω F) := {z | z.1 ∈ Set.range g ∧ z.2 = q⁻¹}
  have hfinite (S : Finset (Ω F)) :
      ∃ V : ValuationSubring (Ω F),
        (∀ y ∈ A, y ∈ V) ∧ (∀ y ∈ ({q⁻¹} : Set (Ω F)), y ∉ V) ∧
          ∀ y ∈ S, ∀ z, (y, z) ∈ pairs → (z ∈ V ↔ y ∈ V) := by
    let idx (y : Ω F) := if h : y ∈ Set.range g then Nat.find h else 0
    let N := S.sup idx
    obtain ⟨V, _, hconst, hlow, hupp, hnot⟩ := hbad N
    have hqV : q ∈ V := natCast_mem V.toSubring p
    have hlow' : V.valuation q ^ b ≤ V.valuation s := by
      rw [show s = (t : Ω F) ^ r from rfl, map_pow]
      exact hlow
    have hsV : s ∈ V := (V.valuation_le_one_iff _).mp (by
      rw [show s = (t : Ω F) ^ r from rfl, map_pow]
      exact hupp.trans (pow_le_one₀ zero_le ((V.valuation_le_one_iff q).mpr hqV)))
    have hdivV : q ^ b / s ∈ V := (V.valuation_le_one_iff _).mp (by
      rw [map_div₀, map_pow]
      exact (div_le_one₀ ((Valuation.pos_iff _).mpr hs0)).mpr hlow')
    have hqinv : q⁻¹ ∉ V := fun hmem ↦ hp ((hconst ((p : Kbar k F)⁻¹)).mp hmem)
    refine ⟨V, ?_, ?_, ?_⟩
    · rintro y (⟨hc, hy⟩ | (rfl | hy))
      · exact (hconst ⟨y, hc⟩).mpr hy
      · exact hsV
      · exact Set.mem_singleton_iff.mp hy ▸ hdivV
    · intro y hy
      rw [Set.mem_singleton_iff.mp hy]
      exact hqinv
    · intro y hy z hpair
      obtain ⟨hyg, rfl⟩ := hpair
      have hrep : g (idx y) = y := by
        dsimp only [idx]
        rw [dite_eq_left hyg]
        exact Nat.find_spec hyg
      have hle : idx y ≤ N := Finset.le_sup hy
      refine iff_of_false hqinv fun hyV ↦ ?_
      apply hnot
      have he : g N = q ^ (N - idx y) * y := by
        calc
          g N = q ^ (N - idx y) * g (idx y) := by
            change q ^ N * (x : Ω F) = q ^ (N - idx y) * (q ^ idx y * (x : Ω F))
            rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
          _ = q ^ (N - idx y) * y := by rw [hrep]
      rw [show (p : Ω F) ^ N * (x : Ω F) = g N from rfl, he]
      exact mul_mem (pow_mem hqV _) hyV
  obtain ⟨V, hAV, hnot, heq⟩ :=
    Standard.exists_valuationSubring_of_finite_membership_constraints A {q⁻¹} pairs hfinite
  let U := invertInValuationSubring V q (natCast_mem V.toSubring p)
  have hxU : (x : Ω F) ∉ U := by
    rintro ⟨n, hn⟩
    exact hnot q⁻¹ rfl ((heq (g n) q⁻¹ ⟨⟨n, rfl⟩, rfl⟩).mpr hn)
  have hcU (c : Kbar k F) : (c : Ω F) ∈ U := by
    obtain ⟨n, hn⟩ := hpow c
    refine ⟨n, hAV _ (.inl ⟨?_, hn⟩)⟩
    exact ((p : Kbar k F) ^ n * c).property
  have hsU : s ∈ U := ⟨0, by
    rw [pow_zero, one_mul]
    exact hAV _ (.inr (Set.mem_insert _ _))⟩
  have hsiU : s⁻¹ ∈ U := ⟨b, by
    rw [← div_eq_mul_inv]
    exact hAV _ (.inr (Set.mem_insert_of_mem _ rfl))⟩
  have hsval : U.valuation s = 1 := by
    refine le_antisymm ((U.valuation_le_one_iff _).mpr hsU) ?_
    have hi := (U.valuation_le_one_iff _).mpr hsiU
    rw [map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).mpr hs0)] at hi
    exact hi
  have htval : U.valuation (t : Ω F) = 1 := by
    apply (pow_left_inj₀ zero_le zero_le hr.ne').mp
    simpa only [s, map_pow, one_pow] using hsval
  have hproper : ∃ a : F, algebraMap F (Ω F) a ∉ U := by
    by_contra! h
    let j := (algebraMap F (Ω F)).codRestrict U.toSubring h
    exact hxU (LocalSubring.mem_of_isMax_of_isIntegral U.isMax_toLocalSubring
      (IsIntegral.map_of_comp_eq j (RingHom.id _) (RingHom.ext fun _ ↦ rfl)
        (Algebra.IsIntegral.isIntegral (R := F) (x : Ω F))))
  have : WeilCurves.FunctionField.IsFunctionField k F := hF.isFunctionField
  let Q : WeilCurves.FunctionField.Place k F :=
    ⟨U.comap (algebraMap F (Ω F)), by
      obtain ⟨a, ha⟩ := hproper
      exact fun he ↦ ha (show a ∈ U.comap (algebraMap F (Ω F)) from he ▸ trivial),
      fun z ↦ by
        change algebraMap F (Ω F) (algebraMap k F z) ∈ U
        rw [← IsScalarTower.algebraMap_apply]
        exact hcU (algebraMap k (Kbar k F) z)⟩
  exact hxU (x.property.2 (Place.ofWC Q) U (fun _ ↦ Q.mem_iff_ord_nonneg) htval)

/-- Uniform boundedness on a closed collar with integer endpoint exponents. -/
theorem exists_uniform_pow_mul_mem [CharZero k] (hF : IsCurveFunctionField k F)
    {p a b : ℕ} (W : ValuationSubring (Ω F)) (hp : (p : Ω F)⁻¹ ∉ W)
    (hpow : ∀ c : Kbar k F, ∃ n : ℕ, (p : Ω F) ^ n * (c : Ω F) ∈ W)
    {t : K₀} {D : IntermediateField K₀ (Ω F)} (x : collarRing D t) :
    ∃ n : ℕ, ∀ V : ValuationSubring (Ω F), IsCoatom V →
      (∀ c : Kbar k F, (c : Ω F) ∈ V ↔ (c : Ω F) ∈ W) →
      V.valuation (p : Ω F) ^ b ≤ V.valuation (t : Ω F) →
      V.valuation (t : Ω F) ≤ V.valuation (p : Ω F) ^ a →
      (p : Ω F) ^ n * (x : Ω F) ∈ V := by
  simpa only [pow_one] using
    (exists_uniform_pow_mul_mem_of_constants_bounded hF (a := a) (b := b) Nat.one_pos W hp hpow x)

end SectionConjecture.Phase2

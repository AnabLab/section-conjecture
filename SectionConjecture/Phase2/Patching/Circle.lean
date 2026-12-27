import SectionConjecture.Phase2.Patching.Points
import SectionConjecture.Phase2.Patching.Transfer

/-!
# Splitting over one circle

One step of the gluing in §3 (`prop:patching`) of *The p-adic section conjecture* (6 October 2026).
The splitting on a closed collar is given for functions regular over the punctured line of a
parameter `t`. We restrict it to the circle `|t| = |π|` about one branch point and read it as a
splitting of the cover of the affine curve `h ≠ ∞`.
-/

namespace SectionConjecture.Phase2

open Standard
open scoped TensorProduct

/-- Pull back a multiplicative seminorm along a ring homomorphism. -/
def comapSeminorm {R A : Type} [CommRing R] [CommRing A] (ψ : MulRingSeminorm A) (f : R →+* A) :
    MulRingSeminorm R where
  toFun x := ψ (f x)
  map_zero' := by rw [map_zero, map_zero]
  map_one' := by rw [map_one, map_one]
  map_mul' x y := by rw [map_mul, map_mul]
  add_le' x y := by rw [map_add]; exact map_add_le_add ψ _ _
  neg' x := by rw [map_neg, map_neg_eq_map]

/-- Pulling back a multiplicative seminorm evaluates it on the image of the argument. -/
@[simp] theorem comapSeminorm_apply {R A : Type} [CommRing R] [CommRing A] (ψ : MulRingSeminorm A)
    (f : R →+* A) (x : R) : comapSeminorm ψ f x = ψ (f x) := rfl

/-- The seminorm of a function with poles along `g` is controlled by the valuation ring attached
to the point, if `g` is invertible. -/
theorem seminorm_le_of_valuation_le {R M A : Type} [CommRing R] [Field M] [Algebra R M]
    [CommRing A] {V : ValuationSubring M} (ψ : MulRingSeminorm A) (g : R)
    (c : (awayRing R g : Subring M) →+* A) (hg : IsUnit (c (toAwayRing g g)))
    (hV : ∀ a b : R, V.valuation (algebraMap R M a) ≤ V.valuation (algebraMap R M b) →
      ψ (c (toAwayRing g a)) ≤ ψ (c (toAwayRing g b)))
    (x y : (awayRing R g : Subring M)) (hxy : V.valuation (x : M) ≤ V.valuation (y : M)) :
    ψ (c x) ≤ ψ (c y) := by
  obtain ⟨k, r, hr⟩ := x.2
  obtain ⟨l, s, hs⟩ := y.2
  have h1 : toAwayRing g (g ^ l * r) = toAwayRing (L := M) g g ^ (k + l) * x := by
    refine Subtype.ext ?_
    change algebraMap R M (g ^ l * r) = algebraMap R M g ^ (k + l) * x
    rw [map_mul, map_pow, ← hr, pow_add]
    ring
  have h2 : toAwayRing g (g ^ k * s) = toAwayRing (L := M) g g ^ (k + l) * y := by
    refine Subtype.ext ?_
    change algebraMap R M (g ^ k * s) = algebraMap R M g ^ (k + l) * y
    rw [map_mul, map_pow, ← hs, pow_add]
    ring
  have h3 : 0 < ψ (c (toAwayRing g g)) := by
    refine (apply_nonneg ψ _).lt_of_ne fun h ↦ ?_
    obtain ⟨b, hb⟩ := hg.exists_right_inv
    have := congrArg ψ hb
    rw [map_mul, ← h, zero_mul, map_one] at this
    exact zero_ne_one this
  have h4 := hV (g ^ l * r) (g ^ k * s) (by
    change V.valuation ((toAwayRing (L := M) g (g ^ l * r) : awayRing R g) : M) ≤
      V.valuation ((toAwayRing (L := M) g (g ^ k * s) : awayRing R g) : M)
    rw [h1, h2, Subring.coe_mul, Subring.coe_mul, map_mul, map_mul]
    exact mul_le_mul_of_nonneg_left hxy zero_le)
  rw [h1, h2, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow] at h4
  exact le_of_mul_le_mul_left h4 (pow_pos h3 _)

variable {K C X D E M : Type} [Field K] [IsAlgClosed K] [CharZero K] [NormedField C] [Algebra K C]
  [Field X] [Algebra K X] [WeilCurves.FunctionField.IsFunctionField K X]
  [Field D] [Algebra K D] [Algebra X D] [IsScalarTower K X D]
  [WeilCurves.FunctionField.IsFunctionField K D]
  [Field E] [Algebra K E] [Algebra X E] [IsScalarTower K X E]
  [WeilCurves.FunctionField.IsFunctionField K E]
  [Field M] [Algebra C M] [Algebra K M] [Algebra D M] [Algebra X M] [IsScalarTower K C M]
  [IsScalarTower K D M] [IsScalarTower K X M] [IsScalarTower X D M]

variable (K C) in
/-- The functions of the pullback to `D` of the punctured line of `t` have a point `φ` over the
circle `|t| = |π|` in the disk given by `|u| ≤ |ϖ|` (see *The p-adic section conjecture*, 6
October 2026, §3, `prop:patching`). -/
structure IsCirclePoint {T T' : Type} [CommRing T] [CommRing T'] [Algebra K T] [Algebra T T']
    (t u : T) (π ϖ : K) (φ : MulRingSeminorm T') : Prop where
  nonarchimedean : IsNonarchimedean φ
  constants : ∀ c : K, φ (algebraMap T T' (algebraMap K T c)) = ‖algebraMap K C c‖
  radius : φ (algebraMap T T' t) = ‖algebraMap K C π‖
  disk : φ (algebraMap T T' u) ≤ ‖algebraMap K C ϖ‖

variable (K C D E) in
/-- The cover `E / X` splits over the part of the circle `|t| = |π|` above `D` that lies in the disk
`|u| ≤ |ϖ|`. The splitting holds over every Banach algebra that receives the functions regular
over the punctured line of `t` and satisfies the bounds of the supremum over this circle (see
*The p-adic section conjecture*, 6 October 2026, §3, `prop:patching`). -/
def SplitsOnCircle {s : Set X} (t u : regularRing K s) (π ϖ : K) : Prop :=
  ∀ (A : Type) [NormedCommRing A] [CompleteSpace A]
    (f : integralClosure (regularRing K s) D →+* A),
    (∀ (x : integralClosure (regularRing K s) D) (n : ℕ),
      (∀ φ : MulRingSeminorm (integralClosure (regularRing K s) D),
        IsCirclePoint K C t u π ϖ φ → φ x ≤ ‖algebraMap K C ϖ‖ ^ n) →
      ‖f x‖ ≤ ‖algebraMap K C ϖ‖ ^ n) →
    ∃ ι : Type, Finite ι ∧
      letI := (f.comp (algebraMap (regularRing K s) _)).toAlgebra
      Nonempty (A ⊗[regularRing K s] integralClosure (regularRing K s) E ≃ₐ[A] (ι → A))

/-- A cover split over a circle in a punctured parameter chart is also split there when presented by
functions regular where `h` is finite (see *The p-adic section conjecture*, 6 October 2026, §3,
`prop:patching`). -/
theorem exists_split_circle {h t : X} {u : regularRing K {t, t⁻¹}} {π ϖ : K}
    (hsplit : SplitsOnCircle K C D E (regularRing.of (Set.mem_insert t {t⁻¹})) u π ϖ)
    {g : X} (hg0 : g ≠ 0) (hgh : g ∈ regularRing K {h}) (hgt : g ∈ regularRing K {t, t⁻¹})
    (h1 : ∀ P : WeilCurves.FunctionField.Place K X, h ∈ P.1 → ¬ (t ∈ P.1 ∧ t⁻¹ ∈ P.1) →
      g ∈ P.1.nonunits)
    (h2 : ∀ P : WeilCurves.FunctionField.Place K X, h ∉ P.1 → t ∈ P.1 → t⁻¹ ∈ P.1 →
      g ∈ P.1.nonunits)
    {s : Set M} (hs : algebraMap X M h ∈ s) {A : Type} [NormedCommRing A] [CompleteSpace A]
    {Ψ : Set (MulRingSeminorm (regularRing C s))} {a : regularRing C s →+* A}
    (ha : IsSupCompletion Ψ a)
    (hgu : ∀ g' : regularRing C s, (g' : M) = algebraMap X M g → IsUnit (a g'))
    (hΨ : ∀ φ ∈ Ψ, IsBerkovichPoint C φ ∧ ∀ V : ValuationSubring M,
      (∀ x y : regularRing C s, V.valuation (x : M) ≤ V.valuation (y : M) → φ x ≤ φ y) →
      (∀ x y : regularRing C s, φ y ≠ 0 → φ x ≤ φ y → V.valuation (x : M) ≤ V.valuation (y : M)) →
        V.valuation (algebraMap X M t) = V.valuation (algebraMap K M π) ∧
        V.valuation (algebraMap X M u) ≤ V.valuation (algebraMap K M ϖ))
    [Algebra (regularRing K {h}) A]
    (hA : ∀ (x : regularRing K {h}) (y : regularRing C s), algebraMap X M x = y →
      algebraMap _ A x = a y) :
    ∃ ι : Type, Finite ι ∧
      Nonempty (A ⊗[regularRing K {h}] integralClosure (regularRing K {h}) E ≃ₐ[A] (ι → A)) := by
  have hhs : algebraMap X M '' {h} ⊆ s := by rintro _ ⟨_, rfl, rfl⟩; exact hs
  let g' : regularRing C s := ⟨algebraMap X M g, algebraMap_mem_regularRing hhs hgh⟩
  have hg'0 : g' ≠ 0 := fun h ↦
    hg0 ((map_eq_zero (algebraMap X M)).mp (congrArg Subtype.val h))
  obtain ⟨c, hc⟩ := exists_lift_awayRing (L := M) (R := regularRing C s) Subtype.val_injective
    hg'0 a (hgu g' rfl)
  -- Functions regular over the punctured line have poles along `g`.
  have hD (x : integralClosure (regularRing K {t, t⁻¹}) D) :
      algebraMap D M x ∈ (awayRing (regularRing C s) g' : Subring M) := by
    obtain ⟨k, hk⟩ := mem_awayRing_regularRing (s' := {h}) g hgh (fun P hP hP' ↦ h1 P (hP h rfl)
      fun ht ↦ hP' (by rintro y (rfl | rfl); exacts [ht.1, ht.2]))
      (mem_regularRing_of_isIntegral.mp x.2)
    refine ⟨k, ⟨_, algebraMap_mem_regularRing (C := C) (s' := s) ?_ hk⟩, ?_⟩
    · rintro _ ⟨_, ⟨_, rfl, rfl⟩, rfl⟩
      rwa [← IsScalarTower.algebraMap_apply]
    · change algebraMap X M g ^ k * algebraMap D M x = algebraMap D M (algebraMap X D g ^ k * x)
      rw [map_mul, map_pow, ← IsScalarTower.algebraMap_apply]
  let f : integralClosure (regularRing K {t, t⁻¹}) D →+* A :=
    c.comp (((algebraMap D M).comp (algebraMap _ D)).codRestrict _ hD)
  obtain ⟨ι, hι, ⟨e⟩⟩ := hsplit A f fun x n hx ↦ by
    refine ha.norm_le_of_extension (by positivity) fun φ hφ ψ hψ hψ1 hψ2 ↦ ?_
    obtain ⟨hφB, hφV⟩ := hΨ φ hφ
    obtain ⟨V, hV1, hV2⟩ := exists_valuationSubring_of_seminorm (R := regularRing C s) (M := M)
      Subtype.val_injective φ hφB.1
    obtain ⟨hVt, hVu⟩ := hφV V hV1 hV2
    have hle := seminorm_le_of_valuation_le (V := V) ψ g' c (by rw [hc]; exact hgu g' rfl)
      fun x y hxy ↦ by rw [hc, hc, hψ, hψ]; exact hV1 x y hxy
    have hconst (z : K) (y : awayRing (regularRing C s) g') (hy : (y : M) = algebraMap K M z) :
        ψ (c y) = ‖algebraMap K C z‖ := by
      have : y = toAwayRing g' (algebraMap C _ (algebraMap K C z)) :=
        Subtype.ext (hy.trans (IsScalarTower.algebraMap_apply K C M z))
      rw [this, hc, hψ, hφB.2]
    have hπ (z : K) : algebraMap K M z ∈ (awayRing (regularRing C s) g' : Subring M) :=
      (IsScalarTower.algebraMap_apply K C M z) ▸ algebraMap_mem_awayRing (L := M) g'
        (algebraMap C (regularRing C s) (algebraMap K C z))
    have hX (y : regularRing K {t, t⁻¹}) : algebraMap D M (algebraMap (regularRing K {t, t⁻¹})
        (integralClosure (regularRing K {t, t⁻¹}) D) y) = algebraMap X M y :=
      (IsScalarTower.algebraMap_apply X D M (y : X)).symm
    refine hx (comapSeminorm ψ f) ⟨fun x y ↦ ?_, fun z ↦ hconst z _ ?_, ?_, ?_⟩
    · rw [comapSeminorm_apply, map_add]
      exact hψ2 hφB.1 _ _
    · exact (hX _).trans (IsScalarTower.algebraMap_apply K X M z).symm
    · refine le_antisymm ((hle _ ⟨_, hπ π⟩ ?_).trans_eq (hconst π _ rfl))
        ((hconst π ⟨_, hπ π⟩ rfl).symm.trans_le (hle _ _ ?_))
      · exact (congrArg V.valuation (hX _)).trans_le hVt.le
      · exact hVt.ge.trans_eq
          (congrArg V.valuation (hX (regularRing.of (Set.mem_insert t {t⁻¹})))).symm
    · refine (hle _ ⟨_, hπ ϖ⟩ ?_).trans_eq (hconst ϖ _ rfl)
      exact (congrArg V.valuation (hX _)).trans_le hVu
  refine ⟨ι, hι, ?_⟩
  let : Algebra (regularRing K {t, t⁻¹}) A := (f.comp (algebraMap _ _)).toAlgebra
  let gh : regularRing K {h} := ⟨g, hgh⟩
  let gt : regularRing K {t, t⁻¹} := ⟨g, hgt⟩
  have hXM (x : (awayRing (regularRing K {h}) gh : Subring X)) :
      algebraMap X M x ∈ (awayRing (regularRing C s) g' : Subring M) := by
    obtain ⟨x, k, r, hr⟩ := x
    refine ⟨k, ⟨_, algebraMap_mem_regularRing (C := C) hhs r.2⟩, ?_⟩
    change algebraMap X M g ^ k * algebraMap X M x = algebraMap X M r
    rw [← map_pow, ← map_mul]
    exact congrArg _ hr
  let cX : (awayRing (regularRing K {h}) gh : Subring X) →+* A :=
    c.comp (((algebraMap X M).comp (Subring.subtype _)).codRestrict _ hXM)
  have hE1 (L : Type) [Field L] [Algebra K L] [Algebra X L] [IsScalarTower K X L]
      [WeilCurves.FunctionField.IsFunctionField K L]
      (x : integralClosure (regularRing K {t, t⁻¹}) L) :
      ∃ k : ℕ, algebraMap X L g ^ k * (x : L) ∈ integralClosure (regularRing K {h}) L := by
    obtain ⟨k, hk⟩ := mem_awayRing_regularRing (s' := {h}) g hgh (fun P hP hP' ↦ h1 P (hP h rfl)
      fun ht ↦ hP' (by rintro y (rfl | rfl); exacts [ht.1, ht.2]))
      (mem_regularRing_of_isIntegral.mp x.2)
    exact ⟨k, mem_regularRing_of_isIntegral.mpr hk⟩
  have hE2 (L : Type) [Field L] [Algebra K L] [Algebra X L] [IsScalarTower K X L]
      [WeilCurves.FunctionField.IsFunctionField K L]
      (x : integralClosure (regularRing K {h}) L) :
      ∃ k : ℕ, algebraMap X L g ^ k * (x : L) ∈ integralClosure (regularRing K {t, t⁻¹}) L := by
    obtain ⟨k, hk⟩ := mem_awayRing_regularRing (s := {h}) (s' := {t, t⁻¹}) g hgt
      (fun P hP hP' ↦ h2 P (fun hh ↦ hP' (by rintro y rfl; exact hh)) (hP t (by simp))
        (hP t⁻¹ (by simp))) (mem_regularRing_of_isIntegral.mp x.2)
    exact ⟨k, mem_regularRing_of_isIntegral.mpr hk⟩
  have hself {s : Set X} {x : X} (hx : x ∈ integralClosure (regularRing K s) X) :
      x ∈ regularRing K s := by
    have := mem_regularRing_of_isIntegral.mp hx
    rwa [Algebra.algebraMap_self, RingHom.coe_id, Set.image_id] at this
  obtain ⟨e'⟩ := nonempty_algEquiv_of_away (A := A) (E := E) (X := X) (R := regularRing K {h})
    (S := integralClosure (regularRing K {h}) E) (R₁ := regularRing K {t, t⁻¹})
    (S₁ := integralClosure (regularRing K {t, t⁻¹}) E) Subtype.val_injective Subtype.val_injective
    Subtype.val_injective Subtype.val_injective (fun _ ↦ rfl) (fun _ ↦ rfl) (g := gh) (g₁ := gt)
    (fun h ↦ hg0 (congrArg Subtype.val h)) rfl
    (fun r ↦ by
      obtain ⟨k, hk⟩ := hE2 X (algebraMap _ _ r)
      exact ⟨k, ⟨_, hself hk⟩, rfl⟩)
    (fun r ↦ by
      obtain ⟨k, hk⟩ := hE1 X (algebraMap _ _ r)
      exact ⟨k, ⟨_, hself hk⟩, rfl⟩)
    (fun x ↦ (hE2 E x).imp fun k hk ↦ ⟨⟨_, hk⟩, rfl⟩)
    (fun x ↦ (hE1 E x).imp fun k hk ↦ ⟨⟨_, hk⟩, rfl⟩) cX
    (fun r ↦ (hA r ⟨_, algebraMap_mem_regularRing (C := C) hhs r.2⟩ rfl).trans (hc _).symm)
    (fun r ↦ congrArg c (Subtype.ext (IsScalarTower.algebraMap_apply X D M (r : X)).symm))
  exact ⟨e'.trans e⟩

end SectionConjecture.Phase2

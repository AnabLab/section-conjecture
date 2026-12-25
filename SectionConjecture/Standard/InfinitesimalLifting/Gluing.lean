import SectionConjecture.Standard.InfinitesimalLifting.SquareZero
import Mathlib.AlgebraicGeometry.Gluing

/-!
# Patching on principal opens

Compatible lifts glue by descent for morphisms of schemes. Separately, induction
on the ideal of elements admitting a local lift reduces an arbitrary principal
cover to the case of two coprime elements.
-/

open AlgebraicGeometry CategoryTheory Limits

namespace SectionConjecture.Standard

variable {D D' : Type} [CommRing D] [CommRing D']

/-- Compatible lifts on a principal-open cover glue to a lift on the source spectrum. -/
theorem exists_lift_of_compatible_localizations {ι : Type} {X Y : Scheme.{0}} (f : X ⟶ Y)
    (g : D →+* D') (a : Spec (.of D') ⟶ X) (b : Spec (.of D) ⟶ Y)
    (r : ι → D) (hr : Ideal.span (Set.range r) = ⊤)
    (q : ∀ i, Spec (.of (Localization.Away (r i))) ⟶ X)
    (hqa : ∀ i, Spec.map (CommRingCat.ofHom (Localization.awayMap g (r i))) ≫ q i =
      Spec.map (CommRingCat.ofHom (algebraMap D' (Localization.Away (g (r i))))) ≫ a)
    (hqb : ∀ i, q i ≫ f =
      Spec.map (CommRingCat.ofHom (algebraMap D (Localization.Away (r i)))) ≫ b)
    (hq : ∀ (i j : ι) (T : Type) [CommRing T] (α : Localization.Away (r i) →+* T)
      (β : Localization.Away (r j) →+* T),
      α.comp (algebraMap D _) = β.comp (algebraMap D _) →
        Spec.map (CommRingCat.ofHom α) ≫ q i = Spec.map (CommRingCat.ofHom β) ≫ q j) :
    ∃ l : Spec (.of D) ⟶ X, Spec.map (CommRingCat.ofHom g) ≫ l = a ∧ l ≫ f = b := by
  let d (i : ι) : Spec (.of (Localization.Away (r i))) ⟶ Spec (.of D) :=
    Spec.map (CommRingCat.ofHom (algebraMap D (Localization.Away (r i))))
  let 𝒰 := (Scheme.affineOpenCoverOfSpanRangeEqTop (R := CommRingCat.of D) r hr).openCover
  have he (i j : ι) : pullback.fst (d i) (d j) ≫ q i = pullback.snd (d i) (d j) ≫ q j := by
    let P := pullback (d i) (d j)
    let e := P.isoSpec.inv
    let α := (Spec.preimage (e ≫ pullback.fst (d i) (d j))).hom
    let β := (Spec.preimage (e ≫ pullback.snd (d i) (d j))).hom
    have hα : Spec.map (CommRingCat.ofHom α) = e ≫ pullback.fst (d i) (d j) :=
      Spec.map_preimage _
    have hβ : Spec.map (CommRingCat.ofHom β) = e ≫ pullback.snd (d i) (d j) :=
      Spec.map_preimage _
    have hab : α.comp (algebraMap D _) = β.comp (algebraMap D _) := by
      have h : (e ≫ pullback.fst (d i) (d j)) ≫ d i =
          (e ≫ pullback.snd (d i) (d j)) ≫ d j := by
        rw [Category.assoc, Category.assoc, pullback.condition]
      dsimp only [d] at hα hβ h
      rw [← hα, ← hβ, ← Spec.map_comp, ← Spec.map_comp] at h
      exact congrArg CommRingCat.Hom.hom (Spec.map_injective h)
    refine (cancel_epi e).mp ?_
    rw [← Category.assoc, ← Category.assoc, ← hα, ← hβ]
    exact hq i j _ α β hab
  let l := 𝒰.glueMorphisms q he
  have hl (i : ι) : d i ≫ l = q i := 𝒰.ι_glueMorphisms q he i
  refine ⟨l, ?_, ?_⟩
  · have hr' : Ideal.span (Set.range (g ∘ r)) = ⊤ := by
      rw [Set.range_comp, ← Ideal.map_span, hr, Ideal.map_top]
    let 𝒰' := (Scheme.affineOpenCoverOfSpanRangeEqTop (R := CommRingCat.of D') (g ∘ r) hr').openCover
    refine 𝒰'.hom_ext _ _ fun i ↦ ?_
    change ι at i
    let d' := Spec.map (CommRingCat.ofHom (algebraMap D' (Localization.Away (g (r i)))))
    let q' := Spec.map (CommRingCat.ofHom (Localization.awayMap g (r i)))
    change d' ≫ Spec.map (CommRingCat.ofHom g) ≫ l = d' ≫ a
    have hcomm : d' ≫ Spec.map (CommRingCat.ofHom g) = q' ≫ d i := by
      dsimp [d', q', d]
      rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
      exact congrArg (fun α ↦ Spec.map (CommRingCat.ofHom α)) (IsLocalization.map_comp _).symm
    rw [← Category.assoc, hcomm, Category.assoc, hl]
    exact hqa i
  · refine 𝒰.hom_ext _ _ fun i ↦ ?_
    change ι at i
    change d i ≫ l ≫ f = d i ≫ b
    rw [← Category.assoc, hl]
    exact hqb i

/-- Two lifts that agree on their overlap glue if the two principal opens cover the spectrum. -/
theorem exists_lift_of_compatible_pair {X Y : Scheme.{0}} (f : X ⟶ Y)
    (g : D →+* D') (a : Spec (.of D') ⟶ X) (b : Spec (.of D) ⟶ Y)
    (r s : D) (hrs : IsCoprime r s)
    (l₁ : Spec (.of (Localization.Away r)) ⟶ X)
    (l₂ : Spec (.of (Localization.Away s)) ⟶ X)
    (h₁a : Spec.map (CommRingCat.ofHom (Localization.awayMap g r)) ≫ l₁ =
      Spec.map (CommRingCat.ofHom (algebraMap D' (Localization.Away (g r)))) ≫ a)
    (h₁b : l₁ ≫ f = Spec.map (CommRingCat.ofHom (algebraMap D (Localization.Away r))) ≫ b)
    (h₂a : Spec.map (CommRingCat.ofHom (Localization.awayMap g s)) ≫ l₂ =
      Spec.map (CommRingCat.ofHom (algebraMap D' (Localization.Away (g s)))) ≫ a)
    (h₂b : l₂ ≫ f = Spec.map (CommRingCat.ofHom (algebraMap D (Localization.Away s))) ≫ b)
    (h : ∀ (T : Type) [CommRing T] (α : Localization.Away r →+* T)
      (β : Localization.Away s →+* T), α.comp (algebraMap D _) = β.comp (algebraMap D _) →
        Spec.map (CommRingCat.ofHom α) ≫ l₁ = Spec.map (CommRingCat.ofHom β) ≫ l₂) :
    ∃ l : Spec (.of D) ⟶ X, Spec.map (CommRingCat.ofHom g) ≫ l = a ∧ l ≫ f = b := by
  let t (i : Bool) : D := if i then s else r
  let q (i : Bool) : Spec (.of (Localization.Away (t i))) ⟶ X :=
    match i with
    | false => l₁
    | true => l₂
  have hrange : Set.range t = {r, s} := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      cases i <;> simp [t]
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rintro (rfl | rfl)
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩
  have ht : Ideal.span (Set.range t) = ⊤ := by
    rw [hrange, Ideal.eq_top_iff_one, Ideal.mem_span_pair]
    exact hrs
  refine exists_lift_of_compatible_localizations f g a b t ht q ?_ ?_ ?_
  · intro i
    cases i
    · exact h₁a
    · exact h₂a
  · intro i
    cases i
    · exact h₁b
    · exact h₂b
  · intro i j
    cases i <;> cases j <;> intro T _ α β hαβ
    · have he : α = β := IsLocalization.ringHom_ext (.powers (t false)) hαβ
      rw [he]
    · exact h T α β hαβ
    · exact (h T β α hαβ.symm).symm
    · have he : α = β := IsLocalization.ringHom_ext (.powers (t true)) hαβ
      rw [he]

/-- The lifting problem for a thickening has a solution on the principal open defined by `r`. -/
def HasLiftAway {X Y : Scheme} (f : X ⟶ Y) {D D' : Type} [CommRing D] [CommRing D']
    (g : D →+* D') (a : Spec (.of D') ⟶ X) (b : Spec (.of D) ⟶ Y) (r : D) : Prop :=
  ∃ l : Spec (.of (Localization.Away r)) ⟶ X,
    Spec.map (CommRingCat.ofHom (Localization.awayMap g r)) ≫ l =
      Spec.map (CommRingCat.ofHom (algebraMap D' (Localization.Away (g r)))) ≫ a ∧
    l ≫ f = Spec.map (CommRingCat.ofHom (algebraMap D (Localization.Away r))) ≫ b

private theorem awayMap_algebraMap_comp (g : D →+* D') (r : D) :
    (Localization.awayMap g r).comp (algebraMap D (Localization.Away r)) =
      (algebraMap D' (Localization.Away (g r))).comp g :=
  IsLocalization.map_comp _

private theorem HasLiftAway.baseChange {X Y : Scheme} {f : X ⟶ Y}
    {g : D →+* D'} {a : Spec (.of D') ⟶ X} {b : Spec (.of D) ⟶ Y} {r : D}
    (hl : HasLiftAway f g a b r) {A A' : Type} [CommRing A] [CommRing A']
    (i : D →+* A) (i' : D' →+* A') (q : A →+* A') (hq : q.comp i = i'.comp g)
    (hi : IsUnit (i r)) :
    ∃ l : Spec (.of A) ⟶ X,
      Spec.map (CommRingCat.ofHom q) ≫ l = Spec.map (CommRingCat.ofHom i') ≫ a ∧
      l ≫ f = Spec.map (CommRingCat.ofHom i) ≫ b := by
  obtain ⟨l, hl₁, hl₂⟩ := hl
  have hi' : IsUnit (i' (g r)) := by
    rw [← RingHom.comp_apply, ← hq, RingHom.comp_apply]
    exact hi.map q
  let j : Localization.Away r →+* A := IsLocalization.Away.lift r hi
  let j' : Localization.Away (g r) →+* A' := IsLocalization.Away.lift (g r) hi'
  have hj : j.comp (algebraMap D (Localization.Away r)) = i := IsLocalization.Away.lift_comp r hi
  have hj' : j'.comp (algebraMap D' (Localization.Away (g r))) = i' :=
    IsLocalization.Away.lift_comp (g r) hi'
  have hcomm : q.comp j = j'.comp (Localization.awayMap g r) := by
    apply IsLocalization.ringHom_ext (.powers r)
    rw [RingHom.comp_assoc, hj, RingHom.comp_assoc, awayMap_algebraMap_comp,
      ← RingHom.comp_assoc, hj', hq]
  refine ⟨Spec.map (CommRingCat.ofHom j) ≫ l, ?_, ?_⟩
  · rw [← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, hcomm, CommRingCat.ofHom_comp,
      Spec.map_comp_assoc, hl₁, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, hj']
  · rw [Category.assoc, hl₂, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, hj]

private theorem HasLiftAway.zero {X Y : Scheme} (f : X ⟶ Y)
    (g : D →+* D') (a : Spec (.of D') ⟶ X) (b : Spec (.of D) ⟶ Y) :
    HasLiftAway f g a b 0 := by
  have hzero : (0 : Localization.Away (0 : D)) = 1 := by
    apply isUnit_zero_iff.mp
    simpa using (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (0 : D)) (0 : D))
  have : Subsingleton (Localization.Away (0 : D)) := subsingleton_iff_zero_eq_one.mp hzero
  have : Subsingleton (Localization.Away (g (0 : D))) := by
    apply subsingleton_iff_zero_eq_one.mp
    rw [← map_zero (Localization.awayMap g 0), hzero, map_one]
  have : IsEmpty (Spec (.of (Localization.Away (0 : D)))) :=
    inferInstanceAs (IsEmpty (PrimeSpectrum (Localization.Away (0 : D))))
  have : IsEmpty (Spec (.of (Localization.Away (g (0 : D))))) :=
    inferInstanceAs (IsEmpty (PrimeSpectrum (Localization.Away (g (0 : D)))))
  let hinit : Limits.IsInitial (Spec (.of (Localization.Away (0 : D)))) := isInitialOfIsEmpty
  let hinit' : Limits.IsInitial (Spec (.of (Localization.Away (g (0 : D))))) := isInitialOfIsEmpty
  exact ⟨hinit.to X, hinit'.hom_ext _ _, hinit.hom_ext _ _⟩

private theorem HasLiftAway.of_dvd {X Y : Scheme} {f : X ⟶ Y}
    {g : D →+* D'} {a : Spec (.of D') ⟶ X} {b : Spec (.of D) ⟶ Y} {r t : D}
    (hl : HasLiftAway f g a b r) (ht : r ∣ t) :
    HasLiftAway f g a b t :=
  hl.baseChange _ _ _ (awayMap_algebraMap_comp g t) (IsLocalization.Away.isUnit_of_dvd t ht)

/-- For the infinitesimal lifting used in the proof of the first jets lemma (manuscript §2,
`lem:firstjet`), gluing over principal opens generating the unit ideal follows from gluing over two
principal opens. This is the gluing step of Stacks Project, Tag 02H6. -/
theorem exists_lift_of_smooth_of_span_of_pair {X Y : Scheme.{0}} (f : X ⟶ Y) [Smooth f]
    (g : D →+* D') (hg : Function.Surjective g) (h₂ : ∀ s t, g s = 0 → g t = 0 → s * t = 0)
    (a : Spec (.of D') ⟶ X) (b : Spec (.of D) ⟶ Y)
    (h : a ≫ f = Spec.map (CommRingCat.ofHom g) ≫ b) (s : Set D) (hs : Ideal.span s = ⊤)
    (hloc : ∀ r ∈ s, HasLiftAway f g a b r)
    (hpair : ∀ {A A' : Type} [CommRing A] [CommRing A'] (q : A →+* A')
      (_hq : Function.Surjective q) (_hsq : ∀ s t, q s = 0 → q t = 0 → s * t = 0)
      (u : Spec (.of A') ⟶ X) (v : Spec (.of A) ⟶ Y)
      (_huv : u ≫ f = Spec.map (CommRingCat.ofHom q) ≫ v) (r s : A),
      IsCoprime r s → HasLiftAway f q u v r → HasLiftAway f q u v s →
        ∃ l : Spec (.of A) ⟶ X, Spec.map (CommRingCat.ofHom q) ≫ l = u ∧ l ≫ f = v) :
    ∃ l : Spec (.of D) ⟶ X, Spec.map (CommRingCat.ofHom g) ≫ l = a ∧ l ≫ f = b := by
  have hclosure : ∀ t ∈ Ideal.span s, HasLiftAway f g a b t := by
    intro t ht
    induction ht using Submodule.span_induction with
    | mem r hr => exact hloc r hr
    | zero => exact HasLiftAway.zero f g a b
    | smul z r _ hr => exact hr.of_dvd ⟨z, mul_comm z r⟩
    | add r t _ _ hr ht =>
      -- On the open defined by r + t, the opens defined by r and t cover.
      let i := algebraMap D (Localization.Away (r + t))
      let i' := algebraMap D' (Localization.Away (g (r + t)))
      let q := Localization.awayMap g (r + t)
      have hq : q.comp i = i'.comp g := awayMap_algebraMap_comp g (r + t)
      let u := Spec.map (CommRingCat.ofHom i') ≫ a
      let v := Spec.map (CommRingCat.ofHom i) ≫ b
      have huv : u ≫ f = Spec.map (CommRingCat.ofHom q) ≫ v := by
        dsimp only [u, v]
        rw [Category.assoc, h, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, ← hq,
          CommRingCat.ofHom_comp, Spec.map_comp_assoc]
      have hcop : IsCoprime (i r) (i t) := by
        have hunit : IsUnit (i (r + t)) := IsLocalization.Away.algebraMap_isUnit _
        obtain ⟨w, hw⟩ := isUnit_iff_exists_inv.mp hunit
        refine ⟨w, w, ?_⟩
        rw [← mul_add, ← map_add, mul_comm, hw]
      have hrestrict (z : D) (hz : HasLiftAway f g a b z) : HasLiftAway f q u v (i z) := by
        let j := algebraMap (Localization.Away (r + t)) (Localization.Away (i z))
        let j' := algebraMap (Localization.Away (g (r + t))) (Localization.Away (q (i z)))
        let p := Localization.awayMap q (i z)
        have hp : p.comp j = j'.comp q := awayMap_algebraMap_comp q (i z)
        have hcomp : p.comp (j.comp i) = (j'.comp i').comp g := by
          rw [← RingHom.comp_assoc, hp, RingHom.comp_assoc, hq, ← RingHom.comp_assoc]
        have hunit : IsUnit ((j.comp i) z) :=
          IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (i z)) (i z)
        obtain ⟨l, hl₁, hl₂⟩ := hz.baseChange (j.comp i) (j'.comp i') p hcomp hunit
        exact ⟨l, by simpa only [u, CommRingCat.ofHom_comp, Spec.map_comp_assoc] using hl₁,
          by simpa only [v, CommRingCat.ofHom_comp, Spec.map_comp_assoc] using hl₂⟩
      have hsurj : Function.Surjective q :=
        Localization.awayMap_surjective_iff.mpr fun y => by
          obtain ⟨z, rfl⟩ := hg y
          exact ⟨z, 0, by simp⟩
      exact hpair q hsurj (awayMap_mul_eq_zero g h₂ _) u v huv _ _ hcop
        (hrestrict r hr) (hrestrict t ht)
  have h1 := hclosure 1 (by simp [hs])
  obtain ⟨l, hl₁, hl₂⟩ := h1.baseChange (RingHom.id D) (RingHom.id D') g (by simp) (by simp)
  exact ⟨l, by simpa using hl₁, by simpa using hl₂⟩

end SectionConjecture.Standard

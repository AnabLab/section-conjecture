import SectionConjecture.Standard.HochschildSerreCorner
import SectionConjecture.Standard.HochschildSerreMiddleCup.Edge

/-!
# Products of classes of filtration one, by dimension shifting

Let `P : M × M → M₂` be a pairing of continuous representations of `G`. Write `X₁ = C(G, X) ⧸ X` and
`X₂ = (X₁)₁`. Applying `C(G, -) ⧸ -` in each variable gives a pairing
`shiftPairing P : M₁ × M₁ → (M₂)₂`. This file proves its two compatibilities with cup products:

* over `N` (`edgeTwo_shiftPairing`): the edge maps `M₁ᴺ → H¹(N, M)` and `(M₂)₂ᴺ → H²(N, M₂)` take it
  to minus the cup product, with the factors exchanged;
* over `G` (`cup_shiftPairing_eq_zero`): if `x`, `y ∈ H²(G, M)` are the connecting images of `x₁`,
  `y₁ ∈ H¹(G, M₁)` and `x ⌣ y = 0` in `H⁴(G, M₂)`, then `y₁ ⌣ x₁ = 0` in `H²(G, (M₂)₂)`.
-/

namespace SectionConjecture.Standard.MiddleCup

open CategoryTheory TauCeti _root_.ContinuousCohomology TauCeti.ContinuousCohomology
open SectionConjecture.Foundations SectionConjecture.Foundations.ContinuousCoinduction
open SectionConjecture.Foundations.CornerShift
open TauCeti.ContinuousCohomology (coeffMap degreeZeroClass)

variable {k : Type} [CommRing k] [TopologicalSpace k]
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The product of the classes of two invariant vectors. -/
theorem cup_degreeZeroClass_degreeZeroClass {X Y Z : TopRep.{0} k G} (P : TopPairing X Y Z)
    (u : X.V) (v : Y.V) (hu : ∀ g : G, X.ρ g u = u) (hv : ∀ g : G, Y.ρ g v = v)
    (huv : ∀ g : G, Z.ρ g (P.bil u v) = P.bil u v) :
    P.cup 0 0 (degreeZeroClass X u hu) (degreeZeroClass Y v hv) =
      degreeZeroClass Z (P.bil u v) huv :=
  (cup_degreeZeroClass P 0 _ v hv).trans (TauCeti.ContinuousCohomology.map_degreeZeroClass
    (X := X) (ContinuousMonoidHom.id G) (evalRight P v hv) u hu)

section Abstract

variable {X Y Z : TopRep.{0} k G}

/-- Graded commutativity in bidegree `(0, 1)`. -/
theorem cup_zero_one_eq_flip (P : TopPairing X Y Z) (a : continuousCohomology 0 X)
    (b : continuousCohomology 1 Y) : P.cup 0 1 a b = P.flip.cup 1 0 b a := by
  rw [P.cup_zero_eq_flip 1 a b]
  rw [ContinuousCohomology.degreeCast_rfl, Iso.refl_hom, ConcreteCategory.id_apply]

/-- If `b ⌣ a = 0` for the opposite pairing, then `a ⌣ b = 0`. -/
theorem cup_eq_zero_of_flip (P : TopPairing X Y Z) {m n : ℕ} {a : continuousCohomology m X}
    {b : continuousCohomology n Y} (h : P.flip.cup n m b a = 0) : P.cup m n a b = 0 := by
  rw [cup_eq_signed_flip, h, smul_zero, _root_.map_zero]

variable {M Y M₁ M₂ Y₂ C₁ Y₃ C₂ : TopRep.{0} k G} {ι : M ⟶ Y} {κ : Y ⟶ M₁} {ι₂ : M₂ ⟶ Y₂}
  {κ₂ : Y₂ ⟶ C₁} {ι₃ : C₁ ⟶ Y₃} {κ₃ : Y₃ ⟶ C₂}
  (P : TopPairing M M M₂) (P' : TopPairing M Y Y₂) (P'' : TopPairing M M₁ C₁)
  (hι : ∀ w x, ι₂.hom (P.bil w x) = P'.bil w (ι.hom x))
  (hκ : ∀ w y, κ₂.hom (P'.bil w y) = P''.bil w (κ.hom y))
  (R' : TopPairing M₁ Y Y₃) (R'' : TopPairing M₁ M₁ C₂)
  (hι' : ∀ w x, ι₃.hom (P''.flip.bil w x) = R'.bil w (ι.hom x))
  (hκ' : ∀ w y, κ₃.hom (R'.bil w y) = R''.bil w (κ.hom y))

include hι hκ hι' hκ' in
/-- Products of classes of degree zero under two connecting relations. -/
theorem exists_isConnecting_cup {u v : continuousCohomology 0 M₁} {a b : continuousCohomology 1 M}
    (hu : IsConnecting ι κ u a) (hv : IsConnecting ι κ v b) :
    ∃ s : continuousCohomology 1 C₁, IsConnecting ι₃ κ₃ (R''.cup 0 0 u v) s ∧
      IsConnecting (n := 1) ι₂ κ₂ s (-P.cup 1 1 b a) := by
  have h1 := hv.cup P''.flip R' R'' hι' hκ' 0 u
  have h2 := hu.cup P P' P'' hι hκ 1 b
  rw [pow_zero, one_smul] at h1
  rw [pow_one, neg_one_smul] at h2
  have e := cup_zero_one_eq_flip P''.flip u b
  rw [TopPairing.flip_flip] at e
  exact ⟨_, h1, by rw [← e] at h2; exact h2⟩

include hι hκ hι' hκ' in
/-- If the product of two connecting images in degree two vanishes, so does that of the classes of
degree one, in the opposite order. -/
theorem cup_eq_zero_of_isConnecting (hικ₂ : ι₂ ≫ κ₂ = 0) (hικ₃ : ι₃ ≫ κ₃ = 0)
    (hY₂ : Subsingleton (continuousCohomology 3 Y₂))
    (hY₃ : Subsingleton (continuousCohomology 2 Y₃))
    {x y : continuousCohomology 2 M} {x₁ y₁ : continuousCohomology 1 M₁}
    (hx : IsConnecting ι κ x₁ x) (hy : IsConnecting ι κ y₁ y) (h0 : P.cup 2 2 x y = 0) :
    R''.cup 1 1 y₁ x₁ = 0 := by
  have h1 := hy.cup P P' P'' hι hκ 2 x
  rw [h0, smul_zero] at h1
  have h2 := h1.left_eq_zero hικ₂ hY₂
  have h3 : P''.flip.cup 1 2 y₁ x = 0 := cup_eq_zero_of_flip P''.flip h2
  have h4 := hx.cup P''.flip R' R'' hι' hκ' 1 y₁
  rw [h3, smul_zero] at h4
  exact h4.left_eq_zero hικ₃ hY₃

end Abstract

variable [LocallyCompactSpace G] {M M₂ : TopRep.{0} k G}

/-- The pairing `M₁ × M₁ → (M₂)₂` induced by `P : M × M → M₂`, where `X₁ = C(G, X) ⧸ X`. The second
variable of `P` is shifted first, and becomes the first variable. -/
noncomputable def shiftPairing (P : TopPairing M M M₂) :
    TopPairing (coindQuot M) (coindQuot M) (coindQuot (coindQuot M₂)) :=
  quotPairing (quotPairing P).flip

section Kernel

variable {Q N : Type} [Group Q] [TopologicalSpace Q]
  [Group N] [TopologicalSpace N] [IsTopologicalGroup N] [LocallyCompactSpace N]
  (f : G →ₜ* Q) (hf : Function.Surjective f) (j : N →ₜ* G)
  (hjf : (j : N →* G).range = (f : G →* Q).ker)
  (hM : Continuous fun x : G × M.V ↦ M.ρ x.1 x.2)
  (hM₂ : Continuous fun x : G × M₂.V ↦ M₂.ρ x.1 x.2)

/-- **The product over `N`.** The edge maps take `shiftPairing P` to minus the cup product along
`P`, with the factors exchanged. -/
theorem edgeTwo_shiftPairing (P : TopPairing M M M₂) (u v : (invQ f hf (coindQuot M)).V)
    (w : (invQ f hf (coindQuot (coindQuot M₂))).V)
    (hw : (w : (coindQuot (coindQuot M₂)).V) = (shiftPairing P).bil u v) :
    edgeTwo f hf j hjf hM₂ w =
      -(P.res (j : N →* G)).cup 1 1 (edgeOne f hf j hjf hM v) (edgeOne f hf j hjf hM u) := by
  have hM₂' := continuous_coindQuot_action M₂ hM₂
  have hu : IsConnecting (resι j M) (resκ j M) (invClass f hf j hjf (coindQuot M) u)
    (edgeOne f hf j hjf hM u) := isConnecting_conn j hM _
  have hv : IsConnecting (resι j M) (resκ j M) (invClass f hf j hjf (coindQuot M) v)
    (edgeOne f hf j hjf hM v) := isConnecting_conn j hM _
  have a1 : ∀ w x, (resι j M₂).hom ((P.res (j : N →* G)).bil w x) =
      ((coindPairing P).res (j : N →* G)).bil w ((resι j M).hom x) := fun _ _ ↦ rfl
  have a2 : ∀ w x, (resκ j M₂).hom (((coindPairing P).res (j : N →* G)).bil w x) =
      ((quotPairing P).res (j : N →* G)).bil w ((resκ j M).hom x) := fun _ _ ↦ rfl
  have a3 : ∀ w x, (resι j (coindQuot M₂)).hom (((quotPairing P).res (j : N →* G)).flip.bil w x) =
      ((coindPairing (quotPairing P).flip).res (j : N →* G)).bil w ((resι j M).hom x) :=
    fun _ _ ↦ rfl
  have a4 : ∀ w x, (resκ j (coindQuot M₂)).hom
      (((coindPairing (quotPairing P).flip).res (j : N →* G)).bil w x) =
        ((shiftPairing P).res (j : N →* G)).bil w ((resκ j M).hom x) := fun _ _ ↦ rfl
  obtain ⟨s, h1, h2⟩ := exists_isConnecting_cup (P.res (j : N →* G))
    ((coindPairing P).res (j : N →* G)) ((quotPairing P).res (j : N →* G)) a1 a2
    ((coindPairing (quotPairing P).flip).res (j : N →* G))
    ((shiftPairing P).res (j : N →* G)) a3 a4 hu hv
  have e0 : ((shiftPairing P).res (j : N →* G)).cup 0 0 (invClass f hf j hjf (coindQuot M) u)
      (invClass f hf j hjf (coindQuot M) v) =
        invClass f hf j hjf (coindQuot (coindQuot M₂)) w := by
    have hw' : ((shiftPairing P).res (j : N →* G)).bil (u : (coindQuot M).V)
        (v : (coindQuot M).V) = (w : (coindQuot (coindQuot M₂)).V) := hw.symm
    refine (cup_degreeZeroClass_degreeZeroClass ((shiftPairing P).res (j : N →* G)) _ _
      (invQ_res f hf j hjf _ u) (invQ_res f hf j hjf _ v) (fun n ↦ ?_)).trans ?_
    · rw [hw']
      exact invQ_res f hf j hjf _ w n
    · rw [invClass_apply]
      congr 1
  rw [e0] at h1
  rw [eq_conn j hM₂' h1] at h2
  exact (eq_conn j hM₂ h2).symm

end Kernel

section Total

variable [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  (hM₂ : Continuous fun x : G × M₂.V ↦ M₂.ρ x.1 x.2)

include hM₂ in
omit [LocallyCompactSpace G] in
/-- **The product over `G`.** If `x` and `y` are the connecting images of `x₁` and `y₁` and
`x ⌣ y = 0`, then `y₁ ⌣ x₁ = 0` along the shifted pairing. -/
theorem cup_shiftPairing_eq_zero [LocallyCompactSpace G] (P : TopPairing M M M₂)
    {x y : continuousCohomology 2 M}
    {x₁ y₁ : continuousCohomology 1 (coindQuot M)} (hx : IsConnecting (coindι M) (coindπ M) x₁ x)
    (hy : IsConnecting (coindι M) (coindπ M) y₁ y) (h0 : P.cup 2 2 x y = 0) :
    (shiftPairing P).cup 1 1 y₁ x₁ = 0 := by
  have acycG (X : TopRep.{0} k G) (hX : Continuous fun x : G × X.V ↦ X.ρ x.1 x.2) (n : ℕ) :
      Subsingleton (continuousCohomology (n + 1) X.coind₁) :=
    subsingleton_continuousCohomology_res_coind₁ (ContinuousMonoidHom.id G)
      Function.injective_id X hX n
  exact cup_eq_zero_of_isConnecting P (coindPairing P) (quotPairing P)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (coindPairing (quotPairing P).flip) (shiftPairing P)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (coindι_comp_coindπ M₂) (coindι_comp_coindπ _)
    (acycG M₂ hM₂ 2) (acycG _ (continuous_coindQuot_action M₂ hM₂) 1) hx hy h0

end Total

end SectionConjecture.Standard.MiddleCup

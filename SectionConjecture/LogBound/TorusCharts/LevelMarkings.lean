import SectionConjecture.LogBound.TorusCharts.FixedSections
import SectionConjecture.LogBound.TorusCharts.MarkingOrder

/-!
# Level markings at a translated point

Trmark 119–148, 189–220, 269–273 and 309–318, trlist 45–63.
Take a product of full frame covers at the given level. One factor
belongs to each named system or vertex, including the chosen cusp
section. Both operands read the same assignment by name, even when
the vertex occurs several times. The argument needs no connectedness
of a frame cover or of the translated cover.
-/

set_option autoImplicit false

open SAV OAI.NumberTheory.Transcendence

namespace SectionConjecture.LogBound.TorusCharts

noncomputable section

namespace LevelMarkings

variable {E Ω J : Type} [CommRing E] [Field Ω] (A : J → Type)
  [∀ j, CommRing (A j)] [∀ j, Algebra E (A j)]

/-- A joint marking. Each factor is the full set of sections of the
corresponding frame algebra at the lift. -/
abbrev Frames (u : E →+* Ω) := ∀ j, Sol u (A j)

/-- The common value at two occurrences includes the identity of
the frame factor. It is independent of the other vertices on each path. -/
theorem same_frame {u : E →+* Ω} (f : Frames A u) {I I' : Type}
    (s : I → J) (t : I' → J) (i : I) (i' : I') (h : s i = t i') :
    (⟨s i, f (s i)⟩ : Σ j, Sol u (A j)) = ⟨t i', f (t i')⟩ :=
  congrArg (fun j => (⟨j, f j⟩ : Σ j, Sol u (A j))) h

/-- If the list of occurrences includes every name, coherent
assignments at the occurrences are exactly joint markings. Adding
visits to an existing vertex therefore creates no extra choices. -/
def visits (u : E →+* Ω) {I : Type} (s : I → J) (hs : Function.Surjective s) :
    Frames A u ≃ {v : ∀ i, Sol u (A (s i)) //
      ∀ i k, s i = s k → (⟨s i, v i⟩ : Σ j, Sol u (A j)) = ⟨s k, v k⟩} := by
  refine Equiv.ofBijective
    (fun f => ⟨fun i => f (s i), same_frame A f s s⟩) ⟨?_, ?_⟩
  · intro f g he
    funext j
    obtain ⟨i, rfl⟩ := hs j
    exact congrFun (congrArg Subtype.val he) i
  · rintro ⟨v, hv⟩
    have pick (j : J) : ∃ a : Sol u (A j),
        ∀ i, s i = j → (⟨s i, v i⟩ : Σ j, Sol u (A j)) = ⟨j, a⟩ := by
      obtain ⟨k, rfl⟩ := hs j
      exact ⟨v k, fun i => hv i k⟩
    choose f hf using pick
    refine ⟨f, Subtype.ext ?_⟩
    funext i
    exact eq_of_heq (Sigma.mk.inj (hf (s i) i rfl).symm).2

open TensorProduct

/-- Pulling the frame covers back from the original spread preserves
all the choices, separately for each name. -/
def pullback {S : Type} [CommRing S] [Algebra E S] (u : S →+* Ω) :
    Frames (fun j => S ⊗[E] A j) u ≃ Frames A (u.comp (algebraMap E S)) :=
  Equiv.piCongrRight fun _ => Sol.tensorEquiv

theorem pullback_apply {S : Type} [CommRing S] [Algebra E S] (u : S →+* Ω)
    (v : Frames (fun j => S ⊗[E] A j) u) (j : J) (a : A j) :
    pullback A u v j a = v j (1 ⊗ₜ[E] a) := rfl

variable [Fintype J] [∀ j, Module.Finite E (A j)] [∀ j, Module.Free E (A j)]
  [∀ j, Algebra.Etale E (A j)] [IsAlgClosed Ω]

/-- Count at a point of the spread before making any choices of frames. -/
theorem card (u : E →+* Ω) :
    Nat.card (Frames A u) = ∏ j, Module.finrank E (A j) := by
  rw [Frames, Nat.card_pi]
  refine Finset.prod_congr rfl fun j _ => ?_
  let := @Fintype.ofFinite _ (Sol.finite (A := A j) u)
  rw [Nat.card_eq_fintype_card, Sol.card]

variable [∀ j, Nontrivial (A j)] {Γ X : Type} [Nonempty Γ]

/-- At each of the prescribed lifts, list all assignments once.
The existence of even one lift ensures that the ground ring is nontrivial. -/
def list (u : X → (E →+* Ω)) (e : Γ ≃ X) : MarkingOrder Γ (fun x => Frames A (u x)) := by
  have := (u (e (Classical.arbitrary Γ))).domain_nontrivial
  exact MarkingOrder.of_card e
    ⟨∏ j, Module.finrank E (A j), Finset.prod_pos fun j _ =>
      (Module.finrank_pos_iff_of_free E (A j)).mpr inferInstance⟩
    (fun x => card A (u x))

theorem list_marks [Fintype Γ] (u : X → (E →+* Ω)) (e : Γ ≃ X) :
    ((list A u e).marks : ℕ) = Nat.card X * ∏ j, Module.finrank E (A j) := by
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card]
  rfl

end LevelMarkings

namespace Centre.Paths.OnCover
open scoped Classical

open Vertical AV MvPolynomial LevelMarkings

variable {k : Type} [Field k] {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {J I H : Type} {D : B.Paths J I H}
  {σ : k →+* ℂ} {O : OriginChart G} {s : V.family.Normalized O}
  {ι : Type} {z : ι → O.R} (R : D.OnCover s z σ)
  {Ω : Type} [Field Ω] (χ : Localization.Away R.P.d →+* Ω)

/-- Identify the translated lifts at any point with the actual
geometric solutions over the corresponding argument of the spread. -/
def translated :
    Sol χ (R.P.Cover B.ring) ≃ Sol (χ.comp R.P.ψ.toRingHom) B.ring := by
  letI := R.P.ψ.toRingHom.toAlgebra
  exact Sol.tensorEquiv

/-- All vertex values, including the fixed endpoints, are read
by evaluating the very same functions on the spread. -/
theorem translated_apply (x : Sol χ (R.P.Cover B.ring)) (a : B.ring) :
    R.translated χ x a = x (R.P.fromSpread B.ring a) := rfl

variable [IsAlgClosed Ω]

/-- Number the lifts when the representatives were not already
specified by a pairing at the two centres. -/
def representatives [FiniteDimensional K L] :
    Fin (Module.finrank K L) ≃ Sol χ (R.P.Cover B.ring) :=
  (finCongr (R.card_at χ).symm).trans
    (Nat.equivFinOfCardPos (by rw [R.card_at]; exact Module.finrank_pos.ne')).symm

variable {T Γ : Type} [Fintype T] [Nonempty Γ] (A : T → Type)
  [∀ j, CommRing (A j)] [∀ j, Algebra (R.P.Cover B.ring) (A j)]
  [∀ j, Module.Finite (R.P.Cover B.ring) (A j)] [∀ j, Module.Free (R.P.Cover B.ring) (A j)]
  [∀ j, Algebra.Etale (R.P.Cover B.ring) (A j)] [∀ j, Nontrivial (A j)]
  (e : Γ ≃ Sol χ (R.P.Cover B.ring))

/-- All the level markings above the translated point. The caller
may transport its own representatives along `translated.symm`. -/
def markings : MarkingOrder Γ (fun x : Sol χ (R.P.Cover B.ring) => Frames A x.toRingHom) :=
  LevelMarkings.list A (fun x => x.toRingHom) e

/-- The first and second degrees multiply, independently of the
point, the order of its representatives and the window count. -/
theorem marks_eq [Fintype Γ] :
    ((R.markings χ A e).marks : ℕ) =
      Module.finrank K L * ∏ j, Module.finrank (R.P.Cover B.ring) (A j) := by
  rw [markings, list_marks, R.card_at]

/-- At each marking the input for the lift frequencies is the
second degree alone, also when the translated cover is disconnected. -/
theorem lift_card [Fintype Γ] (a : Γ) :
    (Finset.univ.filter ((R.markings χ A e).lift · = a)).card =
      ∏ j, Module.finrank (R.P.Cover B.ring) (A j) :=
  (R.markings χ A e).lift_card a

open TensorProduct

variable (F : T → Type) [∀ j, CommRing (F j)] [∀ j, Algebra B.ring (F j)]
  [∀ j, Module.Finite B.ring (F j)] [∀ j, Module.Free B.ring (F j)]
  [∀ j, Algebra.Etale B.ring (F j)] [∀ j, Nontrivial (F j)]

/-- For frame covers given before translation, the numbering on
the spread can be kept exactly. Extend each of the frame sections
along the tensor product, without renumbering the lift or the frame. -/
def markingsOfSpread :
    letI := (R.P.fromSpread B.ring).toAlgebra
    MarkingOrder Γ (fun x : Sol χ (R.P.Cover B.ring) =>
      Frames (fun j => R.P.Cover B.ring ⊗[B.ring] F j) x.toRingHom) := by
  letI := (R.P.fromSpread B.ring).toAlgebra
  let r := LevelMarkings.list F (fun x => (R.translated χ x).toRingHom) e
  exact ⟨e, r.c, fun x => (r.frame x).trans (pullback F x.toRingHom).symm⟩

/-- The second degree can thus be computed on the original spread. -/
theorem marks_of_spread [Fintype Γ] :
    ((R.markingsOfSpread χ e F).marks : ℕ) =
      Module.finrank K L * ∏ j, Module.finrank B.ring (F j) := by
  rw [← R.card_at χ, ← Nat.card_congr e, Nat.card_eq_fintype_card]
  rfl

end Centre.Paths.OnCover
end
end SectionConjecture.LogBound.TorusCharts

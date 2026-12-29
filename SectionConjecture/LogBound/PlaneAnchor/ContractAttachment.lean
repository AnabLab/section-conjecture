import OAI.NumberTheory.Transcendence.Geo.Betti.Wrapper
import OAI.NumberTheory.Transcendence.MixedTate.Cell.Plus

/-!
# Contracting the rational joining component on the incidence cone

This file proves steps C2.17 and C2.18 of the curve construction in the plan on issue #2721.
The incidence map `f : K.plus T ⟶ C.plus J` of a curve `C` and a joining component `J` has a
distinguished row `(p, -j)` at `T`. A retraction `t : J ⟶ T` of `j` contracts `J` to the
distinguished point `p`. If `t` is surjective on cohomology in degree zero and `J` has no
cohomology in degree one, then the resulting map from the cone of `f` to the cone of the reduced
incidence map `g : K ⟶ C` is bijective on cohomology in degree one, over every ring.

The proof is a diagram chase in the long exact sequences of the two cones.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence

namespace ContractAttachment

variable {S : Scheme.{0}} (x : S.pt ℂ) (R : Type) [Ring R]

/-- Successive pullbacks are the pullback along the composite, given as `w`. -/
lemma pullB_comp {X Y Z : Cell (SFT S)} {u : X ⟶ Y} {v : Y ⟶ Z} {w : X ⟶ Z} (h : u ≫ v = w)
    (i : ℤ) (y : Z.HB x R i) :
    Cell.pullB x R i u (Cell.pullB x R i v y) = Cell.pullB x R i w y := by
  rw [← h, Cell.pullS_comp_apply]

/-- Pullback along the identity. -/
lemma pullB_id {X : Cell (SFT S)} (i : ℤ) (y : X.HB x R i) : Cell.pullB x R i (𝟙 X) y = y :=
  LinearMap.congr_fun (Cell.pullS_id (SFT.anFunctor x) R i) y

/-- Pullback along the zero morphism. -/
lemma pullB_zero {X Y : Cell (SFT S)} (i : ℤ) (y : Y.HB x R i) :
    Cell.pullB x R i (0 : X ⟶ Y) y = 0 :=
  LinearMap.congr_fun (Cell.pullS_zero (SFT.anFunctor x) R i) y

/-- A class on `A.plus B` is determined by its restrictions to the two summands. -/
lemma plus_ext {A B : Cell (SFT S)} {i : ℤ} {y z : (A.plus B).HB x R i}
    (hl : Cell.pullB x R i (Cell.plus.inl A B) y = Cell.pullB x R i (Cell.plus.inl A B) z)
    (hr : Cell.pullB x R i (Cell.plus.inr A B) y = Cell.pullB x R i (Cell.plus.inr A B) z) :
    y = z := by
  have key (w : (A.plus B).HB x R i) :
      w = Cell.pullB x R i (Cell.plus.fst A B) (Cell.pullB x R i (Cell.plus.inl A B) w) +
        Cell.pullB x R i (Cell.plus.snd A B) (Cell.pullB x R i (Cell.plus.inr A B) w) := by
    rw [← Cell.pullS_comp_apply, ← Cell.pullS_comp_apply, ← LinearMap.add_apply,
      ← Cell.pullS_add, Cell.plus.total, Cell.pullS_id, LinearMap.id_apply]
  rw [key y, key z, hl, hr]

/-- The strict square: contracting the joining component kills the distinguished row. -/
lemma square {K T C J : Cell (SFT S)}
    (f : K.plus T ⟶ C.plus J) (p : T ⟶ C) (j : T ⟶ J) (t : J ⟶ T)
    (hsec : j ≫ t = 𝟙 T)
    (hrow : Cell.plus.inr K T ≫ f = Cell.plus.lift p (-j)) :
    Cell.plus.fst K T ≫ Cell.plus.inl K T ≫ f ≫ Cell.plus.desc (𝟙 C) (t ≫ p) =
      f ≫ Cell.plus.desc (𝟙 C) (t ≫ p) := by
  have hlift : Cell.plus.lift p (-j) =
      p ≫ Cell.plus.inl C J + (-j) ≫ Cell.plus.inr C J := by
    apply Cell.plus.hom_ext <;> simp [Preadditive.add_comp]
  apply Cell.plus.hom_ext'
  · rw [Cell.plus.inl_fst_assoc]
  · rw [Cell.plus.inr_fst_assoc, reassoc_of% hrow, hlift]
    simp [Preadditive.add_comp, reassoc_of% hsec]

/-- Restriction to the distinguished row of a class pulled back along the incidence map. -/
lemma pull_row {K T C J : Cell (SFT S)}
    (f : K.plus T ⟶ C.plus J) (p : T ⟶ C) (j : T ⟶ J)
    (hrow : Cell.plus.inr K T ≫ f = Cell.plus.lift p (-j)) {i : ℤ} (m : (C.plus J).HB x R i) :
    Cell.pullB x R i (Cell.plus.inr K T) (Cell.pullB x R i f m) =
      Cell.pullB x R i p (Cell.pullB x R i (Cell.plus.inl C J) m) -
        Cell.pullB x R i j (Cell.pullB x R i (Cell.plus.inr C J) m) := by
  have hlift : Cell.plus.lift p (-j) =
      p ≫ Cell.plus.inl C J - j ≫ Cell.plus.inr C J := by
    apply Cell.plus.hom_ext <;> simp [Preadditive.sub_comp]
  rw [← Cell.pullS_comp_apply, hrow, hlift, Cell.pullS_sub, LinearMap.sub_apply,
    Cell.pullS_comp_apply, Cell.pullS_comp_apply]

end ContractAttachment

open ContractAttachment in
/-- Contract the joining component to P. The square works over every coefficient
ring. In C2 the other attachment gives Q − P and the path Q → P reads −δ(1)
as positive. In the de Rham comparison the line primitive contributes
F_J(j_Q) − F_J(j_P) to y_Q − y_P. This lemma concerns the Betti pullback. -/
theorem contract_attachment {S : Scheme.{0}} {K T C J : Cell (SFT S)}
    (f : K.plus T ⟶ C.plus J) (p : T ⟶ C) (j : T ⟶ J) (t : J ⟶ T)
    (hsec : j ≫ t = 𝟙 T)
    (hrow : Cell.plus.inr K T ≫ f = Cell.plus.lift p (-j)) :
    let b := Cell.plus.desc (𝟙 C) (t ≫ p)
    let g := Cell.plus.inl K T ≫ f ≫ b
    ∃ sq : Cell.plus.fst K T ≫ g = f ≫ b,
      ∀ (x : S.pt ℂ) (R : Type) [Ring R],
        Function.Surjective (Cell.pullB x R 0 t) →
        Subsingleton (J.HB x R 1) →
        Function.Bijective (Cell.pullB x R 1
          (Cell.coneMap f g (Cell.plus.fst K T) b sq)) := by
  intro b g
  have sq : Cell.plus.fst K T ≫ g = f ≫ b := square f p j t hsec hrow
  refine ⟨sq, fun x R _ ht hJ ↦ ?_⟩
  have comp {X Y Z : Cell (SFT S)} {u : X ⟶ Y} {v : Y ⟶ Z} {w : X ⟶ Z} (h : u ≫ v = w)
      (i : ℤ) (y : Z.HB x R i) := pullB_comp x R h i y
  have one {X : Cell (SFT S)} (i : ℤ) (y : X.HB x R i) := pullB_id x R i y
  have hbl : Cell.plus.inl C J ≫ b = 𝟙 C := Cell.plus.inl_desc _ _
  have hbr : Cell.plus.inr C J ≫ b = t ≫ p := Cell.plus.inr_desc _ _
  have hg (i : ℤ) (y : C.HB x R i) : Cell.pullB x R i g y =
      Cell.pullB x R i (Cell.plus.inl K T) (Cell.pullB x R i f (Cell.pullB x R i b y)) := by
    rw [comp rfl, comp (Category.assoc _ _ _)]
  have hin (i : ℤ) (z : (Cell.cone g).HB x R i) :
      Cell.pullB x R i (Cell.inCone f)
        (Cell.pullB x R i (Cell.coneMap f g (Cell.plus.fst K T) b sq) z) =
      Cell.pullB x R i b (Cell.pullB x R i (Cell.inCone g) z) := by
    rw [comp (Cell.inCone_coneMap f g (Cell.plus.fst K T) b sq), comp rfl]
  have hδ (k : K.HB x R 0) :
      Cell.δB x R f (zero_add 1) (Cell.pullB x R 0 (Cell.plus.fst K T) k) =
      Cell.pullB x R 1 (Cell.coneMap f g (Cell.plus.fst K T) b sq)
        (Cell.δB x R g (zero_add 1) k) :=
    Cell.δS_pullS (SFT.anFunctor x) R f g (Cell.plus.fst K T) b sq (zero_add 1) k
  constructor
  · -- Injectivity: a class in the kernel is `δ k` with `fst^* k = f^* m`, and then `m = b^* m_C`.
    rw [injective_iff_map_eq_zero]
    intro z hz
    have hz' : Cell.pullB x R 1 (Cell.inCone g) z = 0 := by
      rw [← one 1 (Cell.pullB x R 1 (Cell.inCone g) z), ← comp hbl, ← hin, hz, map_zero, map_zero]
    obtain ⟨k, rfl⟩ := (Cell.exact_δS_pullS (SFT.anFunctor x) R g (zero_add 1) z).mp hz'
    obtain ⟨m, hm⟩ := (Cell.exact_pullS_δS (SFT.anFunctor x) R f (zero_add 1) _).mp
      ((hδ k).trans hz)
    obtain ⟨τ, hτ⟩ := ht (Cell.pullB x R 0 (Cell.plus.inr C J) m)
    have hτ' : τ = Cell.pullB x R 0 p (Cell.pullB x R 0 (Cell.plus.inl C J) m) := by
      have h := pull_row x R f p j hrow m
      rw [hm, comp (Cell.plus.inr_fst K T), pullB_zero, ← hτ,
        comp hsec, one] at h
      exact (sub_eq_zero.mp h.symm).symm
    have hmb : Cell.pullB x R 0 b (Cell.pullB x R 0 (Cell.plus.inl C J) m) = m := by
      apply plus_ext x R
      · rw [comp hbl, one]
      · rw [← hτ, hτ', comp hbr]
        exact (comp rfl _ _).symm
    refine (Cell.exact_pullS_δS (SFT.anFunctor x) R g (zero_add 1) k).mpr
      ⟨Cell.pullB x R 0 (Cell.plus.inl C J) m, ?_⟩
    rw [hg, hmb, hm, comp (Cell.plus.inl_fst K T), one]
  · -- Surjectivity: lift the restriction to `C.plus J`, then correct by a boundary.
    intro w
    set m := Cell.pullB x R 1 (Cell.inCone f) w with hmdef
    have hfm : Cell.pullB x R 1 f m = 0 :=
      (Cell.exact_pullS_pullS (SFT.anFunctor x) R f 1 m).mpr ⟨w, rfl⟩
    have hmb : Cell.pullB x R 1 b (Cell.pullB x R 1 (Cell.plus.inl C J) m) = m := by
      apply plus_ext x R
      · rw [comp hbl, one]
      · exact Subsingleton.elim _ _
    obtain ⟨z, hz⟩ := (Cell.exact_pullS_pullS (SFT.anFunctor x) R g 1
      (Cell.pullB x R 1 (Cell.plus.inl C J) m)).mp (by rw [hg, hmb, hfm, map_zero])
    obtain ⟨y, hy⟩ := (Cell.exact_δS_pullS (SFT.anFunctor x) R f (zero_add 1)
      (w - Cell.pullB x R 1 (Cell.coneMap f g (Cell.plus.fst K T) b sq) z)).mp (by
        rw [map_sub, hin, hz, hmb, hmdef, sub_self])
    -- Remove the component of `y` at the distinguished row by a class supported on `J`.
    let u := Cell.pullB x R 0 (Cell.plus.inr K T) y
    let m' := Cell.pullB x R 0 (Cell.plus.snd C J) (Cell.pullB x R 0 t u)
    let k := Cell.pullB x R 0 (Cell.plus.inl K T) (y + Cell.pullB x R 0 f m')
    have hk : Cell.pullB x R 0 (Cell.plus.fst K T) k = y + Cell.pullB x R 0 f m' := by
      apply plus_ext x R
      · rw [comp (Cell.plus.inl_fst K T), one]
      · rw [comp (Cell.plus.inr_fst K T), pullB_zero, map_add,
          pull_row x R f p j hrow, comp (Cell.plus.inl_snd C J), pullB_zero,
          map_zero, comp (Cell.plus.inr_snd C J), one, comp hsec, one,
          zero_sub, add_neg_cancel]
    have hδm : Cell.δB x R f (zero_add 1) (Cell.pullB x R 0 f m') = 0 :=
      (Cell.exact_pullS_δS (SFT.anFunctor x) R f (zero_add 1) _).mpr ⟨m', rfl⟩
    refine ⟨z + Cell.δB x R g (zero_add 1) k, ?_⟩
    rw [map_add, ← hδ, hk, map_add, hδm, add_zero, hy, add_sub_cancel]

end SectionConjecture.LogBound.PlaneAnchor.Relative

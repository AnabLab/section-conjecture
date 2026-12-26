import SectionConjecture.LogBound.AbelianPanel.Frame
import OAI.NumberTheory.Transcendence.MixedTate.MT.Double

/-!
# Comparing the two-section cone with the marked pair

Pulling back along the difference of the two marking inclusions forgets
the common constant on the two points. The cone sequence shows that in
degree one this gives the same relative Betti cohomology.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open Cell SFT

namespace SectionConjecture.LogBound.AbelianPanel.TwoMarks

variable {S : Scheme.{0}} {X : SFT S}

/-- Second section minus first section, in the order used by the cone frame. -/
abbrev diff (x : Option Unit → (SFT.base S ⟶ X)) : single (SFT.base S) ⟶ single X :=
  singleZ (FreeAbelianGroup.of (x (some ())) - FreeAbelianGroup.of (x none))

/-- The difference cone, also defined when the base is a field. -/
abbrev cell (x : Option Unit → (SFT.base S ⟶ X)) := cone (diff x)

/-- Difference of the two inclusions of the marking scheme. -/
abbrev ends (S : Scheme.{0}) : single (SFT.base S) ⟶ single (markObj S (Option Unit)) :=
  diff (fun i => markIn S i)

variable (x : Option Unit → (SFT.base S ⟶ X))

lemma square : ends S ≫ singleMap (markMap x) = diff x ≫ 𝟙 _ := by
  simp only [Category.comp_id, ends, diff, singleZ_sub, singleZ_of, Preadditive.sub_comp,
    ← singleMap_comp, markIn_markMap]

/-- Map the difference cone to the pair with two labelled points. -/
def toMarks : cell x ⟶ X.markCell x :=
  coneMap _ _ (ends S) (𝟙 _) (square x)

@[reassoc (attr := simp)]
lemma toMarks_inCone :
    inCone (diff x) ≫ toMarks x = inCone (singleMap (markMap x)) := by
  rw [toMarks, inCone_coneMap, Category.id_comp]

section

variable (P : (SFT S)ᵒᵖ ⥤ Cx.{0})

local notation "pointC" => Cx.H (Cell.coh (single (SFT.base S)) P) 0
local notation "bothC" => Cx.H (Cell.coh (single (markObj S (Option Unit))) P) 0

private abbrev readAt (j : Option Unit) : bothC →+ pointC :=
  (pull P (singleMap (markIn S j))).H 0

private lemma ends_apply (a : bothC) :
    (pull P (ends S)).H 0 a = readAt P (some ()) a - readAt P none a := by
  rw [ends, diff, singleZ_sub, singleZ_of, singleZ_of, pull_sub, Cx.sub_H]
  rfl

private lemma ends_onto (h : Function.Surjective (fun a : bothC => fun j => readAt P j a)) :
    Function.Surjective ((pull P (ends S)).H 0) := by
  intro a
  obtain ⟨b, hb⟩ := h (fun j => match j with | none => 0 | some _ => a)
  have h₁ : readAt P (some ()) b = a := congrFun hb (some ())
  have h₀ : readAt P none b = 0 := congrFun hb none
  exact ⟨b, by rw [ends_apply, h₁, h₀, sub_zero]⟩

private lemma read_constant (a : pointC) (j : Option Unit) :
    readAt P j ((pull P (singleMap (markMap x))).H 0
      ((pull P (singleMap X.toBase)).H 0 a)) = a := by
  rw [readAt, ← AddMonoidHom.comp_apply, ← Cx.comp_H, ← pull_comp, ← singleMap_comp,
    markIn_markMap, ← AddMonoidHom.comp_apply, ← Cx.comp_H, ← pull_comp, ← singleMap_comp,
    show x j ≫ X.toBase = 𝟙 _ from Subsingleton.elim .., singleMap_id, pull_id, Cx.id_H]
  rfl

private lemma ker_ends (h : Function.Injective (fun a : bothC => fun j => readAt P j a))
    {a : bothC} (ha : (pull P (ends S)).H 0 a = 0) :
    a ∈ Set.range ((pull P (singleMap (markMap x))).H 0) := by
  rw [ends_apply, sub_eq_zero] at ha
  refine ⟨(pull P (singleMap X.toBase)).H 0 (readAt P none a), h ?_⟩
  funext j
  exact (read_constant x P _ j).trans (by cases j with
    | none => rfl
    | some u => cases u; exact ha.symm)

end

private lemma compare_exact {A B C D E F : Type} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] [AddCommGroup D] [AddCommGroup E] [AddCommGroup F]
    (p : A →+ B) (p' : A →+ C) (l : B →+ D) (l' : C →+ E)
    (r : D →+ F) (r' : E →+ F) (u : B →+ C) (v : D →+ E)
    (e : Function.Exact p l) (e' : Function.Exact p' l')
    (h : Function.Exact l r) (h' : Function.Exact l' r') (hr : Function.Surjective r)
    (hp : ∀ a, u (p a) = p' a) (hl : ∀ a, v (l a) = l' (u a))
    (hv : ∀ a, r' (v a) = r a) (hu : Function.Surjective u)
    (hk : ∀ {a}, u a = 0 → a ∈ Set.range p) : Function.Bijective v := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨b, rfl⟩ := (h a).mp (by rw [← hv, ha, map_zero])
    obtain ⟨c, hc⟩ := (e' (u b)).mp (by rw [← hl, ha])
    have hb := hk (a := b - p c) (by rw [map_sub, hp, hc, sub_self])
    have hz := (e _).mpr hb
    rwa [map_sub, e.apply_apply_eq_zero, sub_zero] at hz
  · intro z
    obtain ⟨a, h₀⟩ := hr (r' z)
    obtain ⟨b, h₁⟩ := (h' (z - v a)).mp (by rw [map_sub, hv, h₀, sub_self])
    obtain ⟨c, rfl⟩ := hu b
    exact ⟨l c + a, by rw [map_add, hl, h₁, sub_add_cancel]⟩

private lemma compare (P : (SFT S)ᵒᵖ ⥤ Cx.{0})
    (h₀ : Function.Bijective (fun a => fun j => readAt P j a))
    (h₁ : Subsingleton (((single (markObj S (Option Unit))).coh P).H 1)) :
    Function.Bijective ((pull P (toMarks x)).H 1) := by
  have e := coneLES P (singleMap (markMap x))
  have e' := coneLES P (diff x)
  have n := coneLES_naturality P _ _ _ _ (square x)
  have d : (0 : ℤ) + 1 = 1 := rfl
  refine compare_exact _ _ _ _ _ _ ((pull P (ends S)).H 0) _
    (e.right d) (e'.right d) (e.left d) (e'.left d)
    (Cx.surj_of_exact_zero (e.mid 1) h₁) ?_ ?_ ?_ (ends_onto P h₀.2) (ker_ends x P h₀.1)
  · intro a
    have k := DFunLike.congr_fun (n.comm_g 0) a
    rw [pull_id, Cx.id_H] at k
    exact k.symm
  · exact fun a => (DFunLike.congr_fun (n.comm_δ d) a).symm
  · intro a
    have k := DFunLike.congr_fun (n.comm_f 1) a
    rw [pull_id, Cx.id_H] at k
    exact k

variable (s : S.pt ℂ) (R : Type) [CommRing R]

/-- The pair and the difference cone have identical degree-one Betti groups. -/
theorem bijective :
    Function.Bijective (pullB s R 1 (toMarks x)) := by
  have : Nonempty ((SFT.base S).pt s) := ⟨SFT.basePt _⟩
  have : Subsingleton (Betti.cohom R ((SFT.base S).pt s) 1) :=
    Betti.cohom_subsingleton_contractible (by decide)
  have := (singleB s R 1 (SFT.base S)).injective.subsingleton
  exact compare x (Betti.via (anFunctor s) R)
    (bijective_pullB_markIn s R (Option Unit) 0)
    (bijective_pullB_markIn s R (Option Unit) 1).1.subsingleton

/-- The comparison commutes with restriction to the ambient variety. -/
theorem restrict (a : (X.markCell x).HB s R 1) :
    pullB s R 1 (inCone (diff x)) (pullB s R 1 (toMarks x) a) =
      pullB s R 1 (inCone (singleMap (markMap x))) a := by
  unfold pullB
  rw [← toMarks_inCone x, pullS_comp]
  rfl

/-- The boundary in the cone reads the value at the second mark minus the first. -/
theorem boundary (a : (single (markObj S (Option Unit))).HB s R 0) :
    pullB s R 1 (toMarks x)
        (δB s R (singleMap (markMap x)) (show (0 : ℤ) + 1 = 1 from rfl) a) =
      δB s R (diff x) (show (0 : ℤ) + 1 = 1 from rfl)
        (pullB s R 0 (singleMap (markIn S (some ()))) a -
          pullB s R 0 (singleMap (markIn S (none : Option Unit))) a) := by
  unfold toMarks pullB δB
  rw [← δS_pullS]
  exact congrArg _ (ends_apply (Betti.via (anFunctor s) R) a)

open Betti

/-- Relative path from the first to the second labelled point. -/
abbrev Route :=
  Path ((markMap x).an s (markPt s (Option Unit) none))
    ((markMap x).an s (markPt s (Option Unit) (some ())))

variable (p : Route x s)

/-- Evaluate a class in the difference cone on a path via its marked-pair representative. -/
def read : (cell x).HB s R 1 →ₗ[R] R :=
  let e := LinearEquiv.ofBijective (pullB s R 1 (toMarks x)) (bijective x s R)
  { toFun := fun a => relValue ((markMap x).an s) p (pairB s R 1 (markMap x) (e.symm a))
    map_add' := by intro a b; rw [map_add, map_add, map_add]
    map_smul' := by intro r a; rw [map_smul, map_smul, relValue_smul]; rfl }

/-- On the labelled pair, this is ordinary relative path evaluation. -/
lemma read_pull (a : (X.markCell x).HB s R 1) :
    read x s R p (pullB s R 1 (toMarks x) a) =
      relValue ((markMap x).an s) p (pairB s R 1 (markMap x) a) := by
  let e := LinearEquiv.ofBijective (pullB s R 1 (toMarks x)) (bijective x s R)
  change relValue _ p (pairB _ _ _ _ (e.symm (e a))) = _
  rw [LinearEquiv.symm_apply_apply]

private lemma value_at (i : Option Unit)
    (a : (single (markObj S (Option Unit))).HB s R 0) {r : R}
    (h : pullB s R 0 (singleMap (markIn S i)) a = unitB s R r) :
    value (markPt s (Option Unit) i) (singleB s R 0 _ a) = r := by
  have e := singleB_pullB s R 0 (markIn S i) a
  rw [h, singleB_unitB] at e
  have t := congrArg (value (basePt s)) e.symm
  rw [pullH_apply, value_pull, value_constClass] at t
  exact t

/-- A positively oriented path evaluates the boundary class of the unit to one. -/
lemma read_boundary (r : R) :
    read x s R p (δB s R (diff x) (show (0 : ℤ) + 1 = 1 from rfl) (unitB s R r)) = r := by
  let d := fun j : Option Unit => unitB s R (match j with | none => 0 | some _ => r)
  obtain ⟨a, ha⟩ := (bijective_pullB_markIn s R (Option Unit) 0).2 d
  have h₀ : pullB s R 0 (singleMap (markIn S (none : Option Unit))) a = unitB s R 0 :=
    congrFun ha none
  have h₁ : pullB s R 0 (singleMap (markIn S (some ()))) a = unitB s R r :=
    congrFun ha (some ())
  have h := boundary x s R a
  rw [h₁, h₀, map_zero, sub_zero] at h
  rw [← h, read_pull, pairB_δB, δH_apply, relValue_δ, value_at s R _ a h₁,
    value_at s R _ a h₀, sub_zero]

lemma read_coeff {T : Type} [CommRing T] (f : R →+* T) (a : (cell x).HB s R 1) :
    read x s T p ((cell x).coeffB s 1 f a) = f (read x s R p a) := by
  obtain ⟨b, rfl⟩ := (bijective x s R).2 a
  have comm : pairB s T 1 (markMap x) ((X.markCell x).coeffB s 1 f b) =
      (relPost ((markMap x).an s) f.toAddMonoidHom).H 1 (pairB s R 1 (markMap x) b) :=
    pairS_postS (anFunctor s) R (markMap x) f.toAddMonoidHom b
  rw [coeffB_pullB, read_pull, read_pull, comm]
  exact relValue_post _ _ f.toAddMonoidHom _

lemma read_cast (a : (cell x).HB s ℚ 1) :
    read x s ℂ p ((cell x).castB s 1 ℚ ℂ a) = (read x s ℚ p a : ℂ) :=
  read_coeff x s ℚ p (algebraMap ℚ ℂ) a

end SectionConjecture.LogBound.AbelianPanel.TwoMarks

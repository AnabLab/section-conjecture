import SectionConjecture.LogBound.PlaneAnchor.IncidencePlane
import SectionConjecture.LogBound.PlaneAnchor.MoveSum
import SectionConjecture.LogBound.PlaneAnchor.MoveSection
import OAI.NumberTheory.Transcendence.Geo.An.Proper
import OAI.NumberTheory.Transcendence.Geo.An.Separated

/-!
# The two components over the whole analytic base

C2.16 of #2721, trperiod, Lemma `lem:gen`. Work with the disjoint union
of the two smooth schemes of the spread. The identification with the
normalization is only used on points. Properness of the maps over the
base provides the closed quotient to the singular curve.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative.IncidenceSpread

open AlgebraicGeometry CategoryTheory Set
open OAI.NumberTheory.Transcendence Betti PeriodBounds MarkedSystems
open CentralStiff

variable {H : Hall} (I : IncidenceSpread H)

local notation "T" => SFT.base (Sp H.A)
local notation "Base" => Scheme.pt (Sp H.A) ℂ
local notation "Both" => (I.C.X.pt ℂ ⊕ I.J.X.pt ℂ)
local notation "Choice" => ((T ⟶ I.C) ⊕ (T ⟶ I.J))

/-- Projection from the two components to the parameter space. -/
def branchBase : Both → Base := Sum.elim I.C.π.pt I.J.π.pt

/-- The two inclusions into the normalization. -/
def normalizePt : Both → I.N.X.pt ℂ := Sum.elim I.c.hom.pt I.l.hom.pt

/-- Projection to the central curve. -/
def projectPt : Both → I.Z.X.pt ℂ := I.π.hom.pt ∘ I.normalizePt

theorem normalize_over (x : Both) : I.N.π.pt (I.normalizePt x) = I.branchBase x := by
  cases x with
  | inl x => exact I.c.pt_over x
  | inr y => exact I.l.pt_over y

theorem project_over (x : Both) : I.Z.π.pt (I.projectPt x) = I.branchBase x :=
  (I.π.pt_over _).trans (I.normalize_over x)

theorem normalize_bijective : Function.Bijective I.normalizePt := by
  let lift (s : Base) : I.C.pt s ⊕ I.J.pt s → Both := Sum.map Subtype.val Subtype.val
  have hit (x : Both) (s : Base) (hx : I.branchBase x = s) :
      ∃ u : I.C.pt s ⊕ I.J.pt s, lift s u = x := by
    cases x with
    | inl x => exact ⟨.inl ⟨x, hx⟩, rfl⟩
    | inr y => exact ⟨.inr ⟨y, hx⟩, rfl⟩
  let inc (s : Base) : I.C.pt s ⊕ I.J.pt s → I.N.pt s :=
    Sum.elim (fun z => I.c.an s z) (fun z => I.l.an s z)
  have val (s : Base) (u : I.C.pt s ⊕ I.J.pt s) :
      (inc s u).val = I.normalizePt (lift s u) := by cases u <;> rfl
  constructor
  · intro x y h
    let s := I.branchBase x
    have hy : I.branchBase y = s :=
      (I.normalize_over y).symm.trans ((congrArg I.N.π.pt h.symm).trans (I.normalize_over x))
    obtain ⟨u, hu⟩ := hit x s rfl
    obtain ⟨v, hv⟩ := hit y s hy
    have e : inc s u = inc s v := Subtype.ext (by rw [val, val, hu, hv, h])
    exact hu.symm.trans ((congrArg (lift s) ((I.hN s).injective e)).trans hv)
  · intro z
    let s := I.N.π.pt z
    obtain ⟨u, hu⟩ := (I.hN s).surjective ⟨z, rfl⟩
    exact ⟨lift s u, (val s u).symm.trans (congrArg Subtype.val hu)⟩

theorem project_surjective : Function.Surjective I.projectPt := by
  intro z
  let s := I.Z.π.pt z
  have hit : ∃ y : I.N.pt s, I.π.an s y = (⟨z, rfl⟩ : I.Z.pt s) := by
    by_cases h : (⟨z, rfl⟩ : I.Z.pt s) ∈ range (I.i.an s)
    · obtain ⟨e, he⟩ := h
      refine ⟨(I.branch true).an s e, ?_⟩
      rw [← he, ← I.branch_π true, SFT.comp_an]
      rfl
    · exact (I.offNodes s _ h).exists
  obtain ⟨y, hy⟩ := hit
  obtain ⟨x, hx⟩ := I.normalize_bijective.2 y.val
  exact ⟨x, (congrArg I.π.hom.pt hx).trans (congrArg Subtype.val hy)⟩

theorem project_proper [I.Z.X.IsSeparated] [IsProper I.J.π] : IsProperMap I.projectPt := by
  have : IsProper I.C.π := IsProjective.isProper _
  have hn : Continuous I.normalizePt :=
    I.c.hom.continuous_pt.sumElim I.l.hom.continuous_pt
  refine isProperMap_of_comp_of_t2 (I.π.hom.continuous_pt.comp hn) I.Z.π.continuous_pt ?_
  rw [show I.Z.π.pt ∘ I.projectPt = I.branchBase from funext I.project_over]
  exact proper_sum I.C.π.isProperMap_pt I.J.π.isProperMap_pt

/-- The section of the disjoint union specified by a section of either component. -/
def branchPoint : Choice → Base → Both :=
  Sum.elim (fun a s => Sum.inl (a.hom.pt s)) (fun a s => Sum.inr (a.hom.pt s))

theorem branch_continuous (a : Choice) : Continuous (I.branchPoint a) := by
  cases a with
  | inl a => exact continuous_inl.comp a.hom.continuous_pt
  | inr a => exact continuous_inr.comp a.hom.continuous_pt

private theorem section_base {S : Scheme.{0}} {X : SFT S} (a : SFT.base S ⟶ X) (s : S.pt ℂ) :
    X.π.pt (a.hom.pt s) = s := (a.pt_over s).trans (Scheme.pt.pt_id s)

theorem branch_section (a : Choice) (s : Base) : I.branchBase (I.branchPoint a s) = s := by
  cases a with
  | inl a => exact section_base a s
  | inr a => exact section_base a s

theorem move_branches [Smooth I.J.π] (x : Both) : CanMove I.branchBase ∅ x := by
  cases x with
  | inl x => exact (move_left I.J.π.pt (move_smooth I.C.π x)).empty
  | inr x => exact (move_right I.C.π.pt (move_smooth I.J.π x)).empty

theorem move_branch_section [Smooth I.J.π] (a : Choice) (s : Base) :
    CanMove I.branchBase (range (I.branchPoint a)) (I.branchPoint a s) := by
  cases a with
  | inl a =>
    have h := move_left I.J.π.pt (move_section I.C.π a.hom.pt a.hom.continuous_pt
      (section_base a) s)
    rw [← Set.range_comp] at h
    exact h
  | inr a =>
    have h := move_right I.C.π.pt (move_section I.J.π a.hom.pt a.hom.continuous_pt
      (section_base a) s)
    rw [← Set.range_comp] at h
    exact h

end SectionConjecture.LogBound.PlaneAnchor.Relative.IncidenceSpread

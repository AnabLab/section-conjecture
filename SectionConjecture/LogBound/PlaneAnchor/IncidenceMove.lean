import SectionConjecture.LogBound.PlaneAnchor.IncidencePoints
import SectionConjecture.LogBound.PlaneAnchor.MoveDescent
import SectionConjecture.LogBound.PlaneAnchor.CentralStiff

/-!
# Stiffness from labelled branch sections

The rigidity criterion only requires local movement near each point.
At a double point choose this movement independently near its two
preimages. The common label ensures that the movements agree on the
identified pair, so they give a continuous local movement downstairs.
See trperiod, Lemma `lem:gen`, C2.16 of #2721.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative.IncidenceSpread

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence Betti PeriodBounds MarkedSystems IteratedPeriods.Etale
open CentralStiff

variable {H : Hall} (I : IncidenceSpread H)

local notation "T" => SFT.base (Sp H.A)
local notation "Base" => Scheme.pt (Sp H.A) ℂ
local notation "Both" => (I.C.X.pt ℂ ⊕ I.J.X.pt ℂ)
local notation "Choice" => ((T ⟶ I.C) ⊕ (T ⟶ I.J))

private theorem separated_family {S : Scheme.{0}} [S.IsSeparated] (Z : SFT S)
    [IsProper Z.π] : Z.X.IsSeparated := by
  refine ⟨?_⟩
  rw [Limits.terminal.hom_ext (Limits.terminal.from Z.X) (Z.π ≫ Limits.terminal.from S)]
  infer_instance

private theorem lift_branch (a : Choice) (e : T ⟶ I.E) (b : Bool)
    (h : Sum.elim (fun v => v ≫ I.c) (fun v => v ≫ I.l) a = e ≫ I.branch b) (s : Base) :
    I.normalizePt (I.branchPoint a s) = ((I.branch b).an s (e.an s (SFT.basePt s))).val := by
  have eq : I.normalizePt (I.branchPoint a s) =
      ((Sum.elim (fun v => v ≫ I.c) (fun v => v ≫ I.l) a).an s (SFT.basePt s)).val := by
    cases a with
    | inl a => rw [Sum.elim_inl, SFT.comp_an]; rfl
    | inr a => rw [Sum.elim_inr, SFT.comp_an]; rfl
  rw [eq, h, SFT.comp_an]
  rfl

set_option maxHeartbeats 400000 in
/-- A complete labelling of the nodes by sections, each with two lifts
to the smooth components, suffices for stiffness of the singular family. -/
theorem stiff_of_sections [IsProper I.Z.π] [Smooth I.J.π] [IsProper I.J.π]
    {E : Type} [Finite E] (t : E → Bool → Choice) (e : E → (T ⟶ I.E))
    (bij : ∀ s : Base, Function.Bijective (fun i => (e i).an s (SFT.basePt s)))
    (lift : ∀ i b, Sum.elim (fun a => a ≫ I.c) (fun a => a ≫ I.l) (t i b) =
        e i ≫ I.branch b) :
    BettiStiff (Cell.single I.Z) := by
  have : StiffTopology := StiffTopology.assemblyStep
  have : IsProper I.C.π := IsProjective.isProper _
  have : I.C.X.IsSeparated := separated_family I.C
  have : I.J.X.IsSeparated := separated_family I.J
  have : I.Z.X.IsSeparated := separated_family I.Z
  let τ (i : E) (b : Bool) := I.branchPoint (t i b)
  let lab (s : Base) (i : E) := (e i).an s (SFT.basePt s)
  have inc (i : E) (b : Bool) (s : Base) :
      I.normalizePt (τ i b s) = ((I.branch b).an s (lab s i)).val :=
    I.lift_branch _ _ _ (lift i b) s
  have atNode (i : E) (b : Bool) (s : Base) :
      I.π.an s ((I.branch b).an s (lab s i)) = I.i.an s (lab s i) := by
    rw [← I.branch_π b, SFT.comp_an]
    rfl
  have sep (s : Base) (i j : E) (b c : Bool) (h : τ i b s = τ j c s) :
      i = j ∧ b = c := by
    have eq : (I.branch b).an s (lab s i) = (I.branch c).an s (lab s j) :=
      Subtype.ext ((inc i b s).symm.trans ((congrArg I.normalizePt h).trans (inc j c s)))
    have ij : i = j := by
      apply (bij s).1
      apply (I.i.isClosedEmbedding_pt s).injective
      exact (atNode i b s).symm.trans ((congrArg (I.π.an s) eq).trans (atNode j c s))
    subst j
    exact ⟨rfl, (I.onNodes s _ _ (atNode i c s)).unique eq rfl⟩
  have glue (s : Base) (i : E) : I.projectPt (τ i true s) = I.projectPt (τ i false s) := by
    simp only [projectPt, Function.comp_apply, inc]
    exact congrArg Subtype.val ((atNode i true s).trans (atNode i false s).symm)
  have rel (x y : Both) (h : I.projectPt x = I.projectPt y) :
      x = y ∨ ∃ i b, x = τ i b (I.branchBase x) ∧ y = τ i (!b) (I.branchBase x) := by
    let s := I.branchBase x
    let a : I.N.pt s := ⟨I.normalizePt x, I.normalize_over x⟩
    have by' : I.branchBase y = s :=
      (I.project_over y).symm.trans ((congrArg I.Z.π.pt h.symm).trans (I.project_over x))
    let d : I.N.pt s := ⟨I.normalizePt y, (I.normalize_over y).trans by'⟩
    have k : I.π.an s a = I.π.an s d := Subtype.ext h
    obtain eq | ⟨z, b, ha, hd⟩ := I.fibre_cases k
    · exact .inl (I.normalize_bijective.1 (congrArg Subtype.val eq))
    obtain ⟨i, hi⟩ := (bij s).2 z
    change lab s i = z at hi
    rw [← hi] at ha hd
    refine .inr ⟨i, b, I.normalize_bijective.1 ?_, I.normalize_bijective.1 ?_⟩
    · exact (congrArg Subtype.val ha.symm).trans (inc i b s).symm
    · exact (congrArg Subtype.val hd.symm).trans (inc i (!b) s).symm
  have hf : Continuous I.branchBase :=
    I.C.π.continuous_pt.sumElim I.J.π.continuous_pt
  have move := descend_moves I.projectPt I.Z.π.pt I.branchBase I.project_proper
    I.project_surjective hf I.project_over τ
    (fun i b => I.branch_continuous (t i b)) (fun i b => I.branch_section (t i b))
    sep glue rel I.move_branches (fun s i b => I.move_branch_section (t i b) s)
  refine Cell.stiff_of_rigid fun _ => ?_
  exact SpaceOver.rigid_of_move ((SFT.anOver _).obj I.Z) I.Z.π.isProperMap_pt
    I.Z.π.isSeparatedMap_pt (fun x _ => move x)

end SectionConjecture.LogBound.PlaneAnchor.Relative.IncidenceSpread

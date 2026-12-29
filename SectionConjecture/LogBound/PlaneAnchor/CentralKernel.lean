import SectionConjecture.LogBound.PlaneAnchor.CentralForms
import SectionConjecture.LogBound.PlaneAnchor.ResidueFrame
import SectionConjecture.LogBound.PlaneAnchor.NodalNumerator
import SectionConjecture.LogBound.PlaneAnchor.JoinedAdjoints
import SectionConjecture.LogBound.PlaneAnchor.InfinityCut
import SectionConjecture.LogBound.PlaneAnchor.AttachmentCount

/-!
# Polynomial representatives for the simultaneous residue kernel

Use the intrinsic labels of the adjoint frame until the final change
of indices. All the finite data are chosen before the restriction of
the coefficient ring.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source

open AlgebraicGeometry CategoryTheory Matrix PlaneEquation PlaneTest Adjoint MvPolynomial
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies
open IncidenceSpread

variable {H : Hall} {s₀ : H.Mark} {S : PlaneSpread H.A (H.loc s₀).toRingHom}
  {d : ℕ} (W : S.Source d)

local notation "G" => ((S.o ⊕ S.a) ⊕ Unit)

/-- At least d − 2 distinct non-tree attachments, and the tree
attachment itself, are on the joining line. -/
def EnoughAttachments : Prop :=
  W.ν (.inr ()) 0 = 0 ∧
    ∃ i : Fin (d - 2) → G,
      (∀ j, W.ν (.inl (i j)) 0 = 0) ∧
      Function.Injective fun j => W.ν (.inl (i j)) 2

/-- On the generic fibre write the plane equation as Y times a form
of degree d − 1. Its restriction to Y = 0 has degree d − 1 on the
affine chart by transversality at infinity. Its roots are simple by
the Hessian condition and all are named by NodalForm.off. Use reps
and onLine for P. Drop that root and transport the resulting tests
back by injectivity of evaluation.
See trperiod, Lemma `lem:gen`. -/
theorem enough_attachments (gen : Function.Injective (H.eval s₀)) : W.EnoughAttachments := by
  classical
  let x := Sp.pt (H.loc s₀).toRingHom
  have rep (e) := W.reps x e (SFT.basePt x)
  simp only [x, Sp.toRingHom_pt] at rep
  -- Distinct labels have distinct coordinates.
  have inj : Function.Injective fun e => H.eval s₀ ∘ W.ν e := by
    intro e e' h
    refine S.node₀ e e' (SFT.basePt x) (W.m.hom.pt_bijective.1 ((model W.a).injective_incl _ ?_))
    have h : (H.loc s₀).toRingHom ∘ W.ν e = (H.loc s₀).toRingHom ∘ W.ν e' := h
    exact (rep e).unique (h ▸ rep e')
  -- The tree attachment P is on the joining line.
  have tree : H.eval s₀ (W.ν (.inr ()) 0) = 0 := by
    obtain ⟨e, he⟩ := W.onLine
    have h : planeNode S.φ S.ℓ S.r S.b S.k S.Q S.P S.jQ S.jP (.inr ()) (SFT.basePt x) =
        S.ℓ.an x (S.jP.an x (SFT.basePt x)) := by
      have h := DFunLike.congr_fun (congrArg (fun f => f.an x) S.hP) (SFT.basePt x)
      rwa [SFT.comp_an, SFT.comp_an] at h
    have r := rep (.inr ())
    rw [h, he] at r
    exact (PSpace.relEmb_pt_range (Fin.succEmb 2) r).mp ⟨_, rfl⟩ 0
      (by simp [Fin.coe_succEmb, Fin.range_succ])
  -- Count the labels on the line and drop P.
  have card : Fintype.card {i : G // H.eval s₀ (W.ν (.inl i) 0) = 0} = d - 2 := by
    have h : Fintype.card {e // H.eval s₀ (W.ν e 0) = 0} = d - 1 :=
      NodalForm.card_line (v := fun e => H.eval s₀ ∘ W.ν e) W.node inj fun t ht => by
        rw [Function.comp_apply, W.line t ht, map_zero]
    have one : Fintype.card {u : Unit // H.eval s₀ (W.ν (.inr u) 0) = 0} = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨⟨(), tree⟩, fun _ => rfl⟩
    rw [Fintype.card_congr (Equiv.subtypeSum (p := fun e => H.eval s₀ (W.ν e 0) = 0)),
      Fintype.card_sum, one] at h
    omega
  let i := (Fintype.equivFinOfCardEq card).symm
  refine ⟨gen (tree.trans (map_zero _).symm), fun j => (i j).val,
    fun j => gen ((i j).property.trans (map_zero _).symm), fun j k h => ?_⟩
  refine i.injective (Subtype.ext (Sum.inl_injective (inj (funext fun l => ?_))))
  fin_cases l
  · exact (i j).property.trans (i k).property.symm
  · exact (W.node.affine _).trans (W.node.affine _).symm
  · exact congrArg (H.eval s₀) h

variable {R : Type} [CommRing R] [Algebra ℚ R]
  (σ : H.A →+* R) (u : IsUnit (infinityTest (σ ∘ W.a)))

/-- Both the rows and the columns are on the original labels, before
the order used for the periods has been chosen. -/
def nodeMatrix : Matrix G (FrameLabels d) R :=
  fun i j => eval ![σ (W.ν (.inl i) 2), σ (W.ν (.inl i) 0)]
    (frameColumn (chosenSplits W.hd (σ ∘ W.a) u) j)

def lowLabels (d : ℕ) : Set (FrameLabels d) := Set.range Sum.inl

/-- A polynomial identity in the Jacobian ideal with the differential
zero on the joining line. -/
def Representative (v : FrameLabels d → R) (P Q D : MvPolynomial (Fin 2) R) : Prop :=
  let f := dehom (form (σ ∘ W.a))
  (∑ i, MvPolynomial.C (v i) * frameColumn (chosenSplits W.hd (σ ∘ W.a) u) i) =
      P * pderiv 1 f - Q * pderiv 0 f + D * f ∧ onJoining P = 0

/-- Split all the rows at once and keep the witnesses for every
polynomial identity. -/
structure KernelData (m : ℕ) where
  basis : ResidueFrame (W.nodeMatrix σ u) (lowLabels d) m
  P : Fin m → MvPolynomial (Fin 2) R
  Q : Fin m → MvPolynomial (Fin 2) R
  D : Fin m → MvPolynomial (Fin 2) R
  eqn : ∀ k, W.Representative σ u (basis.W.col k) (P k) (Q k) (D k)

/-- Apply joining_zero to the restricted column to obtain vanishing
also at the omitted node. Use nodal_numerator over the fraction field,
tested in ℂ at the injective generic mark. The Hessian and the list
of common zeros are given by W.node in coordinates [y,1,x]. Finish
by joining_differential.
See trperiod, Lemma `lem:gen`. -/
theorem generic_representative {K : Type} [Field K] [Algebra ℚ K] [Algebra H.A K]
    [IsFractionRing H.A K] (gen : Function.Injective (H.eval s₀))
    (enough : W.EnoughAttachments)
    (top : IsUnit (infinityTest (algebraMap H.A K ∘ W.a)))
    (v : FrameLabels d → K) (hv : W.nodeMatrix (algebraMap H.A K) top *ᵥ v = 0) :
    ∃ P Q D, W.Representative (algebraMap H.A K) top v P Q D := by
  sorry

/-- Reserved for oai-miner. Clear one denominator for the coefficients of W, T, Z, P, Q and D
and the infinity test. Over the corresponding localization the identities
hold by injection into the fraction field. Specialize along each pass.
Use frameColumn_natural for the actual universal choice of columns.
See trperiod, Lemma `lem:gen`. -/
theorem kernel_away {K : Type} [Field K] [Algebra ℚ K] [Algebra H.A K]
    [IsFractionRing H.A K] (gen : Function.Injective (H.eval s₀))
    {top : IsUnit (infinityTest (algebraMap H.A K ∘ W.a))}
    {m : ℕ} (b : W.KernelData (algebraMap H.A K) top m) :
    ∃ a : H.A, H.eval s₀ a ≠ 0 ∧
      ∀ {J : Hall} (r : W.Restriction J), IsUnit (r.p.ψ a) →
        Nonempty (W.KernelData r.p.ψ r.inf m) := by
  sorry

/-- Read the splitting after evaluation at a complex mark. The coordinate
map T gives the inverse on the kernel and its zero entries give the
reverse filtration implication. Reindex the rows by e and transport
the polynomial identities with the very same permutation.
See trperiod, Lemma `lem:gen`. -/
theorem kernel_numerators {J : Hall} (r : W.Restriction J)
    {m : ℕ} (b : W.KernelData r.p.ψ r.inf m)
    {B : Type} [Fintype B] [DecidableEq B] [DecidableEq S.o] [DecidableEq S.a]
    (e : Rows S B ≃ FrameLabels d) : Nonempty (Numerators (r.face e) (Fin m)) := by
  sorry

/-- Take the inverse image of the finite chart on the proper curve,
using the labelled projection. Lift all finite sections through this
open immersion, then form the same signed differences on the affine
part. Use the projection and smoothness to check the dimension and
finiteness over the affine part of the plane.
See trperiod, Lemma `lem:gen`. -/
theorem finite_chart (gen : Function.Injective (H.eval s₀)) :
    ∃ a : H.A, H.eval s₀ a ≠ 0 ∧
      ∀ {J : Hall} (r : W.Restriction J), IsUnit (r.p.ψ a) →
      ∀ {B : Type} [Fintype B] [DecidableEq B] [DecidableEq S.o] [DecidableEq S.a]
        (e : Rows S B ≃ FrameLabels d), Nonempty (AffinePart (r.face e)) := by
  sorry

end SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source

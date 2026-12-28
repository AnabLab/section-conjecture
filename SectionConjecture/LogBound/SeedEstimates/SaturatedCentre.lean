import SectionConjecture.LogBound.SeedEstimates.NodeFrame
import SectionConjecture.LogBound.SeedEstimates.DisplacedLeaf
import SectionConjecture.LogBound.Active.Indices
import SectionConjecture.LogBound.ScalarCopy.Internal

/-!
# The active flag at the centre of the moving disk

Doubt 3 of #3672, S2 (P-a), part of #2721. On the punctured disk the prescribed family of
flags admits a uniformly bounded adapted frame. At each retained centre, the table flag pulled
back to the frame coordinates is specified by the values of analytic sections. By
`NodeFrame.saturation_iff` this identifies the table flag with the flag of the frame at zero,
already over the ordinary complex numbers.

`AnalyticFrame.of_saturated_family` gives the small-disk flag of that same frame and the
active equality for `JointPlan.Centres.OriginalMatch.centre_nearCases`. The fixed change of
coordinates works on the whole disk (`tableChange_push`). The identification of the values of
analytic sections with the specialization of the generated Laurent flag is a separate input.

See the addendum, Propositions `prop:moving` (M3–M4) and `prop:disks`, and Remark `rem:beyond`.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates

open OAI.AlgebraicGeometry.ZilberPink OAI.AlgebraicGeometry.ZilberPink.Availability
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid PadCalculus
open FlagInterpolation hiding ht Maps
open Transport OrientationData
open Active.Stage (test)
open ScalarCopy.Labels (columns)
open Filter Topology

/-- `AnalyticFrame.of_family` with the moving flag as an internal flag: on the small disc it is
the externalization of the flag of the germ of the family with the degrees `d` (addendum,
`prop:disks`, `rem:beyond`). -/
theorem AnalyticFrame.of_family_flag {α : Type} {m : ℕ} (W : Set α) (d : Fin m → ℤ)
    (Φ : α → ℂ → Matrix (Fin m) (Fin m) ℂ) {r C : ℝ} (hr : 0 < r) (hC : 0 ≤ C)
    (hΦ : FrameFamilyBounds W d Φ r C) :
    ∀ᵂ M, ∀ [IndexWorld M] {p : ★ℝ → Prop} [Alcove p], BoundLE Limited p →
      ∀ y : ★α, ☆(y ∈ W) → ∃ A : AnalyticFrame p (Fin m), A.d = d ∧
        ∀ z, InSmallDisc p z → A.F z = asFlt ℂ (Fin m)
          ✧(FlagInterpolation.push (⬡(famGerm Φ y) z)
            (FlagInterpolation.std fun i => natDegrees d (Fin.val i))) := by
  eventually M =>
  intro _ p _ low y hy
  obtain ⟨A, hd, hs⟩ := ‡(AnalyticFrame.of_family W d Φ hr hC hΦ) low y hy
  exact ⟨A, hd, fun z hz => ‡(AnalyticFrame.flag_eq d) A hd _ z hz (hs z hz)⟩

variable {α : Type} {m : ℕ} {W : Set α} {e : Fin m → ℤ}
    {Ψ : α → ℂ → Matrix (Fin m) (Fin m) ℂ} {r C : ℝ}

/-- A frame-free description of the central table flag by analytic sections suffices to
identify it with the flag of the saturated frame in table coordinates. -/
theorem FrameFamilyBounds.table_eq {I : Type} {F : ℂ → Tape ℂ (Fin m)} {y : α}
    (hΨ : FrameFamilyBounds W e Ψ r C) (hr : 0 < r) (hy : y ∈ W)
    (hshow : ∀ s, s ≠ 0 → ‖s‖ < r → Shows (F s) e (Ψ y s))
    {B : Matrix I (Fin m) ℂ} (hB : Function.Bijective B.mulVecLin) {E : Tape ℂ I}
    (htab : ∀ p x, x ∈ pull B E p ↔
      ∃ w : ℂ → Fin m → ℂ, AnalyticAt ℂ w 0 ∧
        (∀ᶠ s in 𝓝[≠] 0, w s ∈ F s p) ∧ w 0 = x) :
    push B (push (Ψ y 0) (std e)) = E := by
  have hu := (hΨ y hy 0 (by simpa using hr)).2.1
  have h0 := ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero
  have h : push (Ψ y 0) (std e) = pull B E := by
    funext p
    refine Submodule.ext fun x => ?_
    exact (NodeFrame.saturation_iff hr (fun s hs => (hΨ y hy s hs).1) h0 hshow p x).trans
      (htab p x).symm
  rw [h]
  funext p
  exact Submodule.map_comap_eq_of_surjective hB.surjective (E p)

variable {Z : FI}

/-- The fixed change from the numbered frame to the table, transferred at the internal
index of `Fin m`. This is the original matrix by `Displaced.ixOf_fin_star`. -/
def tableChange [M : World] [Arith M] [IndexWorld M] (B : Matrix Z.α (Fin m) ℂ) :
    iMat ℂ (columns Z).E (Fin m) :=
  ✧(Displaced.atIx (T := fun N => Matrix Z.α N.α ℂ) (fun _ => 0) B ⬡(ixOf (Fin m)))

/-- The ordinary change of coordinates remains invertible after externalization. -/
theorem tableChange_bijective (B : Matrix Z.α (Fin m) ℂ)
    (hB : Function.Bijective B.mulVecLin) :
    ∀ᵂ M, ∀ [IndexWorld M] [BaseArith M] [Fintype (columns Z).E],
      Function.Bijective (asMat ℂ (columns Z).E (Fin m) (tableChange B)).mulVecLin := by
  eventually M =>
  intro _ _ _
  have hm := ‡(natCast_star m)
  unfold tableChange
  constructor
  all_goals
    lin_transfer [hm]
    intros
    simp only [Nat.cast_id] at *
    subst_vars
    simp only [Displaced.atIx_self]
  · exact hB.injective
  · exact hB.surjective

/-- Read the flag of the germ in the same table coordinates at every internal parameter
and every argument. In particular the comparison at zero is compatible with the samples. -/
theorem tableChange_push (B : Matrix Z.α (Fin m) ℂ) (e : Fin m → ℤ)
    (Ψ : α → ℂ → Matrix (Fin m) (Fin m) ℂ) :
    ∀ᵂ M, ∀ [IndexWorld M] [BaseArith M] [Fintype (columns Z).E] (y : ★α) (z : ★ℂ),
      push (asMat ℂ (columns Z).E (Fin m) (tableChange B))
        (asFlt ℂ (Fin m) ✧(push (⬡(famGerm Ψ y) z)
          (std fun j => natDegrees e (Fin.val j)))) =
        asFlt ℂ (columns Z).E ✧(push B (push (Ψ y z) (std e))) := by
  eventually M =>
  intro _ _ _ y z
  rw [‡(asFlt_push ℂ)]
  congr 1
  have hm := ‡(natCast_star m)
  unfold tableChange famGerm
  lin_transfer [hm]
  intros
  simp only [Nat.cast_id] at *
  subst_vars
  simp only [Displaced.atIx_self]
  congr 1
  congr 1
  · exact of_natEntries Ψ _ _
  · funext j
    simp [natDegrees]

/-- The analytic frame at a retained internal centre, showing the moving flag throughout
the small disk and reading the nominated active table tape at zero. The hypothesis on the
table tapes involves only the punctured family and ordinary analytic sections. -/
theorem AnalyticFrame.of_saturated_family (hr : 0 < r) (hC : 0 ≤ C)
    (hΨ : FrameFamilyBounds W e Ψ r C) (F : α → ℂ → Tape ℂ (Fin m))
    (hshow : ∀ y ∈ W, ∀ s, s ≠ 0 → ‖s‖ < r → Shows (F y s) e (Ψ y s))
    (yc : ℕ → α) (retained : Set ℕ) (hy : ∀ n ∈ retained, yc n ∈ W)
    (eA : ℕ → Tape ℂ Z.α) (B : Matrix Z.α (Fin m) ℂ)
    (hB : Function.Bijective B.mulVecLin)
    (htab : ∀ n ∈ retained, ∀ p x, x ∈ pull B (eA n) p ↔
      ∃ w : ℂ → Fin m → ℂ, AnalyticAt ℂ w 0 ∧
        (∀ᶠ s in 𝓝[≠] 0, w s ∈ F (yc n) s p) ∧ w 0 = x) :
    letI : Nonempty α := ⟨yc 0⟩
    ∀ᵂ M, ∀ [IndexWorld M] [BaseArith M] [Fintype (columns Z).E]
      {p : ★ℝ → Prop} [Alcove p], BoundLE Limited p →
      ∀ i : ★ℕ, test retained i →
        ∃ A : AnalyticFrame p (Fin m), A.d = e ∧
          (∀ z, InSmallDisc p z → A.F z = asFlt ℂ (Fin m)
            ✧(push (⬡(famGerm Ψ ✧(yc i)) z) (std fun j => natDegrees e (Fin.val j)))) ∧
          push (asMat ℂ (columns Z).E (Fin m) (tableChange B)) (A.F 0) =
            asFlt ℂ (columns Z).E ✧(eA i) := by
  let : Nonempty α := ⟨yc 0⟩
  have agree : ∀ n ∈ retained, push B (push (Ψ (yc n) 0) (std e)) = eA n :=
    fun n hn => hΨ.table_eq hr (hy n hn) (hshow _ (hy n hn)) hB (htab n hn)
  eventually M =>
  intro _ _ _ p _ low i hi
  unfold test at hi
  have hiW : ☆(⬡(☆(yc i)) ∈ W) := by
    transfer [hi]
    exact hy _ hi
  obtain ⟨A, hd, hA⟩ := ‡(AnalyticFrame.of_family_flag W e Ψ hr hC hΨ) low ✧(yc i) hiW
  refine ⟨A, hd, hA, ?_⟩
  rw [hA 0 (wet_zero p), ‡(tableChange_push B e Ψ)]
  congr 1
  lin_transfer [hi]
  intros
  exact agree _ (by assumption)

end SectionConjecture.LogBound.SeedEstimates

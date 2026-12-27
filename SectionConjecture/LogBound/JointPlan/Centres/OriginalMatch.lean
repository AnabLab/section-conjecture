import SectionConjecture.LogBound.JointPlan.Centres.RawSource
import SectionConjecture.LogBound.JointPlan.Centres.OriginalDisplay

/-!
# The central case at the actual marked point (route (A1), local consumer)

Doubt 3 of #3672, S2 (part of #2721). The display of the moving disk is nominated from one
ordinary source chosen before any centre is picked (`RawSource`). The central case of the disk
is compared with that display at the actual marked centre of the lift, at `σ = 0`, in Betti
coordinates and without any pick of a scale. The comparison is the *unspun* centre
`⟨A, quiescent H, D⟩` (the shape of `Availability.scene`, without the period matrix and twist
at a pick): `A` is the central evaluation of the fixed family of moving flags in the frame of the
table, and `H` the Hodge grading there.

* `centre_nearCases`: the Betti form of the centre step. If the active flag `A` and the quiescent
  flag of `H` are the two transferred tapes of the display, then the shifted centre is near every
  case carrying the display exactly (`DiskCentre.CentralDisplay`), given the markers of the
  shifted centre. This is the hypothesis `NearCases … Y` of `DiskCentre.near_probe_centre` and
  `centre_probe_dy_near`.
* `transfer_tapes`: the ordinary agreement of the nominated tapes with the central evaluation of
  the fixed family, on the retained lifts, transfers to every internal index of the retained set.

Not here: producing the fixed family from the generation (it needs the Laurent construction
through `sp` with the same issued leaves, doubt 2), and any further displacement of the centre,
which gives only a comparison bound.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.JointPlan.Centres.OriginalMatch

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence Groups PeriodBounds
open Nonstandard Grid Availability
open FlagInterpolation hiding ht Maps
open ProbeProducts MarkedSystems FormalFlags
open Active Active.Stage Realization MeasuredFlags MarkedWires Restriction
open ScalarCopy ScalarCopy.Labels Jet.PowerFrame ProbeState

section Centre

variable [M : World] [Arith M] [BandRules M] {I : Type} [FrameIx I] [Fintype I] [DecidableEq I]

/-- The unspun central case at the actual marked point: the active Betti flag `A`, the quiescent
flag of the Hodge grading `H` and the gauge `D`. No pick of a scale enters. -/
def centre (A : Tape (★ℂ) I) (H : GL I (★ℂ)) (D : GL I (★ℝ)) : Case I :=
  ⟨A, quiescent H, D⟩

/-- **The centre step, Betti form.** If the two flags of the unspun centre are the transferred
tapes `F`, `G` of the display, then with the markers of the shifted centre it is near every case
that carries the display exactly. -/
theorem centre_nearCases {k β : ★ℝ} {v : ℕ} [Giant (swell k β)] (hk : Huge k) {A : Tape (★ℂ) I} {H : GL I (★ℂ)}
    {D : GL I (★ℝ)} {F G : iFlt ℂ I} (hA : A = asFlt ℂ I F) (hH : quiescent H = asFlt ℂ I G)
    {C : Case I} {w : iVec ℝ I} (display : DiskCentre.CentralDisplay k C F G w) {n : ★ℤ}
    (markers : Active.Markers k ((centre A H D).shift n) (fun j => st (asVec ℝ I w j))) :
    ((centre A H D).shift n).NearCases k β v C := by
  have : Giant (sExp k) := ⟨hk.exp⟩
  refine DiskCentre.nearCases_of_markers hk ?_ ⟨1, one_pos, ?_⟩ markers display.markers
  · change NearFlags _ A C.F
    rw [display.active, hA]
    exact NearFlags.refl _
  · change NearFlags _ (quiescent H) C.G
    rw [display.dormant, hH]
    exact NearFlags.refl _

end Centre

variable {Z : Systems}

/-- **The transfer of the ordinary agreement.** On the retained lifts the nominated moving tapes
`B n` are the central evaluations `eA n`, `eD n` of the fixed family in the frame of the table.
Then at every internal index of the retained set the transferred tapes agree. -/
theorem transfer_tapes (retained : Set ℕ) (B : ℕ → LongBlocks Z) (eA eD : ℕ → Tape ℂ Z.moving.α)
    (agree : ∀ n ∈ retained, (B n).F = eA n ∧ (B n).G = eD n) :
    ∀ᵂ M, ∀ [Arith M] [Fintype (columns Z.moving).E] (i : ★ ℕ), test retained i →
      (✧(eA i) : iFlt ℂ (columns Z.moving).E) = ✧((B i).F) ∧
        (✧(eD i) : iFlt ℂ (columns Z.moving).E) = ✧((B i).G) := by
  eventually M =>
  intro _ _ i hi
  unfold test at hi
  obtain ⟨E, hE⟩ : ∃ E : iFlt ℂ (columns Z.moving).E, E = ✧(eA i) := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : iFlt ℂ (columns Z.moving).E, F = ✧((B i).F) := ⟨_, rfl⟩
  obtain ⟨E', hE'⟩ : ∃ E' : iFlt ℂ (columns Z.moving).E, E' = ✧(eD i) := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : iFlt ℂ (columns Z.moving).E, G = ✧((B i).G) := ⟨_, rfl⟩
  rw [← hE, ← hF, ← hE', ← hG]
  constructor
  · transfer [hi, hE, hF]
    subst hE hF
    exact ((agree _ hi).1).symm
  · transfer [hi, hE', hG]
    subst hE' hG
    exact ((agree _ hi).2).symm

end

end SectionConjecture.LogBound.JointPlan.Centres.OriginalMatch

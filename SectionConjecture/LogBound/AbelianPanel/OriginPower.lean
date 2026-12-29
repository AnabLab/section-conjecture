import SectionConjecture.LogBound.AbelianPanel.RebasedStandard
import SectionConjecture.LogBound.AbelianPanel.OriginOffset
import SectionConjecture.LogBound.PeriodFlags.ReframedPower
import SectionConjecture.LogBound.PeriodFlags.JetDeck
import SectionConjecture.LogBound.PeriodFlags.SignedPowers

/-!
# One integral change of quotient coordinates per lifted origin

Keep the globally shifted panel for arithmetic. Rebase its original
unshifted companion at a particular marked origin. On every return the
same integer matrix pushes both Betti tapes to the local determination,
without changing the torus panel or the de Rham flag.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.AlgebraicGeometry.ZilberPink Availability
open PeriodBounds MarkedSystems FormalFlags GeometricFamilies
open AGp Module Matrix Groups
open FlagInterpolation (push)

namespace SectionConjecture.LogBound.AbelianPanel

open PeriodFlags JointPlan.Centres

variable {H : Hall} {G : AGp (Sp H.E)} {h d : ℕ}
    {E : G.VecExt} {Z : E.total.pt (Sp.pt (algebraMap H.E H.A))}
    {L : C(H.Mark, E.total.Lie (base H))} {L₀ : E.total.Lie (base H)}
    [ExpTheory] [PreconnectedSpace (G.pt (base H))]
    {m : G.Mark (base H) (Fin h)} {U : Panel 2 H (Request h d)}

set_option maxHeartbeats 400000 in
/-- The hypotheses on A and B are the common data from shifted_standard_half.
Only the value of the section is prescribed at o. The ambient point may vary. -/
theorem Standard.origin_power
    (A : Standard E Z m.betti (subtractOrigin E L L₀)) (B : Standard E Z m.betti L)
    (hg : G.AbVar) (hm : m.Integral)
    (hL : ∀ v, E.total.exp (base H) (L v) = atMark E.total Z v)
    (h₀ : L₀ ∈ E.total.latticeQ (base H))
    (ha : A.support = {i : Fin h | i.val < h / 2}) (hb : B.support = A.support)
    (basis : A.b = B.b) (period : A.Ω = B.Ω)
    (pow : PolynomialPower A.F.P d U)
    (o : H.Mark) (ho : E.total.exp (base H) L₀ = atMark E.total Z o) :
    let z := originOffset m hm hL o L₀ ho
    ∃ (T : Standard E Z m.betti (subtractOrigin E L (L o)))
      (U' : Panel 2 H (Request h d)) (u : T.F.P.Map B.F.P),
      T.b = A.b ∧ T.Ω = A.Ω ∧ T.support = A.support ∧ T.d = B.d ∧ T.F.c = B.F.c ∧
      u.dR = 1 ∧ u.β = bettiTranslation (fun j => bettiOffset E hg m.betti L₀ h₀ j + (z j : ℚ)) ∧
      PolynomialPower T.F.P d U' ∧
      ∀ {R : ℕ} (V : Panel 2 H (Request h (R - 1))) {J : Hall}
        (r : Pass J H) (v : EmbeddingReturn J),
        let M := GeneralLinearGroup.map (Int.castRingHom ℂ)
          (glSum (translateGL d z, (1 : GL (Coeff h d R) ℤ)))
        let X := (tilt (jetSum (R := R) U V) R).pull r
        let Y := (tilt (jetSum (R := R) U' V) R).pull r
        (∀ F : ModuleFlag ℂ (Ix h d R),
          push M.val (push (X.P v.y).val F) = push (Y.P v.y).val F) ∧
        push M.val (quiescent (v.shot X).H) = quiescent (v.shot Y).H := by
  intro z
  have diff : L o - L₀ ∈ E.total.latticeQ (base H) :=
    lattice_le_latticeQ (AGp.exp_eq_exp.mp ((hL o).trans ho.symm))
  have localPeriod : L o ∈ E.total.latticeQ (base H) := by
    simpa only [sub_add_cancel] using add_mem diff h₀
  obtain ⟨T, u, eb, ed, eΩ, es, ec, dr, bt⟩ := B.rebase hg hL (L o) localPeriod
  obtain ⟨U', pow'⟩ := signed_powers T.F.P d
  have tb := eb.trans basis.symm
  have tΩ := eΩ.trans period.symm
  have ts := es.trans hb
  have diffZ (j : Fin h) : bettiOffset E hg m.betti (L o - L₀) diff j = (z j : ℚ) := by
    have eq := bettiOffset_nsmul E hg m hm (L o - L₀) diff 1 z
      (by rw [one_smul]; exact (originOffset_lift m hm hL o L₀ ho).symm) j
    simpa only [Nat.cast_one, one_mul] using eq
  have shift (j : Fin h) : bettiOffset E hg m.betti (L o) localPeriod j =
      bettiOffset E hg m.betti L₀ h₀ j + (z j : ℚ) := by
    rw [← diffZ j]
    have eq : (⟨L o, localPeriod⟩ : E.total.latticeQ (base H)) =
        ⟨L₀, h₀⟩ + (⟨L o - L₀, diff⟩ : E.total.latticeQ (base H)) :=
      Subtype.ext (show L o = L₀ + (L o - L₀) by abel)
    simp only [bettiOffset, eq, map_add]
  refine ⟨T, U', u, tb, tΩ, ts, ed, ec, dr, bt.trans ?_, pow', ?_⟩
  · exact congrArg bettiTranslation (funext shift)
  intro R V J r v
  let w := r.lift v.y
  have fixed : ∀ j, (A.F.P.P w).val j (.inl ()) = if j = .inl () then 1 else 0 := by
    rw [A.row]
    rintro (⟨⟩ | j) <;> simp
  have row : (T.F.P.P w).val = cycleShift (fun j => -(z j : ℂ)) * (A.F.P.P w).val := by
    rw [T.row, tb, tΩ]
    exact originOffset_row m hm hL hg o L₀ ho A w
  exact jet_reframe (U := U) U' V r v z (pow.reframed pow' w w z fixed row
    (A.half_drape ha w) (T.half_drape (ts.trans ha) w))

end SectionConjecture.LogBound.AbelianPanel

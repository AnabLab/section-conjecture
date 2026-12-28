import SectionConjecture.LogBound.PassiveWindows.ScalarTurnErrors
import SectionConjecture.LogBound.ScalarSteps.DomeLoops
import SectionConjecture.LogBound.ScalarSteps.MarkedStep

/-!
# The two outer changes of marking at the scalar endpoints

Use the full scalar registers of trcal 449–495 and the markings of
pojunction 146–201. Each change of roots induces a permutation of the
finite alphabet. Take all the cast estimates before choosing the markings.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.ScalarSteps

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Circuit CAT Presentation Filter
open HodgeBounds RecoveryOrders Matrix
open PadicSchanuel Polylogarithm FourierFrames TorusPaths TorusActions TorusCovariance
open OAI.AlgebraicGeometry.ZilberPink.Grid (ScaleCap)
open scoped Alphabet Topology

variable [Digit] [OperatorBounds] [Stabilize.{1,1}] {F : ThermalInput} {S : Mask (Safe F.C.mood)}
  {Y : Type} [PeriodBounds.Alphabet Y] {s : Shape} {N : ℕ} [NeZero N]
  (pc : GL s.Wire (ZMod N) →* Equiv.Perm Y)

/-- The marking may depend on the day. Its effect on the stable cell
is one fixed alphabet permutation. -/
theorem turn_on_page (v : F.ι → s.Q → ℂ) (b : ∀ j, Endpoint N (point (v j))) :
    ∃ e : GL s.Wire (ZMod N),
      (∀ᶠ j in F.C.U, between (s := s) (marking N (v j)) (b j) = e) ∧
      ∀ n (x : Dome F.C S (F.page n Y)),
        run (R := ThermalReg (F.b.env F.side F.price).thermalScale)
          (turn (pageAction F n pc) v b) x.val.cell =
            (run (F.mapG n (pc e)) x).val.cell := by
  obtain ⟨e, he⟩ : ∃ e : GL s.Wire (ZMod N),
      ∀ᶠ j in F.C.U, between (s := s) (marking N (v j)) (b j) = e :=
    Ultrafilter.eventually_exists_iff.mp (.of_forall fun j => ⟨_, rfl⟩)
  refine ⟨e, he, fun n x => ?_⟩
  let d := MatrixIso.perm (X := (F.page n Y).post) fun j => pageAction F n pc j e
  change _ = run d x.val.cell
  apply Stable.run_congr
  intro V z
  apply MatrixIso.run_congr
  filter_upwards [he] with j hj
  unfold turn d
  simp only [hj]

variable {A : Arena} {G : Glow A} (r t : RecoveryOrders G F S)
  [AddCommGroup Y] {Q : SeedTable} (d : SeedPreparation Q Y)
  [∀ R, WSpace (Dome F.C S R)]

/-- Pay the outer changes of marking in the original signal units. The cast
works for both ends of any marked list for which the limiting permutations
meet the combined error budget. The witnesses have the very cells used by
the ordered Taylor gates, before adjoining the auxiliary states. -/
theorem played_turn_errors (h : r.Hot) (hk : 1 < F.k)
    {J J' ε δ : ℝ} {z y : A Y} {x : Bool → G Y}
    {a : Bool → ∀ c : r.Cast, Dome F.C S (F.page c.n Y)}
    (p : ∀ i, r.season.Plays (x i) (a i)) :
    ∀ᶠ c : r.Cast in r.season.L, ∀ m, c.n = m + 3 →
      ∀ (v : Bool → F.ι → s.Q → ℂ) (b : ∀ i j, Endpoint N (point (v i j))),
      (∀ᶠ j in F.C.U,
        let e := fun i => pc (between (s := s) (marking N (v i j)) (b i j))
        (dist (thaw G J' z) (run (e false) (x false)) +
          dist (run (e true) (x true)) (thaw G J y)) /
          (ScaleCap.width * √(Real.log F.k)) < 7 * ε / 128 - δ) →
      ∃ u : Bool → Dome F.C S (F.page c.n Y),
        (∀ i, (u i).val.cell = run (R := ThermalReg (F.b.env F.side F.price).thermalScale)
          (turn (pageAction F c.n pc) (v i) (b i)) (a i c).val.cell) ∧
        dist (t.target d J' c z).cell (t.adorn d c.n (u false).val).cell +
          dist (t.adorn d c.n (u true).val).cell (t.target d J c y).cell ≤
            (7 * ε / 128 - δ) * signal F.k m := by
  let good (e : Bool → GL s.Wire (ZMod N)) : Prop :=
    (dist (thaw G J' z) (run (pc (e false)) (x false)) +
      dist (run (pc (e true)) (x true)) (thaw G J y)) /
      (ScaleCap.width * √(Real.log F.k)) < 7 * ε / 128 - δ
  let u := fun (e : Bool → GL s.Wire (ZMod N)) i (c : r.Cast) =>
    run (F.mapG c.n (pc (e i))) (a i c)
  have pay : ∀ᶠ c : r.Cast in r.season.L, ∀ e, good e → ∀ m, c.n = m + 3 →
      dist (t.target d J' c z).cell (t.adorn d c.n (u e false c).val).cell +
        dist (t.adorn d c.n (u e true c).val).cell (t.target d J c y).cell ≤
          (7 * ε / 128 - δ) * signal F.k m := by
    refine eventually_all.mpr fun e => ?_
    by_cases he : good e
    · have hp := PassiveWindows.JointCast.scalar_turn_errors r t d h hk
        (J := J) (J' := J') (z := z) (y := y) (ε := ε) (δ := δ) (θ := 0)
        (h.promises.gate (pc (e false)) (p false))
        (h.promises.gate (pc (e true)) (p true)) (by rw [add_zero]; exact he)
      filter_upwards [hp] with c hc _ m hm
      exact hc m hm _ _ (by simp [u])
    · exact .of_forall fun _ h' => (he h').elim
  filter_upwards [pay] with c hc m hm v b room
  choose e he cells using fun i => turn_on_page (F := F) (S := S) pc (v i) (b i)
  refine ⟨fun i => u e i c, fun i => (cells i c.n (a i c)).symm, hc e ?_ m hm⟩
  obtain ⟨j, hj, hj'⟩ := (room.and (eventually_all.mpr he)).exists
  dsimp only at hj
  rw [hj' false, hj' true] at hj
  exact hj

end
end SectionConjecture.LogBound.ScalarSteps

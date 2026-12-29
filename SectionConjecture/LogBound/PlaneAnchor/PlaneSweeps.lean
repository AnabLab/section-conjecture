import SectionConjecture.LogBound.PlaneAnchor.JointReading
import SectionConjecture.LogBound.PlaneAnchor.SliceTurnPath
import SectionConjecture.LogBound.PlaneAnchor.PlaneTurn

/-!
# Placing the swept readings in the original plane family

The local total space need only map to the marked family away from the
central fibre. Use the projection formula at each lifted point. The map
of total spaces then gives the required marked sweep on every sheet.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneChart

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi Transport
open AlgebraicGeometry MvPolynomial Filter Topology
open Node Smoothing.Necks
open scoped unitInterval

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E] {ι τ : Type}
    {A : AffineChart E} {a : ι → A.A} {f : MvPolynomial (Option τ) A.A}
    (P : PlaneChart A a f) {S G X O D : Type}
    [NormedAddCommGroup S] [NormedSpace ℂ S] [NormedAddCommGroup G] [NormedSpace ℂ G]
    [TopologicalSpace X] [TopologicalSpace O] [TopologicalSpace (Option D)]
    [DiscreteTopology (Option D)] [Finite D]
    {p : S} {g : G} {F : Pencil S G} {C : Option D → Chart S G}
    {u v c : Option D → ℂ} {U V K : Set (S × G × ℂ)} {r : ℝ}
    {π : X → S × G × ℂ} {j : C(F.locus U, X)} {H : Chart.Cuts F C U K r u v}
    {J : Type} {B : J → (S × G × ℂ) × ℂ × ℂ → ℂ}
    {b : S → A.H.Pt} {G' : G → τ → ℂ}
    {s : S × G × ℂ → ℂ → P.star.U.H.Mark}
    (M : SchFT P.star.U.H.A)

/-- The location comparison and the lift to the complete smooth family
hold on one neighbourhood for all sheets. The slice and the realization
of each crossing may be chosen afterwards. -/
theorem plane_sweeps (W : H.Product π j V O) (base : ∀ z, π (j z) = z.val.1)
    (R : ∀ e, Reading (C e) p g B (u e) (v e) (c e))
    (hv : V ∈ 𝓝 (p, g, (0 : ℂ)))
    (loc : ∀ᶠ y in 𝓝 (p, g, (0 : ℂ)), ∀ z, Puiseux.q z = y.2.2 →
      P.coords (P.star.U.H.loc (s y z)) =
        eval₂Hom (b y.1).toRingHom (splice (G' y.2.1) y.2.2))
    (m : C({x // π x ∈ V ∧ (π x).2.2 ≠ 0}, M.X.pt ℂ))
    (proj : ∀ᶠ y in 𝓝 (p, g, (0 : ℂ)), ∀ z, Puiseux.q z = y.2.2 →
      ∀ q, π q.val = y → M.π.pt (m q) = P.star.U.H.seat (P.star.U.H.loc (s y z))) :
    ∀ᶠ y in 𝓝 (p, g, (0 : ℂ)), ∃ hy : y ∈ V, ∀ z, Puiseux.q z = y.2.2 →
      Continuous (fun t : I => s (circleAt y t) (z + (t : ℂ))) →
      P.star.U.H.loc (s y z) = P.star.U.H.loc (s y (z + 1)) ∧
      ∃ γ : Path (s y z) (s y (z + 1)),
        (∀ t, γ t = s (circleAt y t) (z + (t : ℂ))) ∧
        ∀ (i : C(M.pt (P.star.U.H.seat (P.star.U.H.loc (s y z))), X))
          (L : W.Slice ⟨y, hy⟩ i) (n : ∀ e, (R e).Realization F y z),
          (∀ a h, m ⟨i a, h⟩ = a.val) →
          Nonempty (Turn M.π.pt (fun t => P.star.U.H.seat (P.star.U.H.loc (γ t)))
            (fun a => a.val) L.old (Smoothing.Necks.assemble fun e => (n e).cylinder.place L.affine)) := by
  have mem : ∀ᶠ y in 𝓝 (p, g, (0 : ℂ)), y ∈ V := hv
  filter_upwards [W.reading_turn base R hv, P.turn_path loc,
    eventually_whole_turn (mem.and proj)] with y turn path along
  obtain ⟨hy, turn⟩ := turn
  refine ⟨hy, fun z hz hc => ?_⟩
  obtain ⟨he, γ, hγ⟩ := path z hz hc
  refine ⟨he, γ, fun t => (hγ t).1, ?_⟩
  intro i L n inc
  obtain ⟨T⟩ := turn z hz _ i L n
  have good (q : {q : X × I // π q.1 = circleAt y q.2}) :
      π q.val.1 ∈ V ∧ (π q.val.1).2.2 ≠ 0 := by
    rw [q.property]
    refine ⟨(along q.val.2).1, ?_⟩
    change turnParameter y.2.2 q.val.2 ≠ 0
    rw [← q_turn hz]
    exact Puiseux.q_ne _
  let k : C({q : X × I // π q.1 = circleAt y q.2}, {x // π x ∈ V ∧ (π x).2.2 ≠ 0}) :=
    ⟨fun q => ⟨q.val.1, good q⟩, continuous_subtype_val.fst.subtype_mk good⟩
  refine ⟨T.pushAlong (m.comp k) ?_
    (fun a h => inc a (good ⟨(i a, 0), h⟩)) (fun a h => inc a (good ⟨(i a, 1), h⟩))⟩
  intro q
  rw [(hγ _).1]
  exact (along q.val.2).2 _ (q_turn hz q.val.2) (k q) q.property

end SectionConjecture.LogBound.PlaneAnchor.PlaneChart

import SectionConjecture.LogBound.PlaneAnchor.SheetTurns

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open AlgebraicGeometry Node Smoothing.Necks
open scoped unitInterval

namespace Node.Chart.Cuts.Product.Sheets

variable {S G E X O J : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [TopologicalSpace X] [TopologicalSpace O]
    [TopologicalSpace (Option E)] [DiscreteTopology (Option E)]
    {p : S} {g : G} {F : Pencil S G} {A : Option E → Chart S G}
    {u v c : Option E → ℂ} {U V K : Set (S × G × ℂ)} {r : ℝ}
    {π : X → S × G × ℂ} {j : C(F.locus U, X)} {H : Cuts F A U K r u v}
    {N : J → (S × G × ℂ) × ℂ × ℂ → ℂ}
    {R : ∀ e, Reading (A e) p g N (u e) (v e) (c e)}
    {D : Hall} {M : SchFT D.A} {W : Set ((S × G × ℂ) × ℂ)} {loc : ↥W → D.Pt}


open Filter Topology

/-- For trperiod.tex 1145–1151 and #2721 C2.5, the given path over a
positive turn carries the same moving cylinders as the initial slice.
Use `reading_turn`, `Turn.pushAlong` and the map of Z as in `plane_sweeps`.
The supplied marking path cannot be replaced by an existential one. -/
theorem prescribed_turn [Finite E] (Z : Sheets F R π V M loc) (P : H.Product π j V O)
    (base : ∀ z, π (j z) = z.val.1) (hv : V ∈ 𝓝 (p, g, (0 : ℂ))) :
    ∀ᶠ y in 𝓝 (p, g, (0 : ℂ)), ∀ w : ↥W, w.val.1 = y →
      ∀ {s r : D.Mark} (γ : Path s r),
        (∀ t, ∃ u : ↥W, u.val.1 = circleAt y t ∧ loc u = D.loc (γ t)) →
        ∀ L : Z.Placement P w s,
          Nonempty (Turn M.π.pt (fun t => D.seat (D.loc (γ t)))
            (fun a => a.val) L.slice.old L.neck) := by
  filter_upwards [P.reading_turn base R hv] with y turn
  obtain ⟨hy, turn⟩ := turn
  intro w hw s r γ hγ L
  subst hw
  obtain ⟨T⟩ := turn w.val.2 (Z.time w) _ L.i L.slice L.d
  have good (q : {q : X × I // π q.1 = circleAt w.val.1 q.2}) :
      π q.val.1 ∈ V ∧ (π q.val.1).2.2 ≠ 0 := by
    obtain ⟨u, hu, -⟩ := hγ q.val.2
    rw [q.property, ← hu, ← Z.time u]
    exact ⟨Z.sub u, Puiseux.q_ne _⟩
  let k : C({q : X × I // π q.1 = circleAt w.val.1 q.2}, {x // π x ∈ V ∧ (π x).2.2 ≠ 0}) :=
    ⟨fun q => ⟨q.val.1, good q⟩, continuous_subtype_val.fst.subtype_mk good⟩
  refine ⟨T.pushAlong (Z.map.comp k) (fun q => ?_)
    (fun a h => L.inc a (good ⟨(L.i a, 0), h⟩)) (fun a h => L.inc a (good ⟨(L.i a, 1), h⟩))⟩
  obtain ⟨u, hu, hl⟩ := hγ q.val.2
  exact (Z.proj u (k q) (q.property.trans hu.symm)).trans (congrArg D.seat hl)

end Node.Chart.Cuts.Product.Sheets
end SectionConjecture.LogBound.PlaneAnchor

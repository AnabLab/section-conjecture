import SectionConjecture.LogBound.SeedEstimates.GeometricArrows

/-!
# Stage evaluation of the ordinary geometric plan

Choose the plan and its finite arrows before entering a world. At the stage
it suffices to match the marked entries and the named fuel occurrences.
The recursive construction identifies each comparison and Laurent flag in
the prescribed coordinates. It uses the actual fuel gauges and chooses
induced gauges using the Betti matrices.

The ordinary geometric plan itself, the common lift of its entries, and the
framed fuel symbols are inputs to this result. Rational weight comparison
and the analytic laws governing the circle readings are separate steps.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open OAI.NumberTheory.Transcendence Groups Matrix PeriodBounds MarkedSystems FormalFlags
open Nonstandard Grid Transport OrdinaryTree MatrixApprox
open scoped LaurentSeries

variable {R P : Type} [CommRing R] {φ : P → R →+* ℂ}
  {n : FI} {B : P → PointComparison n}
  {Y : ∀ (K : Type) [Field K], (R →+* K) → ModuleFlag K⸨X⸩ n}

variable
  (coordinates_plus : ∀ {K i j I J : Type} [Field K]
    [Fintype i] [DecidableEq i] [Fintype j] [DecidableEq j]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (e : i ≃ I) (q : j ≃ J) (F : ModuleFlag K i) (G : ModuleFlag K j),
    (F.map (basisMap K e)).plus (G.map (basisMap K q)) =
      (F.plus G).map (basisMap K (e.sumCongr q)))
  (coordinates_map : ∀ {K i j I J : Type} [Field K]
    [Fintype i] [DecidableEq i] [Fintype j] [DecidableEq j]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (e : i ≃ I) (q : j ≃ J) (F : ModuleFlag K i) (g : Matrix J I K),
    (F.map (basisMap K e)).map g =
      (F.map (g.submatrix q e)).map (basisMap K q))
  (coordinates_comap : ∀ {K i j I J : Type} [Field K]
    [Fintype i] [DecidableEq i] [Fintype j] [DecidableEq j]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (e : i ≃ I) (q : j ≃ J) (G : ModuleFlag K j) (g : Matrix J I K),
    (G.map (basisMap K q)).comap g =
      (G.comap (g.submatrix q e)).map (basisMap K e))

include coordinates_plus in
/-- Both comparisons and Laurent flags in the ordered sum framing. -/
theorem Stage.matches_sum {m : FI} (A : P → PointComparison m) (B : P → PointComparison n)
    (V : ∀ (K : Type) [Field K], (R →+* K) → ModuleFlag K⸨X⸩ m)
    (W : ∀ (K : Type) [Field K], (R →+* K) → ModuleFlag K⸨X⸩ n) :
    ∀ᵂ M, ∀ [BandRules M] [AutWorld M] {S : Transport.Scale} (u : Stage R P S)
      {I J : Type} [Fintype I] [DecidableEq I] [FrameIx I]
      [Fintype J] [DecidableEq J] [FrameIx J]
      {X : ComparisonFamily S.diagram I} {Y : ComparisonFamily S.diagram J}
      {F : ModuleFlag S.K⸨X⸩ I} {G : ModuleFlag S.K⸨X⸩ J},
      u.matches m A V X F → u.matches n B W Y G →
      u.matches (FI.of (m.α ⊕ n.α)) (fun p => (A p).sum (B p))
        (fun K _ ψ => (V K ψ).plus (W K ψ)) (X.sum Y) (F.plus G) := by
  eventually M =>
  intro _ _ S u I J _ _ _ _ _ _ X Y F G h k
  obtain ⟨e, a, he, ha, rfl, rfl⟩ := h
  obtain ⟨q, b, hq, hb, rfl, rfl⟩ := k
  have := ‡localComparison S.twist
  exact ⟨e.sumCongr q, _, ‡(Coordinates.sum m n) e q he hq,
    ‡(Stage.sum_marks (R := R) A B) u a b ha hb, (LocalComparison.sum I J a b).symm,
    coordinates_plus e q _ _⟩

private theorem castL_reindex {i j I J K : Type} [Field K] (e : i ≃ I) (q : j ≃ J)
    (f : Matrix j i K) :
    (castL (f.submatrix q.symm e.symm)).submatrix q e = castL f := by
  ext r s
  simp [castL]

variable [Tangent.Current]

/-- Remove just the tag when descending into a subtree. In particular, the
frame and the entire function of gauges are retained. -/
def eraseTag [M : World] [Arith M] [BandRules M] [AutWorld M] {S : Transport.Scale}
    {Tag : Type} (ν : FuelNode S Tag) : FuelNode S Unit :=
  { ν with tag := () }

include coordinates_plus coordinates_map coordinates_comap

/-- Induction with the original comparison and Laurent flag identified at
*each* output, including all intermediate outputs. Vanishing of the logarithm
is only needed once, at the pre-specialization root. -/
theorem Plan.build (d : Plan φ n B Y) :
    ∀ᵂ M, ∀ [BandRules M] [AutWorld M] {S : Transport.Scale}, S.Good → Nonempty S.Pick →
    ∀ (u : Stage R P S), u.entries d →
    ∀ (ν : d.tree.Code → FuelNode S Unit),
      (∀ c, u.realizes (d.tree.input c).2 (ν c).Y (ν c).G (ν c).E) →
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (_ : FrameIx I)
      (X : ComparisonFamily S.diagram I) (F : ModuleFlag S.K⸨X⸩ I)
      (D : S.Pick → GL I (★ℝ)) (ev : Evaluation u.realizes d.tree X F D),
      (∀ c, eraseTag (ev.node c) = ν c) ∧ List.Forall₂ u.sameArrow d.arrows (evaluatedArrows ev) ∧
      u.matches n B Y X F := by
  induction d with
  | fuel s =>
    eventually M =>
    intro _ _ S _ _ u _ ν h
    have h₀ := h ()
    obtain ⟨e, b, he, -⟩ := h₀.1
    have gen : (ν ()).Genuine := ⟨(ν ()).frame, h₀.2⟩
    let ev := Evaluation.fuel (realizes := u.realizes) (s := s) (n := s.n) (ν ()) gen h₀ he.1
    refine ⟨_, _, _, _, _, _, _, ev, ?_, .nil, h₀.1⟩
    intro c
    cases c
    rfl
  | @plus i j A B V W a b ha hb =>
    eventually M =>
    intro _ _ S good pick u hu ν h
    obtain ⟨I, _, _, _, X, F, D, ev, hn, he, hx⟩ :=
      ‡ha good pick u (fun f hf => hu f (List.mem_append_left _ hf))
        (fun c => ν (.inl c)) (fun c => h (.inl c))
    obtain ⟨J, _, _, _, Z, G, E, ew, hm, hf, hz⟩ :=
      ‡hb good pick u (fun f hf => hu f (List.mem_append_right _ hf))
        (fun c => ν (.inr c)) (fun c => h (.inr c))
    refine ⟨_, _, _, _, _, _, _, ev.plus ew, ?_, List.rel_append he hf,
      ‡(Stage.matches_sum coordinates_plus A B V W) u hx hz⟩
    rintro (c | c)
    · exact hn c
    · exact hm c
  | @map i j A B V a f agree epi ha =>
    eventually M =>
    intro _ _ S good pick u hu ν h
    have := good.giant
    obtain ⟨I, _, _, _, X, F, D, ev, hn, he, hx⟩ :=
      ‡ha good pick u (fun g hg => hu g (List.mem_append_left _ hg)) ν h
    obtain ⟨e, b, hi, hb, rfl, rfl⟩ := hx
    have := ‡(Ix.finite_fixed j)
    obtain ⟨q, hj⟩ := ‡(Coordinates.fixed j)
    obtain ⟨c, hc⟩ := ‡(Stage.fixed_marks (R := R) B) u
    have hr := ‡(f.realizes agree) u e q b c hi hj hb hc
      (hu ⟨i, j, f⟩ (List.mem_append_right _ (List.mem_singleton_self _)))
    have hg := hr.goodMap
    have hs := (hg.msurj pick.some).mp (by rw [← hr.rat]; exact f.epi e q epi)
    choose E hE using fun p => exists_descend S.dust (D p)
      ((surjective_mulVec_map_iff _ (Rat.castHom (★ℝ))).mpr ((hg.msurj p).mpr hs))
    refine ⟨_, _, _, _, _, _, E, ev.map hj.1 hg hs hE, hn,
      List.rel_append he (.cons (f.same u e q hi hj hr) .nil), q, c, hj, hc, rfl, ?_⟩
    rw [coordinates_map e q, castL_reindex]
  | @comap i j A B W a f agree mono ha =>
    eventually M =>
    intro _ _ S good pick u hu ν h
    have := good.giant
    obtain ⟨J, _, _, _, Z, G, E, ev, hn, he, hz⟩ :=
      ‡ha good pick u (fun g hg => hu g (List.mem_append_left _ hg)) ν h
    obtain ⟨q, c, hj, hc, rfl, rfl⟩ := hz
    have := ‡(Ix.finite_fixed i)
    obtain ⟨e, hi⟩ := ‡(Coordinates.fixed i)
    obtain ⟨b, hb⟩ := ‡(Stage.fixed_marks (R := R) A) u
    have hr := ‡(f.realizes agree) u e q b c hi hj hb hc
      (hu ⟨i, j, f⟩ (List.mem_append_right _ (List.mem_singleton_self _)))
    have hg := hr.goodMap
    have hs := (hg.minj pick.some).mp (by rw [← hr.rat]; exact f.mono e q mono)
    choose D hD using fun p => exists_inherit S.dust (E p)
      ((injective_mulVec_map_iff _ (Rat.castHom (★ℝ))).mpr ((hg.minj p).mpr hs))
    refine ⟨_, _, _, _, _, _, D, ev.comap hi.1 hg hs hD, hn,
      List.rel_append he (.cons (f.same u e q hi hj hr) .nil), e, b, hi, hb, rfl, ?_⟩
    rw [coordinates_comap e q, castL_reindex]

/-- The stage evaluation uses the prescribed occurrences and the ordinary
arrows in order. Leaf gauges are unchanged. Intermediate gauges are induced
by those arrows. Stillness uses the vanishing at the original root. -/
theorem Plan.produces (d : Plan φ n B Y) : d.Produces := by
  intro hB
  eventually M =>
  intro _ _ S good pick u hu ν x h
  obtain ⟨I, _, _, _, X, F, D, ev, hn, he, hx⟩ :=
    ‡(Plan.build coordinates_plus coordinates_map coordinates_comap d)
      good pick u hu (fun c => eraseTag (ν c))
        (fun c => ⟨(h c).2.1, x c, (h c).2.2⟩)
  refine ⟨I, _, _, _, X, F, D, ev, ?_, he, hx, ?_, ‡(Stage.matches_still Y hB) u hx⟩
  · funext c
    have t := congrArg (fun w : FuelNode S Unit =>
      ({ w with tag := c } : FuelNode S d.tree.Code)) (hn c)
    have tag := congrArg (fun pos : d.tree.Code => ({ ν c with tag := pos } : FuelNode S d.tree.Code))
      (h c).1
    exact t.trans tag.symm
  · obtain ⟨e, _, he, -⟩ := hx
    exact he.1

end

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree

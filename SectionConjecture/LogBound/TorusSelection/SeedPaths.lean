import SectionConjecture.LogBound.TorusSelection.SeedProducer
import SectionConjecture.LogBound.TorusSelection.SeedRadius
import SectionConjecture.LogBound.SeedEstimates.PairedPlacement
import SectionConjecture.LogBound.SeedEstimates.RequestAntipodal

/-!
# The paths and markings of the seeds

Doubt 13 (#3672), the analytic part `SeedBase.exists_marked` of the seed source (#4501), on
the plan of oai-miner. It is proved here from one placement of each original cage over the
discrete fibre (`SeedBase.DiscretePlacements`, the statement of
`HallFrames.Placement.exists_of_discrete`, given to contributors):

* the cover of the punctured lines of a seed is the one of its placement, for both directions,
  with one marked point over the moving base point at each lift (one start);
* the markings are `GeneratingLine.placed` of the placement, the diagonals
  `GeneratingLine.diagonal_of_section` (with `PairRequest` giving `V.Good` and the projections
  giving the agreement of the two passes at the origin), the full condition the last part of
  `Projections.Everywhere`, and the spanning `Diagonal.spans`;
* the sections of `SeedSpread.Actual` are the bells of the diagonals, transported along the
  literal equality of systems of the carrier;
* the working radius is common to all seeds and lifts (`SeedBase.exists_radius`), and for each
  direction `Centre.exists_spanning_paths` gives `card I` paths with (R4); the paths of a seed
  are indexed by `Bool × Fin (card I)`, the slot of `(j, k)` being itself.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusSelection.Coverage

open SAV AV Vertical TorusCharts TorusCharts.Centre MarkedCharts MvPolynomial GenericData
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds
open OAI.AlgebraicGeometry.ZilberPink Availability FlagGeneration GeometricDetection
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open SeedEstimates.CircleSeed.GeometricTree

attribute [local instance] Counterexample.Coordinates.completedAlgebra

noncomputable section

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {X : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {c₀ : Counterexample G X m y} {c : c₀.Coordinates} {o : c₀.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {l : o.Charts f.π.toProjector}
  {U : ScalarOpen l.φ.W.family}
  {N : ℕ} {K L' : Type} [Field K] [Field L']
  [Algebra (MvPolynomial (Fin f.π.a) U.C.R) K] [Algebra K L']
  {B : Centre U N K L'} {σ : k →+* ℂ}

namespace SeedBase

/-- **Placements over discrete bases**: every cage, evaluated at points over a discrete space,
carries marked punctured lines with a placement (the statement of
`HallFrames.Placement.exists_of_discrete`). -/
def DiscretePlacements : Prop :=
  ∀ (H : Hall) (C : Cage H) (T : Type) [TopologicalSpace T] [DiscreteTopology T]
    (π : T → H.Pt),
    ∃ P : MarkedLines T, Nonempty (HallFrames.Placement C P fun t => (π t).toRingHom)

/-- A family over the image of a bijection extends to a family over the target. -/
theorem exists_family_of_bijective {α β : Type} {Fm : β → Sort*} {κ : α → β}
    (hκ : Function.Bijective κ) (v : ∀ x, Fm (κ x)) : ∃ w : ∀ t, Fm t, ∀ x, w (κ x) = v x := by
  let e := Equiv.ofBijective κ hκ
  refine ⟨fun t => cast (congrArg Fm (e.apply_symm_apply t)) (v (e.symm t)), fun x => ?_⟩
  exact eq_of_heq ((cast_heq _ _).trans (congr_arg_heq v (e.symm_apply_apply x)))

/-- A spanning bell with subsingleton names moves along an equality of systems with their
index types. -/
theorem exists_bell_of_eq {T : Type} [TopologicalSpace T] {P : MarkedLines T} {W : Hall}
    {I I' : Type} {fI : Fintype I} {dI : DecidableEq I} {fI' : Fintype I'}
    {dI' : DecidableEq I'} {Xs : ArithmeticSystem 2 W I} {Xs' : ArithmeticSystem 2 W I'}
    (h : (⟨I, fI, dI, Xs⟩ : Σ I : Type, Σ' (_ : Fintype I) (_ : DecidableEq I),
      ArithmeticSystem 2 W I) = ⟨I', fI', dI', Xs'⟩)
    (bl : Bell P I') (hs : bl.Spans) (hn : Subsingleton bl.Name) :
    ∃ b' : Bell P I, b' ≍ bl ∧ b'.Spans ∧ Subsingleton b'.Name := by
  cases h
  exact ⟨bl, HEq.rfl, hs, hn⟩

variable (S : SeedBase B σ)

/-- The image of a hole of the original cage is a hole of the line. -/
theorem spec_ψ_mem (t : S.Seed) {d : (S.J₀ t).A} (hd : d ∈ (S.C₀ t).holes) :
    S.spec t (S.ψ t d) ∈ (S.line t).holes := by
  have hq : S.ψ t d ∈ ((S.Q t).holes : Set (S.T t)) := by
    rw [← S.line_eq t]
    exact (S.C₀ t).mem_map_iff.mpr ⟨d, hd, rfl⟩
  have := Set.mem_image_of_mem (S.spec t) hq
  rw [S.central t] at this
  exact this

/-- Two holes of the original cage give two holes of the line. -/
theorem two_holes (t : S.Seed) (u : B.Fibre) (hl : (S.C₀ t).large) :
    ∃ q q' : (S.line t).holes, q ≠ q' := by
  obtain ⟨a, ha, a', ha', hne⟩ := Finset.one_lt_card.mp hl
  refine ⟨⟨_, S.spec_ψ_mem t ha⟩, ⟨_, S.spec_ψ_mem t ha'⟩, fun e => ?_⟩
  have hu := ((S.C₀ t).sep a ha a' ha' hne).map
    ((u.toRingHom.comp (S.spec t)).comp (S.ψ t))
  rw [map_sub] at hu
  apply hu.ne_zero
  have he := congrArg Subtype.val e
  simp only [RingHom.comp_apply] at he ⊢
  rw [he, sub_self]

/-- At a point of the original hall over a fibre point, the holes of the original cage are
those of the line. -/
theorem forall_holes_iff (t : S.Seed) {π : (S.J₀ t).Pt} (u : B.Fibre)
    (hπ : π.toRingHom = σ.comp (u.toRingHom.comp ((S.spec t).comp (S.ψ t)))) (z : ℂ) :
    (∀ d : (S.C₀ t).holes, z ≠ π.toRingHom d) ↔ ∀ q ∈ (S.line t).holes, z ≠ σ (u q) := by
  rw [hπ]
  constructor
  · intro h q hq
    have hq' : q ∈ (S.spec t '' ((S.Q t).holes : Set (S.T t))) := by
      rw [S.central t]
      exact hq
    obtain ⟨q', hq'', rfl⟩ := hq'
    have hm : q' ∈ ((S.C₀ t).map (S.ψ t)).holes := by
      rw [S.line_eq t]
      exact hq''
    obtain ⟨d, hd, rfl⟩ := (S.C₀ t).mem_map_iff.mp hm
    exact h ⟨d, hd⟩
  · intro h d
    exact h _ (S.spec_ψ_mem t d.2)

/-- At a point of the original hall over a fibre point, the auxiliary section of the original
cage is that of the moving line, specialized. -/
theorem aux_pt (t : S.Seed) {π : (S.J₀ t).Pt} (u : B.Fibre)
    (hπ : π.toRingHom = σ.comp (u.toRingHom.comp ((S.spec t).comp (S.ψ t)))) :
    π.toRingHom (S.C₀ t).aux = σ (u (S.spec t (S.Q t).aux)) := by
  rw [hπ, ← S.line_eq t]
  rfl

variable [Tangent.Current] {Kd : IntermediateField ℚ ℂ} {Pd : Desk Kd → Prop}
  {d Ed : Subtype Pd} {Nd : Ordinary.Generators d} {Bt : Ordinary.Tests Nd}

/-- **The paths, the auxiliary sections and the markings from placements**
(`SeedBase.exists_marked`, given placements over discrete bases). For each seed, the cover of
its punctured lines is the one of a placement of its original cage at the points of the
original hall over the fibre (`SeedBase.Geo`), the same for both directions; the markings are
`GeneratingLine.placed` of the placement with one marked point over the moving base point at
each lift; the sections are the bells of the diagonals; the working radius is common, and the
paths with (R4) come from `Centre.exists_spanning_paths` for each direction. -/
theorem exists_marked_of_placements (hpl : DiscretePlacements) (S : SeedBase B σ)
    (req : S.Λ → Ordinary.PairRequest Bt Ed)
    (carr : ∀ x, S.Carrying (S.kind x) (req x)) (hgeo : S.Geo req carr)
    (hB : Nonempty B.Fibre) (hbij : Function.Bijective S.kind) :
    ∃ P : S.Paths, letI : TopologicalSpace B.Fibre := ⊥;
      ∃ (A : (S.complete P).Actual)
        (mk : ∀ t j, LegendreBlock.Marking (A.P t j) (S.C₀ t).W)
        (diag : ∀ x j, SeedEstimates.GeneratingLine.Diagonal (mk (S.kind x) j) (req x).Y.V
          (carr x).left (carr x).right),
        (S.complete P).Marked A req carr mk diag := by
  let _ : TopologicalSpace B.Fibre := ⊥
  have : DiscreteTopology B.Fibre := ⟨rfl⟩
  obtain ⟨hev, hlarge, hpt⟩ := hgeo
  choose π hπ using hpt
  choose L hL using fun t => hpl (S.J₀ t) (S.C₀ t) B.Fibre (π t)
  obtain ⟨pl⟩ : Nonempty (∀ t, HallFrames.Placement (S.C₀ t) (L t)
      fun u => (π t u).toRingHom) := ⟨fun t => (hL t).some⟩
  obtain ⟨r, hr0, hr1, hr⟩ := S.exists_radius
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c = ((r / 2 : ℝ) : ℂ) := ⟨_, rfl⟩
  have hc0 : c ≠ 0 := by
    rw [hc]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  have hcn : ‖c‖ ≤ r := by
    rw [hc, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith
  -- the cover of the punctured lines
  have hU : ∀ t u (z : ℂ), z ∈ (L t).U u ↔ ∀ q ∈ (S.line t).holes, z ≠ σ (u q) :=
    fun t u z => ((pl t).mem u z).trans (S.forall_holes_iff t u (hπ t u) z)
  have haux : ∀ t u, (L t).aux u = σ (u (S.spec t (S.Q t).aux)) :=
    fun t u => ((pl t).aux u).symm.trans (S.aux_pt t u (hπ t u))
  have hconn : ∀ t u, IsPathConnected ((L t).U u : Set ℂ) := by
    intro t u
    have he : ((L t).U u : Set ℂ) = ((fun q => σ (u q)) '' ((S.line t).holes : Set B.ring))ᶜ := by
      ext z
      rw [SetLike.mem_coe, hU, Set.mem_compl_iff, Set.mem_image, not_exists]
      exact forall_congr' fun q => ⟨fun h ⟨hq, e⟩ => h hq e.symm, fun h hq e => h ⟨hq, e.symm⟩⟩
    rw [he]
    exact (((S.line t).holes.finite_toSet.image _).countable).isPathConnected_compl_of_one_lt_rank
      (Complex.rank_real_complex ▸ Nat.one_lt_ofNat)
  -- one marked point over the moving base point
  have hbase : ∀ t u, σ (u (S.cusp t)) + c ∈ (L t).U u :=
    fun t u => (hU t u _).mpr (hr t u c hc0 hcn)
  choose y₀ hy₀ using fun t u => (L t).exists_over ((L t).mem_U.mp (hbase t u))
  -- the diagonals and their bells
  let diag : ∀ x (_ : Bool), SeedEstimates.GeneratingLine.Diagonal
      (SeedEstimates.GeneratingLine.placed (pl (S.kind x))) (req x).Y.V
      (carr x).left (carr x).right :=
    fun x _ => SeedEstimates.GeneratingLine.diagonal_of_section (pl (S.kind x))
      (req x).selected.period_good (carr x).proj.agree
  have hbell : ∀ x (j : Bool), ∃ bl : Bell (L (S.kind x)) (S.frames (S.kind x)).I,
      bl ≍ (diag x j).bell j ∧ bl.Spans ∧ Subsingleton bl.Name := by
    intro x j
    refine exists_bell_of_eq (carr x).sys ((diag x j).bell j) ?_
      (show Subsingleton Unit from inferInstance)
    by_cases hn : Nonempty (req x).n.α
    · have hs := (diag x j).spans (hev x (pl (S.kind x))).2.2
      cases j
      · exact hs.1
      · exact hs.2
    · have : IsEmpty (req x).n.α := not_nonempty_iff.mp hn
      intro _ _
      exact Submodule.eq_top_iff'.mpr fun v => (Subsingleton.elim v 0) ▸ Submodule.zero_mem _
  choose bx hbx using hbell
  obtain ⟨gen, hgen⟩ := exists_family_of_bijective
    (Fm := fun t => ∀ j : Bool, Bell (L t) (S.frames t).I) hbij bx
  have hgs : ∀ t j, (gen t j).Spans ∧ Subsingleton (gen t j).Name := by
    intro t j
    obtain ⟨x, rfl⟩ := hbij.2 t
    rw [hgen x]
    exact (hbx x j).2
  -- the paths with (R4), for each direction
  choose γ name hcont hsrc hfin hmem hfi using fun t (j : Bool) =>
    exists_spanning_paths (L t) (gen t j) (hgs t j).1 (fun u => σ (u (S.cusp t)) + c)
      (hconn t) (y₀ t) (hy₀ t)
  have aux_clear : ∀ t (_ : Bool), ∀ y ∈ (S.line t).holes,
      IsUnit (S.spec t (S.Q t).aux - y) := fun t _ y hy => by
    rw [S.aux_eq t]
    exact (S.line t).clear y hy
  let P : S.Paths :=
    { J := fun _ => Bool
      aux := fun t _ => S.spec t (S.Q t).aux
      aux_clear := aux_clear
      A := fun t => Bool × Fin (Fintype.card (S.frames t).I)
      target := fun _ a => a.1
      param := fun _ => c
      paths := fun t =>
        { γ := fun u a => γ t a.1 u a.2
          cont := fun u a => hcont t a.1 u a.2
          source := fun u a => hsrc t a.1 u a.2
          finish := fun u a => (hfin t a.1 u a.2).trans (haux t u)
          mem := fun u a s => by
            rw [LineData.line, Set.mem_ofPred_eq]
            exact fun q => (hU t u _).mp (hmem t a.1 u a.2 s) q.1 q.2 } }
  let A : (S.complete P).Actual :=
    { two := fun t => S.two_holes t hB.some (hlarge t)
      work := r / 2
      radius := r
      work_pos := by positivity
      work_lt := by linarith
      radius_lt := hr1
      param_eq := fun _ => hc
      smooth := fun t u w hw hwr => by
        rw [LineData.line, Set.mem_ofPred_eq]
        exact fun q => hr t u w hw hwr q.1 q.2
      P := fun t _ => L t
      gen := gen
      lines := fun t _ u => by
        ext z
        rw [SetLike.mem_coe]
        refine (hU t u z).trans ?_
        rw [LineData.line, Set.mem_ofPred_eq]
        exact ⟨fun h q => h q.1 q.2, fun h q hq => h ⟨q, hq⟩⟩
      aux_eq := fun t _ u => haux t u
      spans := fun t j => (hgs t j).1
      y₀ := fun t _ => y₀ t
      marked := fun t _ u => hy₀ t u
      name := fun t a => name t a.1 hB.some a.2
      slot := fun _ j _ k => (j, k)
      slot_target := fun _ _ _ _ => rfl
      generates := fun t j u => by
        have := (hgs t j).2
        have hn : name t j hB.some = name t j u := funext fun _ => Subsingleton.elim _ _
        have hf := hfi t j u
        rw [← hn] at hf
        exact hf }
  refine ⟨P, A, fun t _ => SeedEstimates.GeneratingLine.placed (pl t), diag,
    fun _ => id, fun _ => Function.surjective_id, fun _ _ => rfl, fun t _ q => ⟨?_, ?_⟩,
    fun _ _ _ _ => rfl, fun x j => ?_⟩
  · exact (congrArg Sol.toRingHom ((S.C₀ t).ptBase (π t q.1.1) q.1.2
      (fun i hi => ((pl t).mem _ _).mp q.2 ⟨i, hi⟩))).trans (hπ t q.1.1)
  · exact (S.C₀ t).ptW (π t q.1.1) q.1.2 (fun i hi => ((pl t).mem _ _).mp q.2 ⟨i, hi⟩)
  · change gen (S.kind x) j ≍ (diag x j).bell j
    rw [hgen x]
    exact (hbx x j).1

end SeedBase

end
end SectionConjecture.LogBound.TorusSelection.Coverage

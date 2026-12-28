import SectionConjecture.LogBound.TorusSelection.SeedPaths
import SectionConjecture.LogBound.TorusSelection.SeedRadius
import SectionConjecture.LogBound.MarkedCharts.DiscretePlacement
import SectionConjecture.LogBound.SeedEstimates.PairedPlacement
import SectionConjecture.LogBound.SeedEstimates.RequestAntipodal
import SectionConjecture.LogBound.SeedEstimates.RequestedLeaves
import SectionConjecture.LogBound.SeedEstimates.LivePlan
import SectionConjecture.LogBound.SeedEstimates.PairedBells
import SectionConjecture.LogBound.GeneratingLine.Projections
import SectionConjecture.LogBound.GeneratingLine.GeneratingModel

/-!
# The joint geometric source of the seed data

Doubt 13 (#3672), source of the seed data of the prefix. Trmark 153–209, [M] 4880–4888,
6262–6275 and 7140–7181; #3672 comments 8133359563 and 8135672668.

Start with a fixed admissible live plan and its actual requests (`Ordinary.requests`). Its
occurrences are `Σ c, (q c).Slot`, and the occurrence `(c, j)` asks for the paired detector
`r = (q c).ask j`. The generating line of `r` lives on the boundary pair `r.Y.B` with the
period variation `r.Y.V` (not a new system, and not `r.X.X.V`). Its system is
`GeneratingLine.Diagonal.system r.Y.V f g` for two passes into `r.Y.B.U`, indexed by
`r.n.α × r.n.α`. The finite algebraic tests, the localization, the centre `B` with its separated
coordinate and full fibre, and the seed data `S : SeedSpread B σ` are chosen together, after
the requests and before any reading. Each seed carries one system; repeated occurrences of a
seed carry the same one. The seed data include the original cages, their frames and the base
maps `ψ` with `const` (`SeedSpread.systems`, as in `SeedSystems`), which are chosen here.

`ordinary_seed_source` states this in one existence, so that no later choice changes the
line, the lifts, the frames, the paths or the occurrences: the centre; the seeds; the
conditional input `A : SeedSpread.Actual` (the auxiliary paths with (R4)); the identification
`occ` of the occurrences; at each occurrence the projections of its ordered line on the seed
it reads, with left and right passes, the literal equality of systems and the normalizations
used by `OrderedArms` (`SeedBase.Carrying`, data); a central desk evaluation `δ` over the
given one `δ₀`; markings `mk` with diagonals `diag` and desk marks `m` (data); and, on these
same data:
* `SeedSpread.Marked`: both directions of the one auxiliary section `S.spec (S.Q t).aux`, the
  markings over the actual base evaluation with the line coordinate and one chosen start, and
  the named sections of `A` equal to `GeneratingLine.Diagonal.bell`;
* `SeedBase.Central`: in the formal horizontal variable, the left base of each occurrence is
  the ray of its request and the right base its constant arm, after `δ` (so `r.active` and
  `r.idle` are the face transports at every specialization of `δ`);
* `SeedBase.DeskMarked`: the marks `m u` lie over the desk evaluations, and on every return
  `(m u, m v, φ)` the face points of `r.mark` at both ends are those of the left and right
  bases (these follow from `Central` by constant coefficients; they do not identify integral
  frames).

The desk evaluation `δ₀ : Ed.1.A →+* K₁` over a finite extension `K₁` of the function field
`K` of the base is an input (an arbitrary live plan and unrelated `U`, `σ` do not determine
it; `SharedPlan` does not produce it), together with an embedding `e : K₁ →+* ℂ` extending
`σ` on the constants of the base and sending `δ₀` to the anchor of the final desk (`Desk.eq`,
cf. `Centre.generic_constants`). This fixes the actual pointed generic desk, and the statement
is conditional on it. The face good open follows on a desk point through `r.f` and `r.w.j`; for
the finitely many further tests `ts` (nonzero under `δ₀`, not inverted in `Ed.1.A`) the spread
keeps `δ h` a unit, as in `Setup.marking_spread`.
The extension `K₁` is needed: the first detectors are finite étale over the level cover (trmark
95–100 and 155–156, `joint_sector_tests`), and the final desk refines them by principal opens
in the same field, so it is read over a finite extension of `K` and no descent to `K` is
claimed. The centre stays over `K`, with `L` over `K₁`; the full fibre has `finrank K L` points.

The comparison `Central` is exact in the formal variable of the line. The base maps `ψ` are
chosen here for this: they send the left face coordinates to the lift of the coordinates of
the ray (`Detector.Ray.along`), not to those of another parameter of the line.

## Not included

* The comparison of the actual projected paths at positive cusp parameter with the marks
  (`OrderedArms.ordered_caps_all`), and of the marks `mk t j` at the start with the integral
  frames; separate, on the fixed data.
* The generic comparison and the realization; no proof from an arbitrary live plan is claimed.
* The comparison of the seed's frames with the moving line on the punctured total space
  (through `Q.B`).
* The systems, maps, residue lattices and output quotients at `σ = 0` (trmark 194–196).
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

variable (S : SeedBase B σ)

/-- The integral system of a seed, with its index type and instances. -/
def systemOf (t : S.Seed) :
    Σ I : Type, Σ' (_ : Fintype I) (_ : DecidableEq I), ArithmeticSystem 2 (S.C₀ t).W I :=
  ⟨(S.frames t).I, inferInstance, inferInstance, (S.frames t).system⟩

variable [Tangent.Current] {Kd : IntermediateField ℚ ℂ} {Pd : Desk Kd → Prop}
  {d Ed : Subtype Pd} {Nd : Ordinary.Generators d} {Bt : Ordinary.Tests Nd}

/-- **The seed carries the paired system of a request**, kept as data: the projections of
the ordered generating line on the original cage of the seed (`proj`, with its formula and its
face coordinates), whose left and right passes go into the boundary chart of the request; the
system of the seed is `GeneratingLine.Diagonal.system` of `r.Y.V` on these two passes, indexed
by `r.n.α × r.n.α` by definition (`sys`). -/
structure Carrying (t : S.Seed) (r : Ordinary.PairRequest Bt Ed) where
  /-- The field of the formula. -/
  F : IntermediateField ℚ ℂ
  hF : F ≤ (S.J₀ t).E
  c : Option r.Y.ι ⊕ Option r.Y.ι → F
  v : Option r.Y.ι ⊕ Option r.Y.ι → F
  /-- The formula of the ordered line. -/
  formula : SeedEstimates.GeneratingLine.Formula c v
  /-- The face coordinates on the base of the seed. -/
  b : Option r.Y.ι ⊕ Option r.Y.ι → (S.J₀ t).A
  /-- The two projections: left `f`, right `g`, and their bases on the face. -/
  proj : SeedEstimates.GeneratingLine.Projections r.Y.B (S.C₀ t) formula b hF
  sys : S.systemOf t = ⟨r.n.α × r.n.α, inferInstance, inferInstance,
    SeedEstimates.GeneratingLine.Diagonal.system r.Y.V proj.left proj.right⟩
  /-- The normal coordinates of both sides vanish on the base (`OrderedPair.first/second`). -/
  first : b (.inl none) = 0
  second : b (.inr none) = 0
  /-- The cusp of the original cage is at zero. -/
  cusp : (S.C₀ t).cusp
  /-- The lifted cusp is `0`. -/
  lifted_zero : S.lifted t = 0
  /-- The auxiliary section of the original cage is `1` (`OrderedPair.aux`), hence also that
  of the moving line (`Carrying.aux_one`). -/
  cage_aux : (S.C₀ t).aux = 1
  /-- The velocity of the formula: `1` in the normal direction and `0` on the face, on both
  sides. -/
  vl : v (.inl none) = 1
  vr : v (.inr none) = 1
  sl : ∀ i, v (.inl (some i)) = 0
  sr : ∀ i, v (.inr (some i)) = 0

/-- The first pass of a carrier (the system). -/
abbrev Carrying.left {t : S.Seed} {r : Ordinary.PairRequest Bt Ed} (C : S.Carrying t r) :
    Pass (S.C₀ t).W r.Y.B.U :=
  C.proj.left

/-- The second pass of a carrier (the dual system). -/
abbrev Carrying.right {t : S.Seed} {r : Ordinary.PairRequest Bt Ed} (C : S.Carrying t r) :
    Pass (S.C₀ t).W r.Y.B.U :=
  C.proj.right

/-- The auxiliary section of the moving line of a carrier is `1`. -/
theorem Carrying.aux_one {t : S.Seed} {r : Ordinary.PairRequest Bt Ed} (C : S.Carrying t r) :
    (S.Q t).aux = 1 := by
  rw [← S.line_eq t, PuncturedLineData.map_aux, C.cage_aux, map_one]

/-- **The central comparison with the requests** in the formal horizontal variable, for the
central desk evaluation `δ`. The lift rings are expanded along `S.lift` at `S.spec` (`ι`), and
on the face the left base of each occurrence is the ray of its request, the right base its
constant arm, after restricting `δ` along the refinement chain. -/
def Central (req : S.Λ → Ordinary.PairRequest Bt Ed)
    (carr : ∀ x, S.Carrying (S.kind x) (req x)) (δ : Ed.1.A →+* B.ring) : Prop :=
  ∃ ι : ∀ t, S.T t →+* PowerSeries B.ring,
    (∀ t, PowerSeries.constantCoeff.comp (ι t) = S.spec t) ∧
    (∀ t, (ι t).comp (S.lift t) = Polynomial.coeToPowerSeries.ringHom) ∧
    ∀ x,
      (ι (S.kind x)).comp ((S.ψ (S.kind x)).comp (carr x).proj.baseLeft.ψ) =
        (PowerSeries.map ((req x).chain.restrict δ)).comp (req x).ray.line ∧
      (ι (S.kind x)).comp ((S.ψ (S.kind x)).comp (carr x).proj.baseRight.ψ) =
        PowerSeries.C.comp (((req x).chain.restrict δ).comp ((req x).f.ψ.comp (req x).w.j.ψ))

/-- The face point of a mark of the request agrees with the image of the base point of the
seed at the fibre point `u` under a base map `h` to the face. -/
def FaceAt (t : S.Seed) (r : Ordinary.PairRequest Bt Ed) (u : B.Fibre) (m : r.Y.B.D.Mark)
    (h : Hom (S.J₀ t) r.Y.B.D) : Prop :=
  (r.Y.B.D.loc m).toRingHom = σ.comp (u.toRingHom.comp ((S.spec t).comp ((S.ψ t).comp h.ψ)))

/-- **The desk marks of the occurrences**, on fixed marks `m u` of the final desk over the
desk evaluations `σ ∘ u ∘ δ` of the fibre points. For every pair of fibre points and every
scalar automorphism `φ` relating these marks, the face points of the mark of each request on
the return `(m u, m v, φ)` are those of the left and of the right base of its carrier. -/
def DeskMarked (req : S.Λ → Ordinary.PairRequest Bt Ed)
    (carr : ∀ x, S.Carrying (S.kind x) (req x)) (δ : Ed.1.A →+* B.ring)
    (m : B.Fibre → (Ed.1 : Hall).Mark) : Prop :=
  (∀ u, (Ed.1 : Hall).eval (m u) = σ.comp (u.toRingHom.comp δ)) ∧
  ∀ (u v : B.Fibre) (φ : ℂ →+* ℂ)
    (hφ : φ.comp ((Ed.1 : Hall).eval (m u)) = (Ed.1 : Hall).eval (m v)) x,
    let p : EmbeddingReturn (Ed.1 : Hall) := ⟨m u, m v, φ, hφ⟩
    S.FaceAt (S.kind x) (req x) u ((req x).mark p).x (carr x).proj.baseLeft ∧
    S.FaceAt (S.kind x) (req x) u ((req x).mark p).x (carr x).proj.baseRight ∧
    S.FaceAt (S.kind x) (req x) v ((req x).mark p).y (carr x).proj.baseLeft ∧
    S.FaceAt (S.kind x) (req x) v ((req x).mark p).y (carr x).proj.baseRight

omit [Tangent.Current] in
/-- Restricting along a refinement chain commutes with a map applied afterwards. -/
private theorem restrict_comp {D₁ E₁ : Subtype Pd} (l : Ordinary.RefinementChain D₁ E₁)
    {A A' : Type} [CommRing A] [CommRing A'] (g : A →+* A') (ψ : E₁.1.A →+* A) :
    l.restrict (g.comp ψ) = g.comp (l.restrict ψ) := by
  induction l with
  | nil => rfl
  | @step D E F i r ih =>
    exact congrArg (fun χ => χ.comp (Desk.arrow (show D.1 ≤ E.1 from i)).ψ) (ih ψ)

omit [Tangent.Current] in
/-- The first mark of a return pulled back along a refinement chain lies over the restricted
evaluation (cf. `RefinementChain.back_apply` for the second mark). -/
private theorem eval_back_x {D₁ E₁ : Subtype Pd} (l : Ordinary.RefinementChain D₁ E₁)
    (p : EmbeddingReturn E₁.1) :
    (D₁.1 : Hall).eval (l.back p).x = l.restrict ((E₁.1 : Hall).eval p.x) := by
  induction l with
  | nil => rfl
  | @step D E F i r ih =>
    exact (Pass.eval_lift _ (r.back p).x).trans
      (congrArg (fun χ => χ.comp (Desk.arrow (show D.1 ≤ E.1 from i)).ψ) (ih p))

omit [Tangent.Current] in
/-- The second mark of a return pulled back along a refinement chain. -/
private theorem eval_back_y {D₁ E₁ : Subtype Pd} (l : Ordinary.RefinementChain D₁ E₁)
    (p : EmbeddingReturn E₁.1) :
    (D₁.1 : Hall).eval (l.back p).y = l.restrict ((E₁.1 : Hall).eval p.y) := by
  induction l with
  | nil => rfl
  | @step D E F i r ih =>
    exact (Pass.eval_lift _ (r.back p).y).trans
      (congrArg (fun χ => χ.comp (Desk.arrow (show D.1 ≤ E.1 from i)).ψ) (ih p))

omit [Tangent.Current] in
/-- An element of `K` that is the image of a constant of a hall is the image of a scalar, since
the constants are algebraic and `k` is algebraically closed. -/
private theorem exists_scalar [IsAlgClosed k] [CharZero k] {K₁ : Type} [Field K₁] (ι : k →+* K₁)
    (H : Hall) (φ : H.A →+* K₁) (c : H.E) : ∃ a : k, ι a = φ (algebraMap H.E H.A c) := by
  let := ι.toAlgebra
  have : CharZero K₁ := charZero_of_injective_algebraMap (algebraMap k K₁).injective
  obtain ⟨q, hq, hq0⟩ := IsIntegral.of_finite ℚ c
  have hx : IsIntegral k (φ (algebraMap H.E H.A c)) := by
    refine ⟨q.map (algebraMap ℚ k), hq.map _, ?_⟩
    have h : (q.map (algebraMap ℚ k)).eval₂ (algebraMap k K₁) (φ (algebraMap H.E H.A c)) =
        (φ.comp (algebraMap H.E H.A)) (q.eval₂ (algebraMap ℚ H.E) c) := by
      rw [Polynomial.eval₂_map, Polynomial.hom_eval₂]
      exact congrArg₂ (fun g x => q.eval₂ g x) (RingHom.ext_rat _ _) rfl
    rw [h, hq0, map_zero]
  obtain ⟨a, ha⟩ := minpoly.mem_range_of_degree_eq_one k _
    (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hx))
  exact ⟨a, ha⟩

/-- **The desk marks from the central comparison**. On the same seed data,
carriers and central desk evaluation `δ`, over a desk evaluation `δ₀` in an intermediate field
`K₁` that the embedding `e` sends to the anchor of the final desk, with `e` extending `σ` on the
constants: there are desk
marks `m` with `SeedBase.DeskMarked`. The marks lie over `σ ∘ u ∘ δ`, a point of the desk since
the constants of the desk are algebraic and `k` is algebraically closed; the face identities
follow from `Central` by constant coefficients (`Detector.Ray.init`). -/
theorem exists_deskMarked [IsAlgClosed k] {K₁ : Type} [Field K₁] [Algebra K K₁]
    [Algebra K₁ L'] [IsScalarTower K K₁ L'] (req : S.Λ → Ordinary.PairRequest Bt Ed)
    (carr : ∀ x, S.Carrying (S.kind x) (req x)) (δ : Ed.1.A →+* B.ring)
    (δ₀ : Ed.1.A →+* K₁) (e : K₁ →+* ℂ)
    (he : e.comp ((algebraMap K K₁).comp ((algebraMap (MvPolynomial (Fin f.π.a) U.C.R) K).comp
      (algebraMap k (MvPolynomial (Fin f.π.a) U.C.R)))) = σ)
    (hδ₀ : e.comp δ₀ = (Ed.1 : Hall).a.toRingHom)
    (hδ : B.M.e.comp δ = (algebraMap K₁ L').comp δ₀) (hc : S.Central req carr δ) :
    ∃ m : B.Fibre → (Ed.1 : Hall).Mark, S.DeskMarked req carr δ m := by
  have : CharZero k := (algebraMap k (PadicAlgCl p)).charZero
  -- The points: `σ ∘ u ∘ δ` is the identity on the constants of the desk.
  have hpt (u : B.Fibre) : ∃ P : (Ed.1 : Hall).Pt, P.toRingHom = σ.comp (u.toRingHom.comp δ) := by
    refine ⟨⟨σ.comp (u.toRingHom.comp δ), fun c => ?_⟩, rfl⟩
    obtain ⟨a, ha⟩ := exists_scalar ((algebraMap K K₁).comp
      ((algebraMap (MvPolynomial (Fin f.π.a) U.C.R) K).comp
        (algebraMap k (MvPolynomial (Fin f.π.a) U.C.R)))) (Ed.1 : Hall) δ₀ c
    have h₁ : δ (algebraMap (Ed.1 : Hall).E (Ed.1 : Hall).A c) =
        algebraMap (Localization.Away (U.h * B.M.b)) B.ring (algebraMap k _ a) := by
      apply B.M.injective
      refine (RingHom.congr_fun hδ _).trans ?_
      rw [RingHom.comp_apply, ← ha, IsScalarTower.algebraMap_apply k
        (MvPolynomial (Fin f.π.a) U.C.R) (Localization.Away (U.h * B.M.b)), B.M.base,
        RingHom.comp_apply, RingHom.comp_apply, ← IsScalarTower.algebraMap_apply K K₁ L']
    have h₃ : u.toRingHom (algebraMap (Localization.Away (U.h * B.M.b)) B.ring
        (algebraMap k _ a)) = a :=
      (u.commutes' (algebraMap k (Localization.Away B.chart.h) a)).trans
        (B.chart.centre.commutes a)
    change σ (u.toRingHom (δ (algebraMap _ _ c))) = algebraMap (Ed.1 : Hall).E ℂ c
    rw [h₁, h₃, ← RingHom.congr_fun he a, RingHom.comp_apply, ha, ← RingHom.comp_apply e δ₀, hδ₀]
    exact (Ed.1 : Hall).a.commutes' c
  choose P hP using hpt
  choose m hm using fun u => (Ed.1 : Hall).surjective (P u)
  have heval (u : B.Fibre) : (Ed.1 : Hall).eval (m u) = σ.comp (u.toRingHom.comp δ) := by
    rw [← hP u, ← hm u]
    rfl
  -- The face identities: constant coefficients of the central comparison.
  obtain ⟨ι, hι, -, hcx⟩ := hc
  have hconst (x : S.Λ) (h : Hom (S.J₀ (S.kind x)) (req x).Y.B.D) (s : PowerSeries B.ring)
      (a : (req x).Y.B.D.A) (hs : ι (S.kind x) (S.ψ (S.kind x) (h.ψ a)) = s)
      (h0 : PowerSeries.constantCoeff s =
        (req x).chain.restrict δ ((req x).f.ψ ((req x).w.j.ψ a))) :
      S.spec (S.kind x) (S.ψ (S.kind x) (h.ψ a)) =
        (req x).chain.restrict δ ((req x).f.ψ ((req x).w.j.ψ a)) := by
    rw [← h0, ← hs]
    exact (RingHom.congr_fun (hι (S.kind x)) _).symm
  have hface (x : S.Λ) (w : B.Fibre) (s : (Ed.1 : Hall).Mark)
      (hs : (Ed.1 : Hall).eval s = σ.comp (w.toRingHom.comp δ))
      (h : Hom (S.J₀ (S.kind x)) (req x).Y.B.D)
      (hh : ∀ a, S.spec (S.kind x) (S.ψ (S.kind x) (h.ψ a)) =
        (req x).chain.restrict δ ((req x).f.ψ ((req x).w.j.ψ a)))
      (s' : (req x).Y.B.D.Mark)
      (hs' : (req x).Y.B.D.eval s' =
        ((req x).chain.restrict ((Ed.1 : Hall).eval s)).comp ((req x).f.ψ.comp (req x).w.j.ψ)) :
      S.FaceAt (S.kind x) (req x) w s' h := by
    change (req x).Y.B.D.eval s' = _
    rw [hs', hs, restrict_comp, restrict_comp]
    ext a
    simp only [RingHom.comp_apply, hh]
  have hleft (x : S.Λ) (a : (req x).Y.B.D.A) :
      S.spec (S.kind x) (S.ψ (S.kind x) ((carr x).proj.baseLeft.ψ a)) =
        (req x).chain.restrict δ ((req x).f.ψ ((req x).w.j.ψ a)) := by
    refine hconst x _ _ a (RingHom.congr_fun (hcx x).1 a) ?_
    rw [RingHom.comp_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, ← RingHom.comp_apply _ (req x).ray.line,
      (req x).ray.init]
    rfl
  have hright (x : S.Λ) (a : (req x).Y.B.D.A) :
      S.spec (S.kind x) (S.ψ (S.kind x) ((carr x).proj.baseRight.ψ a)) =
        (req x).chain.restrict δ ((req x).f.ψ ((req x).w.j.ψ a)) := by
    refine hconst x _ _ a (RingHom.congr_fun (hcx x).2 a) ?_
    rw [RingHom.comp_apply, PowerSeries.constantCoeff_C]
    rfl
  refine ⟨m, heval, fun u v φ hφ x => ?_⟩
  have hx : (req x).Y.B.D.eval ((req x).mark ⟨m u, m v, φ, hφ⟩).x =
      ((req x).chain.restrict ((Ed.1 : Hall).eval (m u))).comp
        ((req x).f.ψ.comp (req x).w.j.ψ) := by
    refine (Pass.eval_lift (req x).w.j _).trans ?_
    refine (congrArg (fun χ => χ.comp (req x).w.j.ψ)
      (Pass.eval_lift (req x).f ((req x).chain.back ⟨m u, m v, φ, hφ⟩).x)).trans ?_
    rw [eval_back_x]
    rfl
  have hy : (req x).Y.B.D.eval ((req x).mark ⟨m u, m v, φ, hφ⟩).y =
      ((req x).chain.restrict ((Ed.1 : Hall).eval (m v))).comp
        ((req x).f.ψ.comp (req x).w.j.ψ) := by
    refine (Pass.eval_lift (req x).w.j _).trans ?_
    refine (congrArg (fun χ => χ.comp (req x).w.j.ψ)
      (Pass.eval_lift (req x).f ((req x).chain.back ⟨m u, m v, φ, hφ⟩).y)).trans ?_
    rw [eval_back_y]
    rfl
  exact ⟨hface x u _ (heval u) _ (hleft x) _ hx, hface x u _ (heval u) _ (hright x) _ hx,
    hface x v _ (heval v) _ (hleft x) _ hy, hface x v _ (heval v) _ (hright x) _ hy⟩

/-- **The interface between the algebraic core and the paths** (oai-miner, #4501): on the same
passes, the generating model holds everywhere (`GeneratingLine.Projections.Everywhere` of the
period variation of the request, as returned by `GeneratingLine.detector_model` and kept
through the joint shrink); the original cages have at least two holes; and every fibre point
gives a point of the original hall through `σ ∘ u ∘ S.spec ∘ S.ψ`. -/
def Geo (req : S.Λ → Ordinary.PairRequest Bt Ed)
    (carr : ∀ x, S.Carrying (S.kind x) (req x)) : Prop :=
  (∀ x, (carr x).proj.Everywhere (req x).Y.V.toArithmeticSystem) ∧
  (∀ t, (S.C₀ t).large) ∧
  ∀ t (u : B.Fibre), ∃ P : (S.J₀ t).Pt,
    P.toRingHom = σ.comp (u.toRingHom.comp ((S.spec t).comp (S.ψ t)))

end SeedBase

namespace SeedSpread

variable (S : SeedSpread B σ)
variable [Tangent.Current] {Kd : IntermediateField ℚ ℂ} {Pd : Desk Kd → Prop}
  {d Ed : Subtype Pd} {Nd : Ordinary.Generators d} {Bt : Ordinary.Tests Nd}

section Marked

variable [TopologicalSpace B.Fibre]

/-- **The marking of the seeds**, on given markings `mk` (one for each seed and auxiliary
section) and diagonals `diag` (one for each occurrence), kept as data for the separate
comparison of the marks. Both directions occur at every seed (`dir` onto), and the auxiliary
sections of the seed are its one auxiliary section `S.spec (S.Q t).aux`, in the two directions.
The markings lie over the actual base evaluation `σ ∘ x ∘ S.spec ∘ S.ψ`, with the line
coordinate, and have one chosen start: the marks of the points `A.y₀` over the moving base
point agree for all directions, so that there is one starting lift for each seed and base lift,
for both directions and for all occurrences reading the seed. The named sections of `A` are
`GeneratingLine.Diagonal.bell` of the diagonal of each occurrence, in the direction of the
section. -/
def Marked (A : S.Actual) (req : S.Λ → Ordinary.PairRequest Bt Ed)
    (carr : ∀ x, S.Carrying (S.kind x) (req x))
    (mk : ∀ t j, LegendreBlock.Marking (A.P t j) (S.C₀ t).W)
    (diag : ∀ x j, SeedEstimates.GeneratingLine.Diagonal (mk (S.kind x) j) (req x).Y.V
      (carr x).left (carr x).right) : Prop :=
  ∃ dir : ∀ t, S.J t → Bool, (∀ t, Function.Surjective (dir t)) ∧
    (∀ t j, S.aux t j = S.spec t (S.Q t).aux) ∧
    (∀ t j (q : (A.P t j).dom),
      ((mk t j).base q).toRingHom.comp (S.C₀ t).baseHom.ψ =
        σ.comp (q.1.1.toRingHom.comp ((S.spec t).comp (S.ψ t))) ∧
      (mk t j).base q (S.C₀ t).w = q.1.2) ∧
    (∀ t j j' u, (mk t j).mark (A.y₀ t j u) = (mk t j').mark (A.y₀ t j' u)) ∧
    ∀ x j, A.gen (S.kind x) j ≍ (diag x j).bell (dir (S.kind x) j)

end Marked

end SeedSpread

namespace SeedBase

variable [Tangent.Current] {Kd : IntermediateField ℚ ℂ} {Pd : Desk Kd → Prop}
  {d Ed : Subtype Pd} {Nd : Ordinary.Generators d} {Bt : Ordinary.Tests Nd}

/-- **The paths, the auxiliary sections and the markings** (the analytic part).
On path-free seed data with one seed per occurrence and the interface `SeedBase.Geo`, there are
paths (with the working parameters, the full slots and (R4) on them), the auxiliary paths `A`,
markings and diagonals with `SeedSpread.Marked`, on the same carriers.

For each seed the cover of its punctured lines is that of one placement of its original cage
over the discrete fibre (`HallFrames.Placement.exists_of_discrete`), the same in both
directions, with one marked point over the moving base point at each lift. The markings are
`GeneratingLine.placed`, the diagonals `GeneratingLine.diagonal_of_section`, and the sections
their bells, which span by `Projections.Everywhere`. The working radius is common to all seeds
(`SeedBase.exists_radius`), and `Centre.exists_spanning_paths` gives the paths with (R4) for
each direction, indexed by `Bool × Fin (card I)`. -/
theorem exists_marked (S : SeedBase B σ) (req : S.Λ → Ordinary.PairRequest Bt Ed)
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
  choose L hL using fun t => HallFrames.Placement.exists_of_discrete (S.C₀ t) (π t)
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

variable [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k] [CharZero K]
  [IsFractionRing (MvPolynomial (Fin f.π.a) U.C.R) K]
  [Tangent.Current] {Kd : IntermediateField ℚ ℂ} {Pd : Desk Kd → Prop}
  {d Ed : Subtype Pd} {Nd : Ordinary.Generators d} {Bt : Ordinary.Tests Nd}

/-- **The algebraic core** (needs proof). Trmark 153–209, [M] 4880–4888 and 6262–6275,
#3672 comments 8135672668 and 8137661457. For a fixed admissible live plan with its actual
requests `q`, and a desk evaluation `δ₀` over a finite extension `K₁` of `K`: a finite extension
`L` of `K` containing `K₁`, a centre `B` over it with nonempty and full fibre and the separated
coordinate `i`, path-free seed data `S : SeedBase B σ` with one seed per
occurrence and the occurrences identified with those of the requests (`occ`), the carriers
`carr` (projections of the ordered line, literal equality of systems, normalizations), a central
desk evaluation `δ` over `δ₀` keeping the tests `ts` units, `SeedBase.Central`, and the
interface `SeedBase.Geo` for the paths (`SeedBase.exists_marked`). -/
theorem ordinary_seed_algebraic (a : U.At 0)
    (one : ∀ j, evaluate a.χ (U.t.values 0) (U.z j) = 1)
    (i : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim))
    (s : Ordinary.LivePlan (Ordinary.admissible d Bt.selection) Ed)
    {K₁ : Type} [Field K₁] [Algebra K K₁] [FiniteDimensional K K₁]
    (δ₀ : Ed.1.A →+* K₁) (e : K₁ →+* ℂ)
    (he : e.comp ((algebraMap K K₁).comp ((algebraMap (MvPolynomial (Fin f.π.a) U.C.R) K).comp
      (algebraMap k (MvPolynomial (Fin f.π.a) U.C.R)))) = σ)
    (hδ₀ : e.comp δ₀ = (Ed.1 : Hall).a.toRingHom)
    (ts : Finset Ed.1.A) (hts : ∀ h ∈ ts, δ₀ h ≠ 0) :
    let q := Ordinary.requests.{0, 0} s.plan s.allowed
    ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (_ : Algebra K₁ L) (_ : IsScalarTower K K₁ L)
      (B : Centre U (2 * p) K L),
      Nonempty B.Fibre ∧ Nat.card B.Fibre = Module.finrank K L ∧
      IsUnit ((B.chart.y i).val - 1) ∧
      ∃ (S : SeedBase B σ) (occ : S.Λ ≃ Σ c, (q c).Slot),
        let req := fun x => (q (occ x).1).ask (occ x).2
        ∃ (carr : ∀ x, S.Carrying (S.kind x) (req x)) (δ : Ed.1.A →+* B.ring),
          Function.Bijective S.kind ∧
          B.M.e.comp δ = (algebraMap K₁ L).comp δ₀ ∧ (∀ h ∈ ts, IsUnit (δ h)) ∧
          S.Central req carr δ ∧ S.Geo req carr := by
  sorry

/-- **The seed data without the desk marks**: everything in `ordinary_seed_source` except the
desk marks `m` and `SeedBase.DeskMarked` (which follow from `SeedBase.Central`,
`SeedBase.exists_deskMarked`): the centre, the seed data `S` with the auxiliary paths `A`, the
occurrences, the carriers, `δ`, the markings with `SeedSpread.Marked`, and `SeedBase.Central`.
From `ordinary_seed_algebraic` and `SeedBase.exists_marked`. -/
theorem ordinary_seed_core (a : U.At 0)
    (one : ∀ j, evaluate a.χ (U.t.values 0) (U.z j) = 1)
    (i : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim))
    (s : Ordinary.LivePlan (Ordinary.admissible d Bt.selection) Ed)
    {K₁ : Type} [Field K₁] [Algebra K K₁] [FiniteDimensional K K₁]
    (δ₀ : Ed.1.A →+* K₁) (e : K₁ →+* ℂ)
    (he : e.comp ((algebraMap K K₁).comp ((algebraMap (MvPolynomial (Fin f.π.a) U.C.R) K).comp
      (algebraMap k (MvPolynomial (Fin f.π.a) U.C.R)))) = σ)
    (hδ₀ : e.comp δ₀ = (Ed.1 : Hall).a.toRingHom)
    (ts : Finset Ed.1.A) (hts : ∀ h ∈ ts, δ₀ h ≠ 0) :
    let q := Ordinary.requests.{0, 0} s.plan s.allowed
    ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (_ : Algebra K₁ L) (_ : IsScalarTower K K₁ L)
      (B : Centre U (2 * p) K L),
      Nonempty B.Fibre ∧ Nat.card B.Fibre = Module.finrank K L ∧
      IsUnit ((B.chart.y i).val - 1) ∧
      ∃ S : SeedSpread B σ, letI : TopologicalSpace B.Fibre := ⊥;
        ∃ (A : S.Actual) (occ : S.Λ ≃ Σ c, (q c).Slot),
          let req := fun x => (q (occ x).1).ask (occ x).2
          ∃ (carr : ∀ x, S.Carrying (S.kind x) (req x)) (δ : Ed.1.A →+* B.ring)
            (mk : ∀ t j, LegendreBlock.Marking (A.P t j) (S.C₀ t).W)
            (diag : ∀ x j, SeedEstimates.GeneratingLine.Diagonal (mk (S.kind x) j) (req x).Y.V
              (carr x).left (carr x).right),
            B.M.e.comp δ = (algebraMap K₁ L).comp δ₀ ∧ (∀ h ∈ ts, IsUnit (δ h)) ∧
            S.Marked A req carr mk diag ∧ S.Central req carr δ := by
  intro q
  obtain ⟨L, iL, iKL, iK₁L, iT, B, hB, hcard, hi, S, occ, carr, δ, hbij, hδ, hts', hC, hG⟩ :=
    ordinary_seed_algebraic a one i s δ₀ e he hδ₀ ts hts
  obtain ⟨P, A, mk, diag, hM⟩ := S.exists_marked _ carr hG hB hbij
  exact ⟨L, iL, iKL, iK₁L, iT, B, hB, hcard, hi, S.complete P, A, occ, carr, δ, mk, diag,
    hδ, hts', hM, hC⟩

/-- **The joint geometric source of the seed data**, from `ordinary_seed_core` and
`SeedBase.exists_deskMarked`.
Trmark 153–209, [M] 4880–4888 and 6262–6275, #3672 comment 8135672668. For a fixed admissible
live plan with its actual requests `q`, and a desk evaluation `δ₀` over a finite
extension `K₁` of `K`, there are a finite extension `L` of `K` containing `K₁`, a centre `B`
over it with nonempty and full fibre and the separated coordinate `i`, and seed data
`S : SeedSpread B σ` with the auxiliary paths `A : SeedSpread.Actual`, whose occurrences are
those of the requests, each seed carrying the paired system of every request that reads it
(`carr`), with a central desk evaluation `δ` over `δ₀` keeping the tests `ts` units, and, on
the same data, the marking with one start for each seed (`SeedSpread.Marked`), the central
comparison with the rays and constant arms of the requests
(`SeedBase.Central`) and the desk marks (`SeedBase.DeskMarked`). -/
theorem ordinary_seed_source (a : U.At 0)
    (one : ∀ j, evaluate a.χ (U.t.values 0) (U.z j) = 1)
    (i : Fin (f.π.a + (model (Projection.Geometry.target f.π.toProjector)).dim))
    (s : Ordinary.LivePlan (Ordinary.admissible d Bt.selection) Ed)
    {K₁ : Type} [Field K₁] [Algebra K K₁] [FiniteDimensional K K₁]
    (δ₀ : Ed.1.A →+* K₁) (e : K₁ →+* ℂ)
    (he : e.comp ((algebraMap K K₁).comp ((algebraMap (MvPolynomial (Fin f.π.a) U.C.R) K).comp
      (algebraMap k (MvPolynomial (Fin f.π.a) U.C.R)))) = σ)
    (hδ₀ : e.comp δ₀ = (Ed.1 : Hall).a.toRingHom)
    (ts : Finset Ed.1.A) (hts : ∀ h ∈ ts, δ₀ h ≠ 0) :
    let q := Ordinary.requests.{0, 0} s.plan s.allowed
    ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (_ : Algebra K₁ L) (_ : IsScalarTower K K₁ L)
      (B : Centre U (2 * p) K L),
      Nonempty B.Fibre ∧ Nat.card B.Fibre = Module.finrank K L ∧
      IsUnit ((B.chart.y i).val - 1) ∧
      ∃ S : SeedSpread B σ, letI : TopologicalSpace B.Fibre := ⊥;
        ∃ (A : S.Actual) (occ : S.Λ ≃ Σ c, (q c).Slot),
          let req := fun x => (q (occ x).1).ask (occ x).2
          ∃ (carr : ∀ x, S.Carrying (S.kind x) (req x)) (δ : Ed.1.A →+* B.ring)
            (mk : ∀ t j, LegendreBlock.Marking (A.P t j) (S.C₀ t).W)
            (diag : ∀ x j, SeedEstimates.GeneratingLine.Diagonal (mk (S.kind x) j) (req x).Y.V
              (carr x).left (carr x).right)
            (m : B.Fibre → (Ed.1 : Hall).Mark),
            B.M.e.comp δ = (algebraMap K₁ L).comp δ₀ ∧ (∀ h ∈ ts, IsUnit (δ h)) ∧
            S.Marked A req carr mk diag ∧ S.Central req carr δ ∧ S.DeskMarked req carr δ m := by
  intro q
  obtain ⟨L, iL, iKL, iK₁L, iT, B, hB, hcard, hi, S, A, occ, carr, δ, mk, diag, hδ, hts', hM, hC⟩ :=
    ordinary_seed_core a one i s δ₀ e he hδ₀ ts hts
  obtain ⟨m, hm⟩ := S.exists_deskMarked _ carr δ δ₀ e he hδ₀ hδ hC
  exact ⟨L, iL, iKL, iK₁L, iT, B, hB, hcard, hi, S, A, occ, carr, δ, mk, diag, m,
    hδ, hts', hM, hC, hm⟩

end
end SectionConjecture.LogBound.TorusSelection.Coverage

import OAI.NumberTheory.Transcendence.IteratedPeriods.Kummer.Global.MarkedPairs
import SectionConjecture.LogBound.AbelianPanel.DivisionFibre
import SectionConjecture.LogBound.PlaneAnchor.ReturnPull

/-!
# Restricting to the two endpoints of a marked return

For trperiod, Lemma `lem:gen`, the path in the affine fibre has the
opposite direction to the route used for relative cohomology. Pull
the two sections back in their original order before reading the path.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open Cell SFT Betti

namespace SectionConjecture.LogBound.AbelianPanel.TwoMarks

open IteratedPeriods.Kummer.Global

private lemma relValue_pull_ends {D E X Y A : Type} [TopologicalSpace D] [TopologicalSpace E]
    [TopologicalSpace X] [TopologicalSpace Y] [AddCommGroup A]
    (u : C(D, X)) (v : C(E, Y)) (f : C(X, Y)) (g : C(D, E)) (w : f.comp u = v.comp g)
    {x y : D} {x' y' : E} (hx : g x = x') (hy : g y = y')
    (p : Path (u x) (u y)) (q : Path (v x') (v y')) (h : ∀ t, f (p t) = q t)
    (a : relCohom A v 1) :
    relValue u p ((relPull A u v f g w).H 1 a) = relValue v q a := by
  subst x' y'
  exact relValue_pull u v f g w p q h a

variable {S T : Scheme.{0}} {u : S ⟶ T} {X : SFT S} {Y : SFT T}
    {x : Option Unit → (SFT.base S ⟶ X)} {y : Option Unit → (SFT.base T ⟶ Y)}
    (c : SFT.Cart u X Y) (h : ∀ i, (SFT.Cart.base u).Comm c (x i) (y i))
    {s : S.pt ℂ} {t : T.pt ℂ} (hs : u.pt s = t)

/-- Reading a class on a two-section cone commutes with a cartesian change
of base. Only the pointwise image of the path is prescribed. -/
theorem read_along {R : Type} [CommRing R] (p : Route x s) (q : Route y t)
    (hp : ∀ i, c.an hs (p i) = q i) (a : (cell y).HB t R 1) :
    read x s R p ((along c h).pullB R 1 hs a) = read y t R q a := by
  obtain ⟨b, rfl⟩ := (bijective y t R).2 a
  let m := markCart u (Option Unit)
  have hm : m.Comm c (markMap x) (markMap y) := markMap_comm u c h
  have co : (along c h).Comm (Along.pairCart _ _ m c hm) (toMarks x) (toMarks y) :=
    Along.comm_coneMap _ _ _ _ (comm_diff m (fun j => markIn_comm u j)) (Along.comm_id _)
  have eh (j : Option Unit) : m.an hs (markPt s (Option Unit) j) =
      markPt t (Option Unit) j := by
    have e := DFunLike.congr_fun ((markIn_comm u j).an hs) (SFT.basePt s)
    rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply,
      Subsingleton.elim ((SFT.Cart.base u).an hs (SFT.basePt s)) (SFT.basePt t)] at e
    exact e
  rw [← co.pullB R 1 hs b, read_pull, read_pull, Along.pairB_pullB_cart, relPullH_apply]
  exact relValue_pull_ends _ _ _ _ _ (eh none) (eh (some ())) p q hp _

include h in
/-- A path in a cartesian fibre, with the original ordered endpoints. -/
theorem exists_route_along (p : Route x s) :
    ∃ q : Route y t, ∀ i, c.an hs (p i) = q i := by
  have ep (j : Option Unit) :
      (markMap y).an t (markPt t (Option Unit) j) =
        c.an hs ((markMap x).an s (markPt s (Option Unit) j)) := by
    have e := DFunLike.congr_fun ((h j).an hs) (SFT.basePt s)
    rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply,
      Subsingleton.elim ((SFT.Cart.base u).an hs (SFT.basePt s)) (SFT.basePt t)] at e
    simpa only [SFT.Hom.an_apply, markMap_pt] using e.symm
  exact ⟨(p.map (c.an hs).continuous).cast (ep none) (ep (some ())), fun _ => rfl⟩

end SectionConjecture.LogBound.AbelianPanel.TwoMarks

namespace SectionConjecture.LogBound.PlaneAnchor.Relative.IncidenceSpread

open PeriodBounds MarkedSystems GeometricFamilies Geo
open SectionConjecture.LogBound.AbelianPanel.TwoMarks

variable {H : Hall} {I : IncidenceSpread H} {o a B : Type}
  [Fintype o] [Fintype a] [Fintype B]
  {Y : I.Face o a B} {s : H.Mark} {U : AffinePart Y} {R : I.Return s (Y.view s)}

local notation "T" => SFT.base (Sp H.A)
local notation "pt₀" => Sp.pt (RingHom.id ℂ)
local notation "seat₀" => H.seat (H.loc s)

private lemma section_comm {A : Type} [CommRing A] {σ : A →+* ℂ}
    {V : SchFT A} {X : SchFT ℂ} (c : SFT.Cart (Sp.map σ) X V)
    (e : (Sp.map σ).pt pt₀ = Sp.pt σ)
    (x : SFT.base (Sp ℂ) ⟶ X) (y : SFT.base (Sp A) ⟶ V)
    (he : c.an e (x.an pt₀ (basePt _)) = y.an (Sp.pt σ) (basePt _)) :
    (SFT.Cart.base _).Comm c x y := by
  have h : c.hom.pt (x.hom.pt pt₀) = y.hom.pt (Sp.pt σ) := congrArg Subtype.val he
  have k := congrArg Scheme.pt.hom h
  simp only [Scheme.pt.hom_pt, Sp.hom_pt, Sp.map_id, Category.id_comp] at k
  exact k

private lemma lift_sections (L : R.Lift U) (y : Option Unit → (T ⟶ U.V))
    (x : Option Unit → (T ⟶ I.C)) (hx : ∀ j, y j ≫ U.j = x j)
    (h₀ : R.atCurve 0 = (x (some ())).an seat₀ (basePt _))
    (h₁ : R.atCurve 1 = (x none).an seat₀ (basePt _)) :
    ∀ j, (SFT.Cart.base _).Comm L.c (L.x j) (y j) := by
  have : IsOpenImmersion U.j.hom := U.opn
  have ep (t : unitInterval) : U.j.an seat₀ (L.c.an R.seat_eq (L.p.symm t)) = R.atCurve t := by
    rw [← L.path]
    exact L.liesOver t
  intro j
  apply section_comm L.c R.seat_eq
  apply (U.j.isOpenEmbedding_pt seat₀).injective
  change U.j.an seat₀ (L.c.an R.seat_eq ((L.x j).an pt₀ (basePt _))) =
    U.j.an seat₀ ((y j).an seat₀ (basePt _))
  have he : U.j.an seat₀ ((y j).an seat₀ (basePt _)) = (x j).an seat₀ (basePt _) := by
    rw [← hx j, SFT.comp_an, ContinuousMap.comp_apply]
  rw [he]
  cases j with
  | none =>
    have e := (ep 1).trans h₁
    rw [Path.target, SFT.Hom.an_apply (markMap L.x), markMap_pt] at e
    exact e
  | some a =>
    cases a
    have e := (ep 0).trans h₀
    rw [Path.source, SFT.Hom.an_apply (markMap L.x), markMap_pt] at e
    exact e

set_option maxHeartbeats 400000 in
/-- The affine lift reads the same relative class as the original
two sections selected by the incidence label. One map on the label
object works for all rational classes. -/
theorem Return.Lift.read_on_sections (L : R.Lift U) (y : Option Unit → (T ⟶ U.V))
    (x : Option Unit → (T ⟶ I.C)) (hx : ∀ j, y j ≫ U.j = x j)
    (label : single T ⟶ (((single I.O).plus (single I.A)).plus (single T)))
    (hy : label ≫ U.g = diff y) (sq : label ≫ I.cone = diff x ≫ 𝟙 _)
    (h₀ : R.atCurve 0 = (x (some ())).an seat₀ (basePt _))
    (h₁ : R.atCurve 1 = (x none).an seat₀ (basePt _)) :
    ∃ (p : Route x seat₀) (i : Along (single (SFT.base (Sp ℂ)))
      (((single I.O).plus (single I.A)).plus (single T)) (Sp.map (H.eval s)))
      (e : i.Comm (Along.singleCart L.c) (diff L.x) U.g),
      (∀ t, p.symm t = R.atCurve t) ∧
      ∀ a, reading (coneMap U.g I.cone (𝟙 _) (singleMap U.j) U.sq)
        (Along.cone _ _ _ _ e) L.p ℚ a =
        read x seat₀ ℚ p (pullB seat₀ ℚ 1 (coneMap (diff x) I.cone label (𝟙 _) sq) a) := by
  have h := lift_sections L y x hx h₀ h₁
  let i := (Along.singleCart (SFT.Cart.base (Sp.map (H.eval s)))).rcomp label
  have e : i.Comm (Along.singleCart L.c) (diff L.x) U.g := by
    unfold Along.Comm i
    rw [Along.rcomp_rcomp, hy]
    exact comm_diff L.c h
  obtain ⟨q, hq⟩ := exists_route_along L.c h R.seat_eq L.p
  refine ⟨mapRoute U.j hx q, i, e, ?_, ?_⟩
  · intro t
    change U.j.an seat₀ (q (unitInterval.symm t)) = _
    rw [← hq]
    change U.j.an seat₀ (L.c.an R.seat_eq (L.p.symm t)) = _
    rw [← L.path]
    exact L.liesOver t
  · intro a
    change (Cell.cone I.cone).HB seat₀ ℚ 1 at a
    let f := coneMap U.g I.cone (𝟙 _) (singleMap U.j) U.sq
    let g := coneMap (diff x) I.cone label (𝟙 _) sq
    have co : (Along.cone _ _ _ _ e).rcomp f =
        (along L.c h).rcomp (mapSections U.j hx ≫ g) := by
      unfold f g along mapSections
      simp only [coneMap_comp, Along.cone_rcomp, i, Along.rcomp_id,
        Category.comp_id, Category.id_comp]
    change read L.x pt₀ ℚ L.p ((Along.cone _ _ _ _ e).pullB ℚ 1 R.seat_eq
      (pullB seat₀ ℚ 1 f a)) = read x seat₀ ℚ _ (pullB seat₀ ℚ 1 g a)
    erw [← Along.pullB_rcomp ℚ 1 R.seat_eq _ f a, co, Along.pullB_rcomp,
      read_along L.c h R.seat_eq L.p q hq,
      Cell.pullS_comp_apply, read_mapSections]

end SectionConjecture.LogBound.PlaneAnchor.Relative.IncidenceSpread

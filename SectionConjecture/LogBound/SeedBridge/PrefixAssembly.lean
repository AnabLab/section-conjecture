import SectionConjecture.LogBound.SeedBridge.CalibratedPrefix
import SectionConjecture.LogBound.SeedBridge.PrefixPieceOne
import SectionConjecture.LogBound.SeedBridge.MarkedDisplays
import SectionConjecture.LogBound.PlaneAnchor.NodalRestriction
import SectionConjecture.LogBound.PlaneAnchor.PencilFamily
import SectionConjecture.LogBound.PlaneAnchor.FermatClosure
import SectionConjecture.LogBound.PlaneAnchor.PrefixPieceTwo
import SectionConjecture.LogBound.SeedBridge.SectorInputs

/-!
# The assembly of pieces I–V of the prefix input

For #3672 and #2920 (input `Prefix` of `Coverage.assemble`). Trperiod 1092–1157, trmark 95–119.
The pieces are put together in the order of #3672 (comment 8153950939):

* **IV and I** (`prefix_piece_one`): the chart `S` with the abelian data `P`, the plane
  configuration `S₂` with its `PlaneSpread.Source` `W` at the generic mark `s` (injective
  evaluation), and for every chart `J` over `S` at `s` inverting `r` the incidence spread, the
  abelian map, injectivity on `H¹` and the frames;
* **II, the denominator** (`PlaneSpread.Source.prefix_piece_two`, #5339): `a₂` with
  `a₂(s) ≠ 0`, before the chart;
* **II, first variation** (`nodal_restriction`): the pencil coefficient `b` and the denominator
  `r₁`; then `J` is the inlet of `r · r₁ · a₂` at `s` (`Pass.inlet_mark`), and the abelian data
  move to `J` by `AbelianPrefix.away`;
* **I** on `J` (`incidence_marked_span`) feeds `reduced_span` with the frames of the incidence
  spread and the framed panel of the moved abelian data;
* **II, the pencil** (`pencil_family`) on `J`, and **II, the degeneration**
  (`prefix_piece_two` on the restriction of `W` to `J` and the marking of piece I): the panel
  `Y` with the inclusion of the central panel `C₀`, the plane section of the pencil and its
  smoothing;
* **III** (`joint_level_anchor_of_smoothing`): the level cover, the level-four structures, the
  unit and the anchor of `Y`. With these, `sector_inputs_of_level` gives `SectorInputs`, all
  inputs of `marked_sector_displays` chosen before any order (`prefix_inputs`);
* **V** (`marked_sector_displays`, in `prefix_assembly`): the desk, its tests and the live
  plans; **VI** is `finite_desk_evaluation` inside `ordinary_seed_at_desk`, reached through
  `Coverage.prefix_desk`.

All of this happens on `J` with `H := S := J` and `p := Pass.id J.H` in
`marked_sector_displays`.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedBridge

open OAI.AlgebraicGeometry.ZilberPink Availability Period Nonstandard
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems
open AlgebraicGeometry Cell Module PlaneAnchor PlaneAnchor.Relative
open FlagGeneration FlagRealization Jacobi.PeriodGeneration KummerPanel
open FlagInterpolation GeometricDetection SeedEstimates.CircleSeed.GeometricTree Ordinary
open SeedCategory CategoryTheory AGp SAV GeometricFamilies
open PeriodFlags TorusCharts Vertical AbelianPanel


variable {k K : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
    {Gav : AbVar k} {n : ℕ} {V : Universal Gav n} {U : ScalarOpen V.family}
    [Field K] [CharZero K] [Algebra k K] [Algebra K ℂ] [Algebra k ℂ] [IsScalarTower k K ℂ]
    [Algebra (MvPolynomial (Fin n) U.C.R) K] [IsScalarTower k (MvPolynomial (Fin n) U.C.R) K]
    [Algebra.IsAlgebraic (MvPolynomial (Fin n) U.C.R) K]

local notation "h₀" => n + AGp.dim (model Gav)

set_option maxHeartbeats 400000 in
/-- **Piece I on a chart: the marking and the spanning maps** (trmark 95–119, trperiod
1092–1102). `reduced_span` for a labelled incidence spread `I` over `H` with its frames
(`IncidenceSpread.HasFrames`), an abelian map `j` sending `P` to the zero section and `Q` to `q`,
injective on `H¹`: a marking `M` of the reduced incidence cone with its central panel `C₀` (the
input `M` of `prefix_piece_two`; its row is the one of `IncidenceSpread.incidence`), a panel `R`
and, for every panel `Y` with an injective map from `C₀`, the spanning maps into the framed panel
of `F` and an injective map from the Tate panel into `Y`. -/
theorem incidence_marked_span {H : Hall} {G : AGp (Sp H.E)} {ι : Type} [Fintype ι]
    [DecidableEq ι] {q : G.pt (Sp.pt (algebraMap H.E H.A))}
    {a : Basis ι ℚ ((single G.alg).HB (base H) ℚ 1)} {d : Basis ι H.E ((single G.alg).HN 1)}
    (I : IncidenceSpread H) (fr : I.HasFrames) (F : Framed q a d) (ab : G.AbVar)
    (j : I.C ⟶ overHall G) (p₀ : I.P ≫ j = sectionOf G 0) (p₁ : I.Q ≫ j = sectionOf G q)
    (inj : Function.Injective (Betti.pullH ℚ (j.an (H.seat (H.loc H.zero))) 1)) :
    ∃ (M : I.Marked) (l : Type) (_ : Fintype l) (_ : DecidableEq l) (R : Panel 2 H l),
      ∀ {y : Type} [DecidableEq y] [Fintype y] (Y : Panel 2 H y) (inc : M.C₀.Map Y), inc.Mono →
        Nonempty (SpanMaps M.C₀ Y R F.P) ∧ ∃ u : (Panel.tate 2 H 0).Map Y, u.Mono := by
  classical
  have := GeometricPeriods.Tin.holds
  have := BettiExcision.assembled
  have := BettiMarkingLaws.holds
  have := MetricVelocity.Rules.holds
  have := Betti.TracePurity.assembled
  obtain ⟨-, -, -, row, -⟩ := I.incidence
  have := I.discreteO
  have := I.discreteA
  have := I.connectedC
  have row' : Cell.plus.inr ((Cell.single I.O).plus (Cell.single I.A))
      (Cell.single (SFT.base (Sp H.A))) ≫ I.cone = AbelianPanel.difference I.P I.Q := by
    rw [row, AbelianPanel.difference, singleZ_sub, singleZ_of, singleZ_of]
  obtain ⟨n₀, n₁, n₂, ⟨b₀⟩, ⟨D₀⟩, ⟨bb⟩, ⟨DD⟩, ⟨zz⟩, ⟨BB⟩⟩ := fr
  obtain ⟨mk, _, C₀, R, u₀, _, _, _, hm, sc, _, _, _, mu, _, _, _, _, _, _, _, _, span⟩ :=
    reduced_span F ab I.cone I.P I.Q row' j p₀ p₁ inj b₀ D₀ bb DD zz BB
  let M : I.Marked :=
    { c := Fin n₁
      D := DD
      m := mk
      C₀ := C₀
      frame := hm
      sound := sc
      unit := u₀
      mono := mu
      row := row }
  refine ⟨M, Fin n₂, inferInstance, inferInstance, R, fun Y inc hinc => ?_⟩
  obtain ⟨sm, u, _, _, _, _, hu, _, _⟩ := span Y inc hinc
  exact ⟨⟨sm⟩, u, hu⟩

set_option maxHeartbeats 400000 in
private theorem sector_inputs_preserve [Tangent.Current]
    {hh : U.h ≠ 0} {hinj : Function.Injective (algebraMap (MvPolynomial (Fin n) U.C.R) K)}
    {E₀ : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E₀] {S : Jacobi.AffineChart E₀}
    {G : AGp (Sp S.H.E)} {Ev : G.VecExt} {ι₀ : Sp k ⟶ Sp S.H.E} {cartG : Cart ι₀ (model Gav) G}
    {cart : Cart ι₀ V.E.total Ev.total}
    (P : AbelianPrefix U hh hinj S G Ev ι₀ cartG cart) (hi : Complex.I ∈ E₀)
    {N : FI} {c r : Type} [DecidableEq c] [Fintype c] [DecidableEq r] [Fintype r]
    {Y : Panel 2 S.H N} {C₀ : Panel 2 S.H c} {R : Panel 2 S.H r}
    (m : SpanMaps C₀ Y R P.A.F.P) (sound : Y.Sound) (growth : Coefficients.Moderate Y.P)
    {w d : N → ℤ} (W : ∀ s j, (Y.fiber s).W j = std (-w) (-j))
    (Fil : ∀ s, (Y.fiber s).F = push (Y.P s).val (std d))
    {J : Hall} (f : Pass J S.H) (he : f.ψ.Etale) (hf : f.ψ.Finite)
    (fourA : Period.LevelFour ((P.A.F.P.pull (Pass.id S.H)).pull f).toArithmeticSystem)
    (fourY : Period.LevelFour (Y.pull f).toArithmeticSystem)
    (u : (Panel.tate 2 J 0).Map (Y.pull f)) (hu : u.Mono)
    (ay : CurveDetection.Anchor (Y.pull f)) :
    ∃ X : SectorInputs U hh hinj, P.A.Calibrated P.abVar → X.A.Calibrated X.abVar := by
  obtain ⟨z, hz, ak⟩ := P.anchors hi
  have m' : SpanMaps C₀ Y R (P.A.F.P.pull (Pass.id S.H)) := by
    rw [Panel.pull_id]
    exact m
  exact ⟨{
    H := S.H
    G := G
    E := Ev
    Z := P.Z
    L := P.L
    ι₀ := ι₀
    F₀ := P.F₀
    a := P.a
    A := P.A
    hL := P.hL
    abVar := P.abVar
    universal := P.universal
    D₀ := P.D₀
    p₀ := P.p₀
    bij := P.bij
    frac₀ := P.frac
    cart := cart
    e := P.e
    hgen := P.hgen
    t := P.t
    σ := P.σ
    orig := P.orig
    hσ := P.hσ
    R₀ := S.H.A
    α := RingEquiv.refl _
    φ := (MvPolynomial.aeval fun j => (P.y j : S.H.A)).toRingHom
    hφ := P.charted_rat
    y := P.y
    hy := fun j => by simp
    ht := P.ht
    S := S.H
    p := Pass.id S.H
    hp := RingHom.Etale.of_bijective ⟨fun _ _ h => h, fun x => ⟨x, rfl⟩⟩
    N := N
    c := c
    r := r
    Y := Y
    C₀ := C₀
    R := R
    m := m'
    sound := sound
    growth := growth
    w := w
    d := d
    W := W
    Fil := Fil
    z := z
    hz := hz
    hi := hi
    ak := ak
    J := J
    f := f
    he := he
    hf := hf
    fourA := fourA
    fourY := fourY
    u := u
    hu := hu
    ay := ay }, fun h => h⟩

set_option maxHeartbeats 400000 in
/-- **The inputs of the displays on one chart** (trperiod 1145–1157, trmark 95–119). On a
chart `S` with the abelian data `P` of piece IV: a panel `Y` with the spanning maps `m` of
piece I (`incidence_marked_span`), its weights and Hodge filtration (piece II), and a level-four
cover `f` with the injective map from the Tate panel and the anchor of `Y` (piece III,
`joint_level_anchor_of_smoothing`) are, with the Kummer anchors of the coordinates
(`AbelianPrefix.anchors`), all inputs of `marked_sector_displays`, at `H := S := S.H` and
`p := Pass.id S.H`. -/
theorem sector_inputs_of_level [Tangent.Current]
    {hh : U.h ≠ 0} {hinj : Function.Injective (algebraMap (MvPolynomial (Fin n) U.C.R) K)}
    {E₀ : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E₀] {S : Jacobi.AffineChart E₀}
    {G : AGp (Sp S.H.E)} {Ev : G.VecExt} {ι₀ : Sp k ⟶ Sp S.H.E} {cartG : Cart ι₀ (model Gav) G}
    {cart : Cart ι₀ V.E.total Ev.total}
    (P : AbelianPrefix U hh hinj S G Ev ι₀ cartG cart) (hi : Complex.I ∈ E₀)
    {N : FI} {c r : Type} [DecidableEq c] [Fintype c] [DecidableEq r] [Fintype r]
    {Y : Panel 2 S.H N} {C₀ : Panel 2 S.H c} {R : Panel 2 S.H r}
    (m : SpanMaps C₀ Y R P.A.F.P) (sound : Y.Sound) (growth : Coefficients.Moderate Y.P)
    {w d : N → ℤ} (W : ∀ s j, (Y.fiber s).W j = std (-w) (-j))
    (Fil : ∀ s, (Y.fiber s).F = push (Y.P s).val (std d))
    {J : Hall} (f : Pass J S.H) (he : f.ψ.Etale) (hf : f.ψ.Finite)
    (fourA : Period.LevelFour ((P.A.F.P.pull (Pass.id S.H)).pull f).toArithmeticSystem)
    (fourY : Period.LevelFour (Y.pull f).toArithmeticSystem)
    (u : (Panel.tate 2 J 0).Map (Y.pull f)) (hu : u.Mono)
    (ay : CurveDetection.Anchor (Y.pull f)) :
    Nonempty (SectorInputs U hh hinj) := by
  obtain ⟨X, -⟩ := sector_inputs_preserve P hi m sound growth W Fil f he hf fourA fourY u hu ay
  exact ⟨X⟩

set_option maxHeartbeats 400000 in
/-- Produce the sector inputs with an integral marking. After the common
principal shrink, choose the integral panel before computing the spanning
maps. The section then gives the very same incidence at the two anchors. -/
theorem prefix_inputs_integral [Tangent.Current]
    [IsAlgClosed k] [IsAlgClosed K] {T : V.family.B k} (o : U.At T)
    (hh : U.h ≠ 0) (hinj : Function.Injective (algebraMap (MvPolynomial (Fin n) U.C.R) K))
    (hdim : 0 < AGp.dim (model Gav)) :
    ∃ X : SectorInputs U hh hinj, X.A.Calibrated X.abVar := by
  classical
  have := GeometricPeriods.Tin.holds
  have := BettiExcision.assembled
  have := BettiMarkingLaws.holds
  have := MetricVelocity.Rules.holds
  have := Betti.TracePurity.assembled
  have := OAI.NumberTheory.Transcendence.Betti.Purity.assembled
  have := OAI.NumberTheory.Transcendence.ArtinKit.assembled
  have := OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.ConnectingMapLaws.holds
  have := OAI.NumberTheory.Transcendence.Geo.Comparison.assembled
  have := OAI.NumberTheory.Transcendence.TopSite.LocalSlice.assembled.{0, 0}
  have := OAI.NumberTheory.Transcendence.Geo.Extraction.assembled
  have := OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.CohomologyFiberLaws.holds
  have := OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.MarkedGeneratorLaws.holds
  have := OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.GriffithsVariation.holds
  have := OAI.NumberTheory.Transcendence.Cell.Frames.PeriodBC.assembled
  -- IV and I
  obtain ⟨E₀, fin, S, G, Ev, ι₀, cartG, cart, P, hi, S₂, d, W, gen, r, hr, one⟩ :=
    prefix_piece_one o hh hinj hdim
  -- II, the denominator before the chart
  obtain ⟨a₂, ha₂, two⟩ := W.prefix_piece_two gen
  -- II, first variation
  obtain ⟨b, r₁, hr₁, pencil⟩ :=
    PlaneEquation.nodal_restriction (E := E₀) W.a W.ν W.hd _ gen W.node
  -- the chart `J` at the generic mark inverting `r · r₁ · a₂`
  obtain ⟨J₀, p, inlet, lift⟩ := Pass.inlet_mark (P.p₀.lift P.D₀.zero) (r * r₁ * a₂)
    (by rw [map_mul, map_mul]; exact mul_ne_zero (mul_ne_zero hr hr₁) ha₂)
  obtain ⟨J, rfl⟩ := Jacobi.AffineChart.of_field J₀ inlet.field
  have unit : IsUnit (p.ψ (r * r₁ * a₂)) := by
    let _ := p.ψ.toAlgebra
    have := inlet.away
    exact IsLocalization.Away.algebraMap_isUnit _
  rw [map_mul, map_mul] at unit
  obtain ⟨u12, ua⟩ := IsUnit.mul_iff.mp unit
  obtain ⟨ur, ur₁⟩ := IsUnit.mul_iff.mp u12
  -- IV on `J`
  obtain ⟨P₀, -, -, hZ₀⟩ := P.away ⟨J, p.toHom, inlet⟩
  obtain ⟨P', eZ, ready⟩ := P₀.integralize
  have hZ' := eZ.trans hZ₀
  -- I on `J`
  obtain ⟨I, c, l, z, eo, ea, j, links, hP, hQ, injH, frames⟩ := one J p lift ur
  have hQ' : I.Q ≫ j = sectionOf (H := J.H) G (Ev.p.pt _ P'.Z) := by
    rw [hZ', Ev.p.naturality]
    exact hQ
  obtain ⟨MW, _, _, _, R, span⟩ := incidence_marked_span I frames P'.A.F P'.abVar j hP hQ' injH
  -- II, the pencil
  obtain ⟨ch, inf, nodal⟩ := pencil J (Jacobi.AffineChart.algHom p.toHom) ur₁
    (fun j => (P'.y j : J.A)) P'.charted
  let q : SFT.Cart (Sp.map p.ψ) I.Z (PlaneEquation.model W.a).sft :=
    (z.comp (SFT.Cart.ofIso W.m)).cast (Category.comp_id _)
  have hq : q.hom = z.hom ≫ W.m.hom.hom := rfl
  obtain ⟨L⟩ := PlaneEquation.pencil_family W.hd q ch inf
  -- II, the degeneration, on the restriction of `W` to `J` and the marking of piece I
  let rW : W.Restriction J.H :=
    { p := p, atZero := lift, I := I, c := c, l := l, z := z, eo := eo, ea := ea,
      links := links, inf := inf, nodal := nodal }
  obtain ⟨N, _, Y, wY, eY, sound, growth, Wt, Fil, ⟨inc, hinc⟩, B, hB⟩ :=
    two rW ua hi (q := q) hq ch.2.1 L MW
  obtain ⟨⟨sm⟩, unit₁, hunit₁⟩ := span Y inc hinc
  obtain ⟨M₀⟩ := L.smoothing B hB
  -- III
  have : NeZero d := ⟨by have := W.hd; omega⟩
  obtain ⟨J₂, f, -, et, fin₂, fourA, fourY, v₂, hv₂, -, -, ay⟩ :=
    FermatAnchor.joint_level_anchor_of_smoothing (P'.A.F.P.pull (Pass.id J.H)) unit₁ hunit₁ hi
      eY Fil L.charted L.face M₀ L.poly
  obtain ⟨X, hX⟩ :=
    sector_inputs_preserve P' hi sm sound growth Wt Fil f et fin₂ fourA fourY v₂ hv₂ ay
  exact ⟨X, hX ready⟩

set_option maxHeartbeats 400000 in
/-- **The inputs of the displays from pieces I–IV** (#3672, #2920; trperiod 1092–1157,
trmark 95–119). From the scalar open `U` with a point `o`, the generic field `K` and positive
dimension (`hdim`, see #5215 for the recipe in the seed source), all inputs of
`marked_sector_displays`, chosen before any order. The pieces are put together in the order of
the module docstring; the last step is `sector_inputs_of_level`. -/
theorem prefix_inputs [Tangent.Current]
    [IsAlgClosed k] [IsAlgClosed K] {T : V.family.B k} (o : U.At T)
    (hh : U.h ≠ 0) (hinj : Function.Injective (algebraMap (MvPolynomial (Fin n) U.C.R) K))
    (hdim : 0 < AGp.dim (model Gav)) :
    Nonempty (SectorInputs U hh hinj) := by
  obtain ⟨X, -⟩ := prefix_inputs_integral o hh hinj hdim
  exact ⟨X⟩

set_option maxHeartbeats 400000 in
/-- **The desk of the prefix** (#3672, #2920; trperiod 1129–1157, trmark 95–119). From the
inputs of `prefix_inputs`, `marked_sector_displays` gives a desk `D` over a field algebraic over
`K`, the generators and tests of the marked sector, and live plans for them on every
sufficiently fine principal refinement: the inputs `Kd, Pd, d, Ed, Nd, Bt, s` and `alg` of
`ordinary_seed_at_desk`. -/
theorem prefix_assembly [Tangent.Current]
    [IsAlgClosed k] [IsAlgClosed K] {T : V.family.B k} (o : U.At T)
    (hh : U.h ≠ 0) (hinj : Function.Injective (algebraMap (MvPolynomial (Fin n) U.C.R) K))
    (hdim : 0 < AGp.dim (model Gav)) :
    ∃ (M : IntermediateField ℚ ℂ) (D : Desk M), (∀ w : M, IsAlgebraic K w.val) ∧
      ∃ (Nd : Generators (⟨D, principal.self D⟩ : Subtype (principal D))) (Bt : Tests Nd),
        ∀ᶠ Ed : Subtype (principal D) in Filter.atTop,
          Nonempty (LivePlan (admissible (⟨D, principal.self D⟩ : Subtype (principal D))
            Bt.selection) Ed) := by
  obtain ⟨X⟩ := prefix_inputs o hh hinj hdim
  obtain ⟨_, _, _, _, _, M, D, _, _, _, _, _, _, alg, _, _, _, _, _, _, _, _, _, tests, _, rest⟩ :=
    marked_sector_displays.{0, 0, 0} U X.A X.hL X.D₀ X.p₀ X.bij X.frac₀ X.cart X.e X.hgen hh
      hinj X.orig X.hσ X.α X.φ X.hφ X.y X.hy X.ht X.p X.hp X.Y X.C₀ X.R X.m X.sound X.growth X.w
      X.d X.W X.Fil X.hz X.hi X.ak X.f X.he X.hf X.fourA X.fourY X.u X.hu X.ay
  refine ⟨M, D, alg, _, tests, ?_⟩
  obtain ⟨_, _, displays⟩ := rest (by omega)
  obtain ⟨_, _, _, _, late⟩ := displays (I := Unit) (fun _ => 1) (fun _ => 1)
  exact late.mono fun Ed ⟨_, _, _, _, h⟩ => let ⟨s, _⟩ := h (); ⟨s⟩

end SectionConjecture.LogBound.SeedBridge

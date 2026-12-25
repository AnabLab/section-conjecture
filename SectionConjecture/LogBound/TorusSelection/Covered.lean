import SectionConjecture.LogBound.TorusSelection.CoveredRows
import SectionConjecture.LogBound.CatalogueLevels.MeasuredLeaf

/-!
# Covering the lists: the reduction of `jointInputs`

Sections 12–23 (trmark, trperiod, trrank, trmean, trchoice, trlist, trwindow): the prescribed
format of the ingresses and bands, the realizable and forward recipe (`Covers`), and
`covered_lists`: a fixed-presentation variant of the prefix of `TorusSelection.inputs`, ending in
one covering recipe coupled at the same time `t₀` with the field comparisons on the grid at
measured leaves
(`CatalogueLevels.OnGridLeaf`), whose addresses read the entries of the recipe
(`Recipe.KeyTie`, `Recipe.AtKey`), and which give the conclusion of `TorusSelection.inputs`
through the proved consumer `OnGridLeaf.onGrid`.
-/

namespace SectionConjecture.LogBound.TorusSelection

noncomputable section

open SAV IntermediateField Filter Topology
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV Marking AffinePackets Fibres SmallDivision
open Counterexample.Coordinates.Prepared

attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {B : Disk l.T ℂ_[p]} {W : Set (D.S → ℂ_[p])}
  {t i : ℕ}


open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open Counterexample.Original.Charts

open AV.Local Vertical.Coefficients RowAssembly

open Counterexample Counterexample.Coordinates
open MarkedSelection TorusCharts MarkedTransfer Vertical Division
variable {σ : Type} [Finite σ] {u : σ → l.T.R}
  {Z : Finset l.T.R} {T : Division.Tower l.sectionAtZero u}
  {A : MarkedJets.Preparation T (fun z : Z => z.val)}
  {τ : Type} [Finite τ] {V : TorusCharts.Values l.T τ}
  {F : V.Presentation u}

open OAI.NumberTheory.Transcendence.Arith



open MarkedCharts
attribute [local instance] MarkedDraws.Packet.ground MarkedDraws.Packet.tower

section Recipes

variable [NumberField f.π.F] [Algebra f.π.F ℂ] {place : Reverse.Place p}
  {Y : Roof qbar Set.univ} {pair : ThermalSamples.Pair p Y} {d : ℕ}
  {he : A.rate.exponent + A.exponent ≤ C₁} {hv : V.Fits B} {X : MarkedAgreement.Plan s c A}
  {Hl : D.ListOnOpen (fun z : Z => z.val) A.rate A.field A.exponent}
  {L : RationalRows.ListBound Hl (F.slots Z f.π.a)} {U₀ : ℕ → MarkedSelection.Opens D}

attribute [local instance] OAI.AlgebraicGeometry.ZilberPink.Grid.gridRadix

open OAI.NumberTheory.Transcendence.PeriodBounds in
/-- Coordinatewise reduction of integral wire vectors to the columns of a band, along the named wire
equivalence. -/
def redCols {W α : Type} (eW : α ≃ W) (K : Region) : (W → ℤ) →+ DigitWindows.Columns α K where
  toFun v a := ((v (eW a) : ℤ) : Word K)
  map_zero' := by ext; simp
  map_add' v v' := by ext; simp

open OAI.NumberTheory.Transcendence.PeriodBounds in
/-- **The ingress of a band is tied to a nominated integral output** (trmark 7–31, trperiod 1061–1071,
1253–1260; blueprint Proof-Bands §7): with `n = K.len`, the allowed
group is the coordinatewise image of `L′` mod `2ⁿ`, and for every `l ∈ L′` the polynomial block of its
reduction synthesizes (falling factorials, `ShortTranslations.write`) the reduction of the ordinary
polynomial `P(l)`, and its scalar copy is the reduction of the coefficient part `D(l)`, after the named
wire and duplicate equivalences. -/
def IngressTie (Z : MarkedWires.Systems) {W : Type} (L' : AddSubgroup (W → ℤ)) (eW : Z.moving.α ≃ W)
    {Cd : Type} (eD : Z.duplicate.α ≃ Cd) {h d : ℕ} (outP : L' →+ MvPolynomial (Fin h) ℤ)
    (outD : L' →+ (Cd → ℤ)) {K : Region} (ing : MarkedWires.Ingress Z K h d) : Prop :=
  ing.allowed = L'.map (redCols eW K) ∧
  ∀ l : L', ∃ hl : redCols eW K l ∈ ing.allowed,
    ShortTranslations.write (ZMod (2 ^ K.len)) h d (ing.poly ⟨_, hl⟩) =
        MvPolynomial.map (Int.castRingHom (ZMod (2 ^ K.len))) (outP l) ∧
      ing.coeff ⟨_, hl⟩ = fun β => ((outD l (eD β) : ℤ) : Word K)

/-- **The ingress part of the prescribed format** (trmark 7–31): the systems `Z`,
the split `eD` of the duplicate coordinates into `Request h d × Request h (R₀ − 1)`, the two families
and their ingresses, with one region on both sides. -/
structure IngressData (h d R₀ : ℕ) where
  Z : MarkedWires.Systems
  eD : Z.duplicate.α ≃ JointPlan.Centres.Coeff h d R₀
  fam : Bool → MarkedWires.Family Z.shape h d
  ing : ∀ o k, MarkedWires.Ingress Z ((fam o).band k) h d
  sameBand : ∀ k, (fam true).band k = (fam false).band k

/-- **Abstract compatibility of the two ingresses at the used band** (trmark 7–31, 321–434, trperiod
1061–1071, pojunction 121–145; blueprint Proof-Bands §10; NominatedFrames/Readings.lean `Reads`,
`determined`): in the scalar order of the shape `Sh` (`Sh.Y ≃ Fin h`,
`Sh.D = R₀`, `Pin` the requests of degree `< R₀` along it, the duplicate coordinates split by `eD` into
`Request h d × Pin`), at the band `k` one base ingress, one base chart and two charts at the torus
endpoint `yT`, from which the common ingress (`o = true`) and the arc ingress (`o = false`, in the same
region) are read. This is compatibility only: the identification of the raw change with
`α_a T α_b⁻¹` for the actual continuation `T` and of the torus marks with the shared J endpoint
(`w₀ = 2`) is part of the coupled construction of `covered_lists` (Proof-Bands §10: "remain
separate obligations"). -/
def FramesRead {h d R₀ : ℕ} (ig : IngressData h d R₀)
    (Sh : OAI.NumberTheory.Transcendence.PadicSchanuel.Polylogarithm.Shape) (eY : Sh.Y ≃ Fin h)
    {Ag : Type} [AddCommGroup Ag] (Yp : Ag) (yT : Sh.Q → ℂˣ) (k : ℕ) : Prop :=
  Sh.D = R₀ ∧ ∃ ePin : Request h (R₀ - 1) ≃ Sh.Pin, (∀ ν j, (ePin ν).val (eY.symm j) = ν.exp j) ∧
    ∃ (R : MarkedWires.Ingress ig.Z ((ig.fam true).band k) h d)
      (rb ac aa : NominatedFrames.Chart ig.Z ((ig.fam true).band k) h Sh Yp yT),
      NominatedFrames.Reads (ig.eD.trans (Equiv.prodCongr (Equiv.refl _) ePin)) R rb ac eY
          (ig.ing true k) ∧
        NominatedFrames.Reads (ig.eD.trans (Equiv.prodCongr (Equiv.refl _) ePin)) R rb aa eY
          (cast (congrArg (fun K => MarkedWires.Ingress ig.Z K h d) (ig.sameBand k).symm)
            (ig.ing false k))

/-- **The prescribed format** (trmark 7–31, trperiod 1061–1071, 1170–1189, 1233–1260, trrank 11–90,
fxgrid 1–47; blueprint Proof-Bands §§4, 7): one system of columns, with named equivalences: the moving block indexed by the original
wires of `Z₀` in the spread, the duplicate the coefficient list `Coeff h d R₀`, the equation inputs the
monomial multiples of degree `< R₀` of the zero-padded fixed generator type
`(Fin chart.count ⊕ σ₀) ⊕ τ`, the scalar inputs `ScalarInputs σ R₀`, the outputs the monomials of degree
`< 2R₀ − 1` in `σ` and six auxiliary logarithms (`t, B, B_dig, u, c, w₀`), where `σ₀ = Slots Y Y a`,
`τ = Fin (2a)`, `σ = σ₀ ⊕ τ`, `h = 2a`; both bands are its format at one width `b`. For the common
(`true`) and the arc (`false`) diagram a nominated integral output of the saturated wire lattice `L′`
(an ordinary polynomial of degree `≤ d` and the coefficient part), jointly onto with joint kernel
exactly `K′`; the two families of central presentations, fixed before the time and the tolerance,
whose views are the central presentations of ingresses tied to these outputs. The torus functions are
the spread's `y′ ∘ (T₀ + l)`. The band cuts enclose the required intervals and the
margin `27P*` within the width. Not yet formal: the transformation of the two nominated identifications
under the actual change (MarkedWires/Transport 49–55, stage dependent); the identification of `E`
with the energy of the central presentations and of `P*` with the actual marker costs and flag
ranges (made by the witness of `covered_lists`). -/
structure Prescribed (e : Setup l) (_r : Stages f e.exponent) (d R₀ : ℕ) (G : Spread l)
    (V : TorusCharts.Values l.T (Fin (2 * f.π.a))) (_F : V.Presentation (fun a : e.Y => a.val))
    (bands : Realization.Bands) where
  hV : V = G.Vy
  /-- The étale parameters are designated coordinates from `Y` (value one at zero), indexed by
  `Fin a` (`Setup.gen`, `Setup.normalized`, Division/Tuple 34–35). -/
  hgA : G.gA = f.π.a
  sel : Fin G.gA → e.Y
  hsel : ∀ j, G.uA j = (sel j).val
  /-- The designated arc coordinates are the étale parameters. -/
  hvA : G.vA = G.uA
  Z : MarkedWires.Systems
  b : ℝ
  hb : 0 < b
  hbands : bands = ⟨Z.shape.format b, Z.shape.format b⟩
  eW : Z.moving.α ≃ G.wires
  eD : Z.duplicate.α ≃ JointPlan.Centres.Coeff (2 * f.π.a) d R₀
  eE : Z.equations.α ≃ Equations.Jet.Labels
    (Division.Slots e.Y e.Y f.π.a ⊕ Fin (2 * f.π.a))
    ((Fin e.T.chart.count ⊕ Division.Slots e.Y e.Y f.π.a) ⊕ Fin (2 * f.π.a)) R₀
  eI : Z.inputs.α ≃ JointPlan.Centres.ScalarInputs (Division.Slots e.Y e.Y f.π.a ⊕ Fin (2 * f.π.a)) R₀
  eO : Z.output.α ≃
    {m : ((Division.Slots e.Y e.Y f.π.a ⊕ Fin (2 * f.π.a)) ⊕ Fin 6) →₀ ℕ // m.degree < 2 * R₀ - 1}
  outP : Bool → G.L' →+ MvPolynomial (Fin (2 * f.π.a)) ℤ
  outD : Bool → G.L' →+ (JointPlan.Centres.Coeff (2 * f.π.a) d R₀ → ℤ)
  degP : ∀ o l, (outP o l).totalDegree ≤ d
  kernel : ∀ o (l : G.L'), (outP o l = 0 ∧ outD o l = 0) ↔ (l : G.wires → ℤ) ∈ G.K'
  onto : ∀ o (P : MvPolynomial (Fin (2 * f.π.a)) ℤ) (c : JointPlan.Centres.Coeff (2 * f.π.a) d R₀ → ℤ),
    P.totalDegree ≤ d → ∃ l, outP o l = P ∧ outD o l = c
  saturated : ∀ (v : G.wires → ℤ) (n : ℕ), n ≠ 0 → n • v ∈ G.L' → v ∈ G.L'
  fam : Bool → MarkedWires.Family Z.shape (2 * f.π.a) d
  ing : ∀ o k, MarkedWires.Ingress Z ((fam o).band k) (2 * f.π.a) d
  view : ∀ o k, (fam o).view k = (ing o k).central
  /-- One region on both sides for every raw label. -/
  sameBand : ∀ k, (fam true).band k = (fam false).band k
  tie : ∀ o k, IngressTie Z G.L' eW eD (outP o) (outD o) (ing o k)
  /-- **The band cuts and the width** (trperiod 1183–1186, 1243–1249, fxgrid 32–40; blueprint
  Proof-Bands §§5–6): the scalar energy offset `E` and an integer `P*`
  dominating `P_min = max(R₀, |200R₀ + E|, 200(2R₀ − 2))`; a finite list of required intervals (in
  units of `log k²`, all in the same coordinates, the preimages translated by the shift), containing
  the margin `[−27P* − 1, 27P* + 1]`; the width `b` above their span; at every raw index `k` both
  families' bands are digit cuts enclosing every required interval with width at most
  `b log k² + B` (so both `ScalarCopy.Fits`, by `Fits.of_cuts`). -/
  E : ℤ
  Pstar : ℕ
  hPmin : R₀ ≤ Pstar ∧ |200 * (R₀ : ℤ) + E| ≤ Pstar ∧ 200 * (2 * R₀ - 2) ≤ Pstar
  req : Finset (ℝ × ℝ)
  margin : (-(27 * (Pstar : ℝ)) - 1, 27 * (Pstar : ℝ) + 1) ∈ req
  span : ∀ I ∈ req, ∀ I' ∈ req, I'.2 - I.1 < b
  Bpad : ℝ
  cuts : ∀ o k, ∃ x y : ℝ,
    ((fam o).band k).lo = OAI.NumberTheory.Transcendence.PeriodBounds.Digit.index x ∧
    ((fam o).band k).hi = OAI.NumberTheory.Transcendence.PeriodBounds.Digit.index y ∧
    (∀ I ∈ req, x ≤ I.1 * Real.log ((k : ℝ) ^ 2) ∧ I.2 * Real.log ((k : ℝ) ^ 2) ≤ y) ∧
    y - x ≤ b * Real.log ((k : ℝ) ^ 2) + Bpad

/-- The ingress part of a prescribed format. -/
def Prescribed.toIngress {e : Setup l} {r : Stages f e.exponent} {d R₀ : ℕ} {G : Spread l}
    {V : TorusCharts.Values l.T (Fin (2 * f.π.a))} {F : V.Presentation (fun a : e.Y => a.val)}
    {bands : Realization.Bands} (pr : Prescribed e r d R₀ G V F bands) :
    IngressData (2 * f.π.a) d R₀ :=
  ⟨pr.Z, pr.eD, pr.fam, pr.ing, pr.sameBand⟩

/-- **The choices of a forward recipe** (§23.8; trperiod 985–1017, 1183–1186): the `J` choice of
every register at each cloud index, request and alternative, and the constant `C_K` of the offsets,
for every list, stage, packet, centres and replica (the choices of `Forward`, made once, so that the
addresses of the leaves can be tied to the very same entries). -/
structure GateChoices {w : ∀ j, MarkedSelection.Working (OrdinaryLevels.refineOpens X Hl (U₀ j))}
    (P : ∀ j, TorusLevels.ListData r E B t d place pair L hv he (w j)) {R₀ : ℕ}
    (ig : IngressData (2 * f.π.a) d R₀) where
  jc : ∀ j i, (P j).threshold ≤ i → MarkedLimits.Accurate r D (P j).watch i →
    ∀ Pkt : MarkedDraws.Packet r E D B (OrdinaryLevels.refineOpens X Hl (U₀ j)).W t i (w j).w.q,
    (∀ a : Pkt.Label, MarkedCentres.Centre Pkt a Hl) → ℕ → ℕ → Request (2 * f.π.a) d → ℕ →
      JChoice ig.Z ((ig.fam true).band (r.round.k i).sqrt) (Division.Slots Z Z f.π.a) (2 * f.π.a) d R₀
  Ck : ∀ j i, (P j).threshold ≤ i → MarkedLimits.Accurate r D (P j).watch i →
    ∀ Pkt : MarkedDraws.Packet r E D B (OrdinaryLevels.refineOpens X Hl (U₀ j)).W t i (w j).w.q,
    (∀ a : Pkt.Label, MarkedCentres.Centre Pkt a Hl) → ℕ → ℝ

open scoped Classical in
/-- **The forward properties at one entry of the table** (§23.8; Lemma 17.1, Theorem 19.1;
trchoice 40–88, trperiod 985–1017): the entry `kx` of the table of the program at the list `j`,
stage `i`, packet and centres, replica `m` and cloud index `n`, has the test, strike, price scales,
weight, allowance and count of the prescription `π`; the marked rows of every label and sign
have the weight `#Rows · P` and the count; the frames read both prescribed ingresses at the band
of the stage with the chosen `J`; for the four tests other than `H` the common series, the forms
realized by the marked rows with threshold `R · q`, the rows realized by the geometry and the
readings; for `H` the arc series, the forms, the budgets, the axes, the archimedean test, the
`H` rows realized by the geometry, the readings, the arc samples and the specialization at every
actual agreement. -/
def Recipe.AtKey {w : ∀ j, MarkedSelection.Working (OrdinaryLevels.refineOpens X Hl (U₀ j))}
    (G : Spread l) (ρ : Recipe (r := r) (E := E) (B := B) (t := t) (d := d) G w)
    (P : ∀ j, TorusLevels.ListData r E B t d place pair L hv he (w j)) {R₀ : ℕ}
    (ig : IngressData (2 * f.π.a) d R₀) (gt : GateChoices P ig) (sel : Fin G.gA → Z) (θ : k)
    (j i : ℕ) (hi : (P j).threshold ≤ i) (hacc : MarkedLimits.Accurate r D (P j).watch i)
    (Pkt : MarkedDraws.Packet r E D B (OrdinaryLevels.refineOpens X Hl (U₀ j)).W t i (w j).w.q)
    (C : ∀ a : Pkt.Label, MarkedCentres.Centre Pkt a Hl) (m : ℕ) (π : Presc f.π.a d) (n : ℕ)
    (kx : letI := place.valuation; ((P j).program i hi hacc Pkt C).table.I m n) : Prop :=
  letI := place.valuation
  let z := (P j).program i hi hacc Pkt C
  let jc := gt.jc j i hi hacc Pkt C m
  let Ck := gt.Ck j i hi hacc Pkt C m
  ((z.table.data m n kx).test = π.test ∧ (z.table.data m n kx).strike = π.q ∧
    (z.table.data m n kx).Rp = (PriceRows.units Pkt.two n m).R ∧
    (z.table.data m n kx).Rc = (PriceRows.units Pkt.two n m).R ∧
    (z.table.data m n kx).weight = ρ.W j i m π n ∧
    (z.table.data m n kx).allowance ≤ ρ.e₀ / (1 + ρ.M) ∧
    z.table.len m n kx = ρ.count j i m n π.ν) ∧
  (∀ a sign, (ρ.marks j i m n π Pkt C a sign).Weighs (ρ.W j i m π n) (ρ.sizes j i m n π).P ∧
    (ρ.marks j i m n π Pkt C a sign).n = ρ.count j i m n π.ν) ∧
  (∃ (Ag : Type) (_ : AddCommGroup Ag) (Yp : Ag) (yT : (jc n π.ν π.alt).Sh.Q → ℂˣ),
    (yT (jc n π.ν π.alt).w0 : ℂ) = 2 ∧
    FramesRead ig (jc n π.ν π.alt).Sh (jc n π.ν π.alt).eY Yp yT (r.round.k i).sqrt) ∧
  (π.test ≠ LogBound.Test.H → ∃ x : (z.series n m).I,
    ((z.series n m).common x).plus.ν = π.ν ∧ ((z.series n m).common x).minus.ν = π.ν ∧
    ((z.series n m).common x).plus.u = ((z.series n m).common x).minus.u ∧
    (∃ rh : ℚ, ((PriceRows.units Pkt.two n m).R : ℝ) * ρ.h j i m =
      rh * ((P j).params i Pkt).weight ((z.series n m).common x).plus.u * Real.log p) ∧
    (∀ a sign, (ρ.marks j i m n π Pkt C a sign).OnGrid p ((PriceRows.units Pkt.two n m).R * π.q)
      (((P j).params i Pkt).weight ((z.series n m).common x).plus.u)) ∧
    (∀ a,
      (ρ.marks j i m n π Pkt C a true).Realizes Pkt.two true
          ((PriceRows.units Pkt.two n m).R * π.q) (((z.series n m).common x).plus.forms a) ∧
      (ρ.marks j i m n π Pkt C a false).Realizes Pkt.two false
          ((PriceRows.units Pkt.two n m).R * π.q) (((z.series n m).common x).minus.forms a) ∧
      RowsRealized G (C a).ext.toQ (G.T₀ + PathReadings.sectionValue (C a)) (ρ.sizes j i m n π)
        true false (ρ.marks j i m n π.fwd Pkt C a true) (.common ((C a).g.q (r.level i)))
        (Division.Slots Z Z f.π.a) (jc n π.ν π.alt) θ) ∧
    ∀ zz hz, ((z.series n m).common x).Reads Y zz (z.table.data m n kx).Rp
      (z.table.data m n kx).Rc (z.table.data m n kx).weight (z.table.data m n kx).allowance
      ((z.table.data m n kx).see zz hz)) ∧
  (π.test = LogBound.Test.H → ∃ y : (z.series n m).J,
    ((z.series n m).arc y).internal.ν = π.ν ∧
    ((P j).params i Pkt).weight ((z.series n m).arc y).internal.u =
      (r.round.k i : ℝ) ^ (z.series n m).α y ∧
    (∃ rh : ℚ, ((PriceRows.units Pkt.two n m).R : ℝ) * ρ.h j i m =
      rh * ((P j).params i Pkt).weight ((z.series n m).arc y).internal.u * Real.log p) ∧
    (∀ a sign, (ρ.marks j i m n π Pkt C a sign).OnGrid p ((PriceRows.units Pkt.two n m).R * π.q)
      (((P j).params i Pkt).weight ((z.series n m).arc y).internal.u)) ∧
    ∃ (Bi : Pkt.Label → Budget (r.round.k i : ℝ) n m)
      (pts : ∀ a v, ((ρ.marks j i m n π.fwd Pkt C a true).rows v).I →
        (FullRows.Block ((ρ.marks j i m n π.fwd Pkt C a true).rows v).M (Bi a).L (Bi a).K)ˣ)
      (axS : ∀ a, RowAxes G.gA (Division.Slots Z Z f.π.a) (ρ.marks j i m n π.fwd Pkt C a true).L)
      (axB : ∀ a, RowAxes G.gA (Division.Slots Z Z f.π.a) (Bi a).L),
    (∀ a, (axS a).des = fun jj => Sum.inl (sel jj)) ∧
    (∀ a,
      (ρ.marks j i m n π Pkt C a true).Realizes Pkt.two true
          ((PriceRows.units Pkt.two n m).R * π.q) (((z.series n m).arc y).lead.forms a) ∧
      ρ.marks j i m n π.fwd Pkt C a false =
          (ρ.marks j i m n π.fwd Pkt C a true).rebudget (Bi a) (pts a) ∧
      (ρ.marks j i m n π Pkt C a false).Realizes Pkt.two false
          ((PriceRows.units Pkt.two n m).R * π.q) (((z.series n m).arc y).internal.forms a) ∧
      HRealized G (C a).ext.toQ (G.T₀ + PathReadings.sectionValue (C a)) (ρ.sizes j i m n π)
          (ρ.marks j i m n π.fwd Pkt C a true) (Bi a) (pts a) ((C a).g.q (r.level i))
          (r.round.k i ^ 2) (fun jj => ρ.xArc i (Sum.inl (sel jj))) (jc n π.ν π.alt) θ (axS a)
          (axB a)) ∧
    ∃ (Aarc : Pkt.Label → PriceRows.Suite Pkt.two n m)
      (harc : ∀ a, PriceRows.ArchTest ((P j).params i Pkt) (Aarc a)),
      (∀ a, (ρ.marks j i m n π Pkt C a true).deleteLast.Realizes Pkt.two false
        ((PriceRows.units Pkt.two n m).R * π.q) (Aarc a)) ∧
    ∀ zz hz, ((z.series n m).arc y).Reads zz (z.table.data m n kx).Rp
      (z.table.data m n kx).Rc (z.table.data m n kx).weight (z.table.data m n kx).allowance
      ((z.table.data m n kx).see zz hz) ∧
      SignedSamples.Same ((z.series n m).arc y).loss.radius (PriceRows.units Pkt.two n m).R
        (((z.series n m).arc y).loss.readings.arc (Pkt.atArch (w j).w d ((P j).params i Pkt) zz))
        ((harc zz.1.1.2.1).values (Pkt.atArch (w j).w d ((P j).params i Pkt) zz)) ∧
      ∀ j₀ : Pkt.point.C.sample.R.reps,
        MarkedAgreement.Actual Pkt zz.1.1.2.1 (fun jj => (π.ν.exp jj : ℤ)) (zz.1.1.2.2.2 π.ν) j₀ →
        HSpecAt ((P j).params i Pkt) place.phases ((z.series n m).arc y).internal.u Pkt.two
        π.order (ρ.marks j i m n π.fwd Pkt C zz.1.1.2.1 true) (Bi zz.1.1.2.1) (pts zz.1.1.2.1)
        ((PriceRows.units Pkt.two n m).R * π.q)
        (PriceRows.price ((P j).params i Pkt) n ((z.series n m).arc y).internal.u
          (Pkt.atReceiver (w j).w d ((P j).params i Pkt) zz π.ν))
        (axS zz.1.1.2.1) (axB zz.1.1.2.1)
        (zz.1.1.2.2.2 π.ν ((C zz.1.1.2.1).ext.toQ θ))
        (fun sl => MarkedAgreement.localEntries Pkt (fun a : Z => a.val) (fun a : Z => a.val) j₀ sl -
          algebraMap (PadicAlgCl p) ℂ_[p]
            (∑ mm ∈ Finset.range (r.round.k i ^ 2 + 1),
              algebraMap k (PadicAlgCl p) (PowerSeries.coeff mm (ρ.xArc i sl)) *
                algebraMap k (PadicAlgCl p) θ ^ mm))
        r.window.toBand ((z.series n m).σ y) ((z.series n m).arc y).lead.rate
        (ρ.sizes j i m n π).Dstar (ρ.sizes j i m n π).DTay Ck)

open scoped Classical in
/-- **The forward direction**, on the used data only (`hacc`, `π` in the menu, eventually in
the cloud index): the full fibres at the centres, the sizes of the menus and grids, and an entry of
the table with the forward properties (`AtKey`) for the choices `gt`. -/
def Recipe.Forward {w : ∀ j, MarkedSelection.Working (OrdinaryLevels.refineOpens X Hl (U₀ j))}
    (G : Spread l) (ρ : Recipe (r := r) (E := E) (B := B) (t := t) (d := d) G w)
    (P : ∀ j, TorusLevels.ListData r E B t d place pair L hv he (w j)) {R₀ : ℕ}
    (ig : IngressData (2 * f.π.a) d R₀) (gt : GateChoices P ig) (sel : Fin G.gA → Z) (θ : k) : Prop :=
  letI := place.valuation
  ∀ j i (hi : (P j).threshold ≤ i) (hacc : MarkedLimits.Accurate r D (P j).watch i)
    (Pkt : MarkedDraws.Packet r E D B (OrdinaryLevels.refineOpens X Hl (U₀ j)).W t i (w j).w.q)
    (C : ∀ a : Pkt.Label, MarkedCentres.Centre Pkt a Hl),
    (∀ a, G.CommonFull C a ∧ G.Full (C a).ext.toQ G.T₀) ∧
    ∀ m, (ρ.menu j i m).card ≤ (P j).capacity ∧ (ρ.Q j i m).card ≤ ρ.Qn ∧
    ∀ π ∈ ρ.menu j i m, ∀ᶠ n in atTop,
      ∃ kx : ((P j).program i hi hacc Pkt C).table.I m n,
        ρ.AtKey G P ig gt sel θ j i hi hacc Pkt C m π n kx

/-- **Realizable**: the marks do not depend on the strike, the field of definition lies
inside `E`, the allowance comes from `δ`, the menus exhaust the grids and alternatives, and the
arcs of all ordinary scalar slots, with their coefficients in the ground field and their jets at
`θ` equal to the inputs of the local witness `b₀` of the prefix. Not yet formal :
the actual convergent specialization, the full continuation fibre including the trace at `∞`, the
height bound, the actual frame, tap and last-gate identifications, uniform tails, and the joint
witnesses. -/
def Recipe.Realizable (e : Setup l) {r : Stages f e.exponent}
    {V : TorusCharts.Values l.T (Fin (2 * f.π.a))} (δ : ℝ)
    {B : Disk l.T ℂ_[p]} (hv : V.Fits B) {W : Patch e.T (PadicAlgCl p)} (hw : Nested W B)
    {J : Finset (PadicAlgCl p)} {s : l.Multiple} (b₀ : LocalData W (fun z : e.Y => z.val) J s)
    {Xp : MarkedAgreement.Plan s c e.A}
    {D : s.Ring c} {E : IntermediateField f.π.F ℂ_[p]} {t d : ℕ}
    {Hl : D.ListOnOpen (fun z : e.Y => z.val) e.A.rate e.A.field e.A.exponent}
    {U₀ : ℕ → MarkedSelection.Opens D}
    {w : ∀ j, MarkedSelection.Working (OrdinaryLevels.refineOpens Xp Hl (U₀ j))}
    (G : Spread l) (ρ : Recipe (r := r) (E := E) (B := B) (t := t) (d := d) G w) (R₀ : ℕ)
    (sel : Fin G.gA → e.Y) (θ : k) : Prop :=
  (∀ j, G.vA j ∈ B.s) ∧
  (∀ i j m, 0 < m → ‖algebraMap k (PadicAlgCl p) (PowerSeries.coeff m (ρ.xArc i j))‖ ≤ 1) ∧
  algebraMap (PadicAlgCl p) ℂ_[p] (algebraMap k (PadicAlgCl p) θ) ∈ Stages.fixedField f E ∧
  (∀ i j m, m ≤ r.round.k i ^ 2 →
    algebraMap (PadicAlgCl p) ℂ_[p] (algebraMap k (PadicAlgCl p) (PowerSeries.coeff m (ρ.xArc i j))) ∈
      Stages.fixedField f E) ∧
  (∀ j i m n (π π' : Presc f.π.a d)
    (Pkt : MarkedDraws.Packet r E D B (OrdinaryLevels.refineOpens Xp Hl (U₀ j)).W t i (w j).w.q) C a sign,
    π.ν = π'.ν → π.test = π'.test → π.order = π'.order → π.alt = π'.alt →
      ρ.marks j i m n π Pkt C a sign = ρ.marks j i m n π' Pkt C a sign) ∧
  (∀ j i m n (π π' : Presc f.π.a d), π.ν = π'.ν → π.test = π'.test → π.alt = π'.alt →
    ρ.sizes j i m n π = ρ.sizes j i m n π') ∧
  (∀ j i m n (π : Presc f.π.a d)
    (Pkt : MarkedDraws.Packet r E D B (OrdinaryLevels.refineOpens Xp Hl (U₀ j)).W t i (w j).w.q) C a,
    π.test ≠ LogBound.Test.H → ρ.marks j i m n π Pkt C a false = (ρ.marks j i m n π Pkt C a true).deleteLast) ∧
  (∀ j i m n (π : Presc f.π.a d)
    (Pkt : MarkedDraws.Packet r E D B (OrdinaryLevels.refineOpens Xp Hl (U₀ j)).W t i (w j).w.q) C a sign,
    π.order = false → ρ.marks j i m n π Pkt C a sign = (ρ.marks j i m n π.fwd Pkt C a sign).orient false) ∧
  TorusCharts.Contains E G.K₀ ∧
  (∀ i j, PowerSeries.constantCoeff (ρ.xArc i (Sum.inl (sel j))) = l.T.origin (G.vA j)) ∧
  ρ.e₀ = (δ / 100) ^ 2 / 12 ∧
  1 ≤ ρ.M ∧
  (∀ a, (ρ.tails a).start ≤ ρ.M ∧ (ρ.tails a).bound ρ.M ^ 2 ≤ 2 * ρ.e₀) ∧
  (∀ j i m, ρ.e₀ / (2 * (1 + ρ.M)) < ρ.h j i m ∧ ρ.h j i m < ρ.e₀ / (1 + ρ.M) ∧
    ρ.Q j i m = (Finset.range (⌊(ρ.M : ℝ) / ρ.h j i m⌋₊ + 1)).image
      (fun i' : ℕ => (i' : ℝ) * ρ.h j i m)) ∧
  (∀ j i m n (π π' : Presc f.π.a d), π.ν = π'.ν → π.test = π'.test → π.alt = π'.alt →
    ρ.W j i m π n = ρ.W j i m π' n) ∧
  (∀ j i m, (ρ.alts j i m).Nonempty) ∧
  (∀ j i m n ν, 0 < ρ.count j i m n ν) ∧ (∀ j i m ν, ∃ B : ℕ, ∀ n, ρ.count j i m n ν ≤ B) ∧
  (∀ j i m (ν : Request (2 * f.π.a) d) (a : LogBound.Test) (o : Bool), ∀ q ∈ ρ.Q j i m,
    ∀ alt ∈ ρ.alts j i m, (⟨ν, a, o, q, alt⟩ : Presc f.π.a d) ∈ ρ.menu j i m) ∧
  ∀ i (j : Division.Slots e.Y e.Y f.π.a) (ℓ : ℕ), ℓ < 2 * R₀ - 1 →
    HasSum (fun n : ℕ => ((Nat.choose (n + ℓ) ℓ : ℕ) : PadicAlgCl p) *
        algebraMap k (PadicAlgCl p) (PowerSeries.coeff (n + ℓ) (ρ.xArc i j)) *
        algebraMap k (PadicAlgCl p) θ ^ n)
      (if ℓ = 0 then TorusCharts.input hv hw b₀ (r.level i) (Sum.inl j) else 0)

/-- **Covers**: the recipe `ρ` is realizable, and forward with the choices `gt`, for the
prescribed format `pr` (its ingresses read by the frames of every receiver). -/
def Covers (e : Setup l) {r : Stages f e.exponent}
    (bands : Realization.Bands) {V : TorusCharts.Values l.T (Fin (2 * f.π.a))}
    (F : V.Presentation (fun a : e.Y => a.val)) (R₀ : ℕ) (δ : ℝ) {B : Disk l.T ℂ_[p]} (hv : V.Fits B)
    {W : Patch e.T (PadicAlgCl p)} (hw : Nested W B) {J : Finset (PadicAlgCl p)} {s : l.Multiple}
    (b₀ : LocalData W (fun z : e.Y => z.val) J s)
    (Xp : MarkedAgreement.Plan s c e.A) {D : s.Ring c} {E : IntermediateField f.π.F ℂ_[p]}
    {t d : ℕ} {Hl : D.ListOnOpen (fun z : e.Y => z.val) e.A.rate e.A.field e.A.exponent}
    (L : RationalRows.ListBound Hl (F.slots e.Y f.π.a)) {U₀ : ℕ → MarkedSelection.Opens D}
    (w : ∀ j, MarkedSelection.Working (OrdinaryLevels.refineOpens Xp Hl (U₀ j))) (G : Spread l)
    (P : ∀ j, TorusLevels.ListData r E B t d e.g.place e.pair L hv le_rfl (w j))
    (pr : Prescribed e r d R₀ G V F bands) (θ : k)
    (ρ : Recipe (r := r) (E := E) (B := B) (t := t) (d := d) G w)
    (gt : GateChoices P pr.toIngress) : Prop :=
  ρ.Realizable e δ hv hw b₀ G R₀ pr.sel θ ∧ ρ.Forward G P pr.toIngress gt pr.sel θ

open scoped Classical in
/-- **The addresses of the leaves read the entries of the recipe** (§23.8, Theorem 19.1;
blueprint Proof-PrescribedRows §7; OperandTests/Register `Lookup`, OperandTests/Phase `Both`,
`Addresses`; TorusLevels/Level `Issued`, TorusLevels/Selected `same`): at the retained level
`v = retained u i` of the list of depth `r₀ = depth (i + 2)` at the stage `I = index (index (i + 2))
r₀`, issued by the list `P r₀` with the centres `CC i`, for every request `ν` and test there is an
admitted alternative such that, eventually on the cloud and at the successful indices `l`, in both
orders and at every strike of the mesh, the prescription is in the menu and the active key of the
address is an entry `kx` of the table of the issued program at the thinned index
`thin u i (index l)` with the forward properties (`AtKey`) for the choices `gt`; the key is
compared with `kx` only along the issuing equality. Then `Both.active` reads the observed blocks
from these very entries. -/
def Recipe.KeyTie {w : ∀ j, MarkedSelection.Working (OrdinaryLevels.refineOpens X Hl (U₀ j))}
    (G : Spread l) (ρ : Recipe (r := r) (E := E) (B := B) (t := t) (d := d) G w)
    {P : ∀ j, TorusLevels.ListData r E B t d place pair L hv he (w j)} {R₀ : ℕ}
    (ig : IngressData (2 * f.π.a) d R₀) (gt : GateChoices P ig) (sel : Fin G.gA → Z) (θ : k)
    (ha : r.Affine) (q : TorusLevels.Selected P) {z : Construction.Regime}
    {sl : ℕ → ℕ → ℕ → ℕ}
    (u : ((RowAssembly.Lists.design ha q.costs z).plan.experiments sl).s.Schedule)
    (CC : ∀ i, ∀ a : (RowAssembly.Lists.retained u i).pkt.Label,
      MarkedCentres.Centre (RowAssembly.Lists.retained u i).pkt a Hl) :
    Simultaneous.Tie u := fun i m j _ ta =>
  letI := place.valuation
  ∀ (ht : (P (u.depth (i + 2))).threshold ≤ q.lists.index (u.index (i + 2)) (u.depth (i + 2)))
    (hw : MarkedLimits.Accurate r D (P (u.depth (i + 2))).watch
      (q.lists.index (u.index (i + 2)) (u.depth (i + 2))))
    (he : (P (u.depth (i + 2))).level _ ht hw (RowAssembly.Lists.retained u i).pkt (CC i) =
      RowAssembly.Lists.retained u i),
  ∀ ν a, ∃ alt ∈ ρ.alts (u.depth (i + 2)) (q.lists.index (u.index (i + 2)) (u.depth (i + 2))) m,
    ∀ᶠ l in (RowAssembly.Lists.result u i).cloud, (RowAssembly.Lists.result u i).ok m l j →
      ∀ (o : Bool) (hl : (cond o (ta.rows ν a).forward (ta.rows ν a).reverse).active l)
        (qq : (ta.rows ν a).mesh.mesh.Q),
        (⟨ν, a, o, qq.val, alt⟩ : Presc f.π.a d) ∈
          ρ.menu (u.depth (i + 2)) (q.lists.index (u.index (i + 2)) (u.depth (i + 2))) m ∧
        ∃ kx : ((P (u.depth (i + 2))).program _ ht hw (RowAssembly.Lists.retained u i).pkt
            (CC i)).table.I m (RowAssembly.Lists.thin u i ((RowAssembly.Lists.result u i).index l)),
          ((cond o (ta.rows ν a).forward (ta.rows ν a).reverse).key l hl qq).val =
            cast (congrArg (fun level => level.reports.I m
              (RowAssembly.Lists.thin u i ((RowAssembly.Lists.result u i).index l))) he) kx ∧
          ρ.AtKey G P ig gt sel θ (u.depth (i + 2)) _ ht hw (RowAssembly.Lists.retained u i).pkt
            (CC i) m ⟨ν, a, o, qq.val, alt⟩
            (RowAssembly.Lists.thin u i ((RowAssembly.Lists.result u i).index l)) kx

end Recipes

/-- **The lists, one covering recipe and the field comparisons with measured leaves** (Sections
12–23: Proposition 12.1, Lemma 12.2, Lemma 17.1 (`lem:table`), Theorem 19.1 (`thm:pair5`), (21.1),
(23.1)–(23.3), §23.8; addendum (W1), Statement 9 (`st:191`); Propositions 15–16, Appendices A–C,
errata A-1, A-3; trmark 7–434, trperiod 768–1260, trrank 11–90, trmean 8–274, trchoice 6–398,
trlist 1–32, trwindow 359–388, pojunction 121–167, fxgrid 32–170; blueprint Proof-Bands,
Proof-OrdinaryRun, Proof-PrescribedRows). A fixed-presentation variant of the prefix of
`TorusSelection.inputs` (which quantifies over every presentation): the presentation, the bands,
the spread `G` and the prescribed format are chosen once, before `t₀`, and the arc parameter
`θ` after the field `J` and before the multiple, inside `E₁`; it ends in the lists `P` of
§23.8 on marked points with one recipe `ρ` and its choices `gt`, realizable and forward (`Covers`),
coupled at the same time `t₀` with the actual construction: one regime, and for every selected list
and schedule the centres `CC` issuing its retained levels (`TorusLevels.ListData.Issued`, as in
`TorusLevels.same`), and for every thermal series the field comparisons on the grid
(`CatalogueLevels.OnGridLeaf`) whose addresses read the entries of `ρ` (`Recipe.KeyTie`): the wires and
their fits; at one `K, H` stage the presentation of the wires, the population, good lifts and
distances and the uniform constants of the lifts `SignalReadings.lifts P w t₀ ω G x`, regular,
with the tables; and for short registers the trials whose leaves at every good phase are the book,
its fits, the receiver lists, the addresses of the five tests, whose active keys are entries of
the issued tables with the forward properties (`Recipe.AtKey`), and, for every chosen tuple of
units and request, one raw transport with the measured data (`RecoveredTables.Measures`). The
remaining obligations are exactly these: the lists, the recipe and its choices; the regime, thermal
series and grid inputs; the wires, fits, regularity and tables at the frame; the trials with `Pass`
at the measured leaves (the addresses on the entries of the recipe, the measured data of the five
tests, the ray sizes at `t₀`, the signal scale and the uniform bounds). The leaves give `OnGrid` by the proved consumer `OnGridLeaf.onGrid`
(`RecoveredTables.measured`). **Large, needs further decomposition.** -/
theorem covered_lists (e : Setup l) :
    ∀ r : Stages f e.exponent, ∀ ha : r.Affine, ∀ d R₀ : ℕ, 0 < d → d < R₀ →
      ∃ (V : TorusCharts.Values l.T (Fin (2 * f.π.a))) (F : V.Presentation (fun a : e.Y => a.val))
        (bands : Realization.Bands) (G : Spread l),
      ∃ pr : Prescribed e r d R₀ G V F bands,
      ∀ t₀ : ℕ, 1 ≤ t₀ → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      letI := e.g.number
      letI := e.g.arch
      ∃ (X : Finset l.T.R) (η : ℝ), 0 < η ∧ (∀ j, G.vA j ∈ X) ∧
        ∀ B : Disk l.T ℂ_[p], X ⊆ B.s → B.r < η → ∀ hv : V.Fits B,
        ∀ W : Patch e.T (PadicAlgCl p), ∀ hw : Nested W B,
        ∀ᶠ J : Finset (PadicAlgCl p) in atTop, FiniteDimensional ℚ_[p] (field ℚ_[p] J) →
          ∃ θ : k, ∃ N : ℕ, 0 < N ∧ ∃ H ∈ 𝓝 l.zero,
            ∀ s : l.Multiple, N ∣ s.M → s.tuple ∈ H →
            ∀ b₀ : LocalData W (fun z : e.Y => z.val) J s,
              (∀ n j, TorusCharts.input hv hw b₀ n j ∈ field ℚ_[p] J) →
            ∀ Xp : MarkedAgreement.Plan s c e.A,
              ∃ E₁ : IntermediateField f.π.F ℂ_[p], FiniteDimensional f.π.F E₁ ∧
                algebraMap (PadicAlgCl p) ℂ_[p] (algebraMap k (PadicAlgCl p) θ) ∈ E₁ ∧
              ∀ (D : s.Ring c) (E : IntermediateField f.π.F ℂ_[p]) (t : ℕ),
                FiniteDimensional f.π.F E → E₁ ≤ E → RowAssembly.Ready r E B t D → Xp.Included E →
              ∀ (Hl : D.ListOnOpen (fun z : e.Y => z.val) e.A.rate e.A.field e.A.exponent)
                (L : RationalRows.ListBound Hl (F.slots e.Y f.π.a)), Contains E L.ground.field →
              ∃ U₀ : ℕ → MarkedSelection.Opens D,
                let O := fun j => OrdinaryLevels.refineOpens Xp Hl (U₀ j)
                ∀ w : ∀ j, MarkedSelection.Working (O j),
                (∀ S ∈ 𝓝 (0 : (model f.π.A).pt (base f.π.F ℂ)), ∀ᶠ j in atTop, (w j).U ⊆ S) →
                ∃ P : ∀ j, TorusLevels.ListData r E B t d e.g.place e.pair L hv le_rfl (w j),
                ∃ (ρ : Recipe (r := r) (E := E) (B := B) (t := t) (d := d) G w)
                  (gt : GateChoices P pr.toIngress),
                  Covers e bands F R₀ δ hv hw b₀ Xp L w G P pr θ ρ gt ∧
                  ∃ z : Construction.Regime, ∀ q : TorusLevels.Selected P,
                    ∃ N l₀ : ℕ, 1 ≤ N ∧ ∀ sel, (RowAssembly.Lists.design ha q.costs z).plan.Selected sel →
                    ∀ o₀ : ((RowAssembly.Lists.design ha q.costs z).plan.experiments sel).s.Schedule,
                    ∃ CC : ∀ i, ∀ a : (RowAssembly.Lists.retained o₀ i).pkt.Label,
                        MarkedCentres.Centre (RowAssembly.Lists.retained o₀ i).pkt a Hl,
                      (∀ i, (P (o₀.depth (i + 2))).Issued _ (RowAssembly.Lists.retained o₀ i) (CC i)) ∧
                      ∀ Vs : ThermalSamples.Series o₀,
                        CatalogueLevels.OnGridLeaf o₀ bands r.window.lambda₀ R₀ t₀ N l₀ δ Vs
                          (ρ.KeyTie G pr.toIngress gt pr.sel θ ha q o₀ CC) := by
  sorry

/-- The conclusion of `TorusSelection.inputs` from `covered_lists`, through the proved consumer
`CatalogueLevels.OnGridLeaf.onGrid` (the steps of `TorusSelection.inputs`). -/
theorem inputs_of_covered (e : Setup l) (hm : m ≤ f.π.a) :
    ∃ C₁ : ℕ, ∀ r : Stages f C₁, ∀ ha : r.Affine,
      ∀ d R₀ : ℕ, 0 < d → d < R₀ → ∃ (bands : Realization.Bands) (ε : ℝ),
        0 < ε ∧ ∀ t₀ : ℕ, 1 ≤ t₀ → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
          JointInputs.Inputs l ha bands ε d R₀ t₀ δ := by
  refine ⟨e.exponent, fun r ha d R₀ hd hR => ?_⟩
  obtain ⟨V, F, bands, G, hpre, hV⟩ := covered_lists e r ha d R₀ hd hR
  refine ⟨bands, r.window.lambda₀, r.window.positive, fun t₀ ht δ hδ hδ₁ => ?_⟩
  have hN : Nearby ha e.g e.pair bands r.window.lambda₀ d R₀ t₀ δ (A := e.A) le_rfl F := by
    let _ := e.g.number
    let _ := e.g.arch
    obtain ⟨X, η, hη, -, hX⟩ := hV t₀ ht δ hδ hδ₁
    refine ⟨X, η, hη, fun B hXB hBr hv W hw => ?_⟩
    filter_upwards [hX B hXB hBr hv W hw] with J hJ hf
    obtain ⟨θ, N, hN, H, hH, hs⟩ := hJ hf
    refine ⟨N, hN, H, hH, fun s hsN hsH b₀ hb₀ Xp => ?_⟩
    obtain ⟨E₁, hE₁, -, hE⟩ := hs s hsN hsH b₀ hb₀ Xp
    refine ⟨E₁, hE₁, fun D E t hEf hle hready hinc Hl L hL => ?_⟩
    obtain ⟨U₀, hU⟩ := hE D E t hEf hle hready hinc Hl L hL
    refine ⟨U₀, fun w hw => ?_⟩
    obtain ⟨P, ρ, gt, -, z, hP⟩ := hU w hw
    refine ⟨P, z, fun q => ?_⟩
    obtain ⟨N', l₀, hN', hq⟩ := hP q
    exact ⟨N', l₀, hN', fun sel hsel o₀ Vs => ((hq sel hsel o₀).choose_spec.2 Vs).onGrid⟩
  exact use_requirements e.T ha e.g bands _ d R₀ t₀ δ hm
    (requirements ha e.g e.pair bands _ d R₀ t₀ δ (A := e.A) le_rfl F hN)

end

end SectionConjecture.LogBound.TorusSelection

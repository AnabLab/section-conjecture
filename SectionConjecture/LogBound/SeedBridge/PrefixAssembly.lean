import SectionConjecture.LogBound.SeedBridge.PrefixPieceOne
import SectionConjecture.LogBound.SeedBridge.MarkedDisplays
import SectionConjecture.LogBound.PlaneAnchor.NodalRestriction
import SectionConjecture.LogBound.PlaneAnchor.PencilFamily
import SectionConjecture.LogBound.PlaneAnchor.FermatClosure

/-!
# The assembly of pieces I–V of the prefix input (draft)

For #3672 and #2920 (input `Prefix` of `Coverage.assemble`). Trperiod 1092–1157, trmark 95–119.
The pieces are put together in the order of #3672 (comment 8153950939):

* **IV and I** (`prefix_piece_one`): the chart `S` with the abelian data `P`, the plane
  configuration `S₂` with its plane model `a`, the affine nodes `ν` with their nodal form at the
  generic mark `s`, and for every chart `J` over `S` at `s` inverting `r` the incidence spread,
  the abelian map, injectivity on `H¹` and the frames;
* **II, first variation** (`nodal_restriction`): the pencil coefficient `b` and the denominator
  `r₁`; then `J` is the inlet of `r · r₁` at `s` (`Pass.inlet_mark`), and the abelian data move to
  `J` by `AbelianPrefix.away`;
* **I** on `J` feeds `reduced_span` with the framed panel of the moved abelian data;
* **II, the pencil** (`pencil_family`) on `J`, and **II, the degeneration** (`PieceTwo`, the only
  missing input here): the panel `Y` with the inclusion of the central panel `C₀` and the plane
  section of the pencil;
* **III** (`joint_level_anchor_of_smoothing`): the level cover, the level-four structures, the
  unit and the anchor of `Y`;
* **V** (`marked_sector_displays`): the desk, its tests and the live plans; **VI** is
  `finite_desk_evaluation` inside `ordinary_seed_at_desk`.

All of this happens on `J` with `H := S := J` and `p := Pass.id J.H` in `marked_sector_tests`.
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

section Two

variable [Tangent.Current] {E₀ : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E₀]
  {S : Jacobi.AffineChart E₀}

/-- **The degeneration of piece II on the data of piece I** (#3672 comment 8153950939, II; trperiod
1098–1157). The data of piece I at the generic mark `s` (the evaluation `ξ := S.H.loc s`
injective, the plane model `a` of degree `d ≥ 3`, the nodes `ν` with their representatives, the
nodal form at `ξ`, and the joining line `Y = 0`), the pencil coefficient `b` of
`nodal_restriction`, and a function `r`. Over every chart `J` at `s` inverting `r`, with the
nodal form at every evaluation and the nonzero first variation at every node (the second
conjunct of `PencilOn`), for the incidence spread `I` of piece I cartesian over `S₂`, the pencil
family `L` of `pencil_family` on the plane model pulled by `q`, and the central panel `C₀` of
`reduced_span` with its marking, frame and unit: a sound panel `Y` of moderate growth with the
weights and Hodge grades of `marked_sector_tests`, an inclusion of `C₀`, and the plane section of
the pencil with curve the smooth fibre of the pencil. -/
def PieceTwo (s : S.H.Mark) (S₂ : PlaneSpread S.H.A (S.H.loc s).toRingHom) {d : ℕ}
    (a : PlaneEquation.Terms d → S.H.A) (m : S₂.Z ≅ (PlaneEquation.model a).sft)
    (ν : ((S₂.o ⊕ S₂.a) ⊕ Unit) ⊕ Unit → Fin 3 → S.H.A) (b : PlaneEquation.Terms d → E₀)
    (r : S.H.A) : Prop :=
  Complex.I ∈ E₀ → 3 ≤ d → Function.Injective (S.H.loc s).toRingHom →
  (∀ (t : (Sp S.H.A).pt ℂ) e w, PSpace.Rep ((PlaneEquation.model a).incl ((m.hom.an t)
    (planeNode S₂.φ S₂.ℓ S₂.r S₂.b S₂.k S₂.Q S₂.P S₂.jQ S₂.jP e w)))
    (fun i => t.toRingHom (ν e i))) →
  PlaneEquation.NodalForm ((S.H.loc s).toRingHom ∘ a) (fun e => (S.H.loc s).toRingHom ∘ ν e) →
  (∀ t : PlaneEquation.Terms d, t.val 0 = 0 → a t = 0) →
  (∃ eL : S₂.L.pt (Sp.pt (S.H.loc s).toRingHom) ≃ JoiningSection.Nodes.Line, ∀ w,
    (PlaneEquation.model a).incl ((m.hom.an _) (S₂.ℓ.an _ w)) =
      PSpace.relPt (JoiningSection.Nodes.line (eL w))) →
  ∀ (J : Jacobi.AffineChart E₀) (p : Pass J.H S.H), p.lift J.H.zero = s → IsUnit (p.ψ r) →
  (∀ v : J.A →+* ℂ, PlaneEquation.NodalForm ((v.comp p.ψ) ∘ a) (fun e => (v.comp p.ψ) ∘ ν e)) →
  (∀ e, IsUnit (MvPolynomial.eval (p.ψ ∘ ν e)
    (PlaneEquation.form (p.ψ ∘ algebraMap E₀ S.H.A ∘ b)))) →
  ∀ (I : IncidenceSpread J.H) (c : SFT.Cart (Sp.map p.ψ) I.C S₂.C)
    (l : SFT.Cart (Sp.map p.ψ) I.J S₂.L) (z : SFT.Cart (Sp.map p.ψ) I.Z S₂.Z)
    (eo : S₂.o → (SFT.base (Sp J.H.A) ⟶ I.O)) (ea : S₂.a → (SFT.base (Sp J.H.A) ⟶ I.A)),
    S₂.IncidenceLinks p I c l z eo ea →
  ∀ {ι : Type} [Finite ι] (y : ι → J.A)
    (q : SFT.Cart (Sp.map p.ψ) I.Z (PlaneEquation.model a).sft), q.hom = z.hom ≫ m.hom.hom →
  ∀ (L : PlaneEquation.PencilFamily y (p.ψ ∘ algebraMap E₀ S.H.A ∘ b) q)
    {c₀ : Type} [Fintype c₀] [DecidableEq c₀]
    (mk : Marking J.H c₀ (Cell.cone I.cone) 1) (D : Basis c₀ J.A ((Cell.cone I.cone).HN 1))
    (C₀ : Panel 2 J.H c₀), mk.DefinesPeriodFrame D C₀ → C₀.Sound →
  ∀ u : (Panel.tate 2 J.H 0).Map C₀, u.Mono → Expresses u.dR (graphN I.cone) D →
    (∀ t : J.H.Mark, Expresses u.β
      (fun _ : Unit => graphB I.cone (J.H.seat (J.H.loc t)) (unitB (J.H.seat (J.H.loc t)) ℚ 1))
      (mk.b t)) →
  ∃ (N : FI) (_ : Nonempty N) (Y : Panel 2 J.H N) (w e : N → ℤ),
    Y.Sound ∧ Coefficients.Moderate Y.P ∧
    (∀ t j, (Y.fiber t).W j = std (-w) (-j)) ∧ (∀ t, (Y.fiber t).F = push (Y.P t).val (std e)) ∧
    (∃ inc : C₀.Map Y, inc.Mono) ∧
    ∃ B : PlaneSection L.P Y, B.curve = (PlaneEquation.model (L.P.star.loc.ψ ∘
      PlaneEquation.pencil L.P (p.ψ ∘ a) (p.ψ ∘ algebraMap E₀ S.H.A ∘ b))).sft

end Two

variable {k K : Type} [Field k] [CharZero k] [Algebra.IsAlgebraic ℚ k]
    {Gav : AbVar k} {n : ℕ} {V : Universal Gav n} {U : ScalarOpen V.family}
    [Field K] [CharZero K] [Algebra k K] [Algebra K ℂ] [Algebra k ℂ] [IsScalarTower k K ℂ]
    [Algebra (MvPolynomial (Fin n) U.C.R) K] [IsScalarTower k (MvPolynomial (Fin n) U.C.R) K]
    [Algebra.IsAlgebraic (MvPolynomial (Fin n) U.C.R) K]

local notation "h₀" => n + AGp.dim (model Gav)

set_option maxHeartbeats 400000 in
/-- **The assembly of pieces I–V** (draft statement; #3672, #2920). From the scalar open `U`
with a point `o`, the generic field `K`, positive dimension (`hp`, `hdim`, see #5215 for the
recipe in the seed source) and the degeneration of piece II (`two`): a desk `D` over a field
algebraic over `K`, the generators and tests of the marked sector, and live plans for them on
every sufficiently fine principal refinement (the inputs `Kd, Pd, d, Ed, Nd, Bt, s` and `alg`
of `ordinary_seed_at_desk`). -/
theorem prefix_assembly [Tangent.Current] [GeometricPeriods.Tin] [BettiExcision]
    [BettiMarkingLaws] [MetricVelocity.Rules]
    [IsAlgClosed k] [IsAlgClosed K] {T : V.family.B k} (o : U.At T)
    (hh : U.h ≠ 0) (hinj : Function.Injective (algebraMap (MvPolynomial (Fin n) U.C.R) K))
    (hp : 0 < h₀) (hdim : 0 < AGp.dim (model Gav))
    (two : ∀ {E₀ : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E₀] {S : Jacobi.AffineChart E₀}
      (s : S.H.Mark) (S₂ : PlaneSpread S.H.A (S.H.loc s).toRingHom) {d : ℕ}
      (a : PlaneEquation.Terms d → S.H.A) (m : S₂.Z ≅ (PlaneEquation.model a).sft)
      (ν : ((S₂.o ⊕ S₂.a) ⊕ Unit) ⊕ Unit → Fin 3 → S.H.A)
      (b : PlaneEquation.Terms d → E₀) (r : S.H.A), PieceTwo s S₂ a m ν b r) :
    ∃ (M : IntermediateField ℚ ℂ) (D : Desk M), (∀ w : M, IsAlgebraic K w.val) ∧
      ∃ (Nd : Generators (⟨D, principal.self D⟩ : Subtype (principal D))) (Bt : Tests Nd),
        ∀ᶠ Ed : Subtype (principal D) in Filter.atTop,
          Nonempty (LivePlan (admissible (⟨D, principal.self D⟩ : Subtype (principal D))
            Bt.selection) Ed) := by
  sorry

/- Proof plan (draft, to be split into lemmas; the whole block exceeds the heartbeat limit):
  classical
  -- IV and I
  obtain ⟨E₀, fin, S, G, Ev, ι₀, cartG, cart, P, hi, S₂, d, a, m, ν, hd, hN, hrep, r, hr, one⟩ :=
    prefix_piece_one o hh hinj hp hdim
  -- the evaluation at the generic mark is injective (IV)
  have injs : Function.Injective (S.H.loc (P.p₀.lift P.D₀.zero)).toRingHom := sorry
  -- II, first variation
  obtain ⟨b, r₁, hr₁, pencil⟩ :=
    PlaneEquation.nodal_restriction (E := E₀) a ν hd _ injs hN
  -- the chart `J` at the generic mark inverting `r · r₁`
  obtain ⟨J₀, p, inlet, lift⟩ := Pass.inlet_mark (P.p₀.lift P.D₀.zero) (r * r₁)
    (by rw [map_mul]; exact mul_ne_zero hr hr₁)
  obtain ⟨J, rfl⟩ := Jacobi.AffineChart.of_field J₀ inlet.field
  have unit : IsUnit (p.ψ (r * r₁)) := sorry
  -- IV on `J`
  obtain ⟨P', hy', hι', hZ'⟩ := P.away ⟨J, p.toHom, inlet⟩
  obtain ⟨z', hz', ak⟩ := P'.anchors hi
  -- I on `J`
  obtain ⟨I, c, l, z, eo, ea, j, links, hP, hQ, injH, frames⟩ :=
    one J p lift (isUnit_of_mul_isUnit_left (by simpa [map_mul] using unit))
  obtain ⟨n₀, n₁, n₂, ⟨b₀⟩, ⟨D₀⟩, ⟨bb⟩, ⟨DD⟩, ⟨zz⟩, ⟨BB⟩⟩ := frames
  have hQ' : I.Q ≫ j = sectionOf (H := J.H) G (Ev.p.pt _ P'.Z) := sorry
  obtain ⟨-, -, -, row, -⟩ := I.incidence
  obtain ⟨mk, kk, C₀, R, u₀, v, w, mb, hm, sc, kb, hR, sr, mu, ev, mw, ud, vd, wd, ub, -, -,
      span⟩ := reduced_span P'.A.F P'.abVar I.cone I.P I.Q row j hP hQ' injH b₀ D₀ bb DD zz BB
  -- II, the pencil
  obtain ⟨ch, inf, nodal⟩ := (pencil J (Jacobi.AffineChart.algHom p.toHom)
    (isUnit_of_mul_isUnit_right (by simpa [map_mul] using unit)) (fun j => (P'.y j : J.A))
    P'.charted)
  let q : SFT.Cart (Sp.map p.ψ) I.Z (PlaneEquation.model a).sft := sorry
  have hq : q.hom = z.hom ≫ m.hom.hom := sorry
  obtain ⟨L⟩ := PlaneEquation.pencil_family hd q ch inf
  -- II, the degeneration
  obtain ⟨N, _, Y, wY, eY, sound, growth, W, Fil, ⟨inc, hinc⟩, B, hB⟩ :=
    two _ S₂ a m ν b (r * r₁) hi hd injs hrep hN sorry sorry J p lift unit nodal ch.2.1 I c l z
      eo ea links _ q hq L mk DD C₀ hm sc u₀ mu ud (fun t => (ub t).1)
  obtain ⟨sm, -, -, -, -, unit₁, hunit₁, -, -⟩ := span Y inc hinc
  obtain ⟨M₀⟩ := L.smoothing B hB
  -- III
  obtain ⟨J₂, f, -, et, fin₂, fourA, fourY, v₂, hv₂, -, -, ay⟩ :=
    FermatAnchor.joint_level_anchor_of_smoothing (P'.A.F.P.pull (Pass.id J.H)) unit₁ hunit₁
      hi eY Fil L.charted L.face M₀ L.poly
  -- V
  have hφ : (MvPolynomial.aeval (R := ℚ) fun j => (P'.y j : J.A)).toRingHom.Etale :=
    P'.charted_rat
  obtain ⟨-, -, -, -, -, M, D, -, -, -, -, -, -, -, alg, -, -, -, -, -, curve, logs, -, -, tests,
      -, rest⟩ :=
    marked_sector_displays.{0, 0, 0} U P'.A P'.hL P'.D₀ P'.p₀ P'.bij P'.frac cart P'.e P'.hgen hh
      hinj P'.orig P'.hσ (RingEquiv.refl _) _ hφ P'.y (fun j => by simp) P'.ht (Pass.id J.H)
      sorry Y C₀ R (by rw [Panel.pull_id]; exact sm) sound growth wY eY W Fil hz' hi ak f et fin₂
      fourA fourY v₂ hv₂ ay
  refine ⟨M, D, alg, _, tests, ?_⟩
  obtain ⟨-, -, displays⟩ := rest hp
  obtain ⟨-, -, -, -, late⟩ := displays (I := Unit) (fun _ => 1) (fun _ => 1)
  exact late.mono fun Ed ⟨_, _, _, _, h⟩ => let ⟨s, _⟩ := h (); ⟨s⟩
-/

end SectionConjecture.LogBound.SeedBridge

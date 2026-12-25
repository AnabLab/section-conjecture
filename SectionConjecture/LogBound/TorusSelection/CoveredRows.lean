import SectionConjecture.LogBound.TorusSelection.LastGates

/-!
# The marked rows realized by the geometry

trmark 7–31, 93–300, trperiod 981–1017, trmean 205–222, 270–274, trchoice 43–88: the formal moving
argument over `D`, the point gates of the rows, the rows of a block at a skeleton and addresses,
the H rows and their specialized identity at `p`, and the recipe of the lists.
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

/-- **The formal coefficient ring `D`** of a moving argument (trperiod 981–1009):
power series over `qbar` in the gate variables `J'`, a `k`-algebra through the centre's `toQ`. -/
def Formal (_toQ : k →+* qbar) (J' : Type) : Type := MvPowerSeries J' qbar

instance (toQ : k →+* qbar) (J' : Type) : CommRing (Formal toQ J') :=
  inferInstanceAs (CommRing (MvPowerSeries J' qbar))

instance (toQ : k →+* qbar) (J' : Type) : Algebra k (Formal toQ J') :=
  ((MvPowerSeries.C : qbar →+* MvPowerSeries J' qbar).comp toQ).toAlgebra

/-- The coordinates of `B′` over a chart `C` of `A` with a section (`x ↦ map x s + ι z`): the
generators `g` of `C.R` and the vector coordinates, in the coordinate ring `C.R[z]`. -/
def overCoords {A : AbVar k} (C : SectionConjecture.AV.Chart A) {ιG : Type} (g : ιG → C.R) (n : ℕ) :
    ιG ⊕ Fin n → MvPolynomial (Fin n) C.R :=
  Sum.elim (fun i => MvPolynomial.C (g i)) MvPolynomial.X

/-- Functions `num_j / hU^e` on the principal open `hU ≠ 0` of `B′` over `C`. -/
def overFrac {A : AbVar k} (C : SectionConjecture.AV.Chart A) {ιG : Type} (g : ιG → C.R) {n : ℕ}
    (hU : MvPolynomial (ιG ⊕ Fin n) k) {τ : Type} (num : τ → MvPolynomial (ιG ⊕ Fin n) k) (e : ℕ) :
    τ → Localization.Away (MvPolynomial.aeval (overCoords C g n) hU) :=
  fun j => algebraMap _ _ (MvPolynomial.aeval (overCoords C g n) (num j)) *
    Localization.Away.invSelf (MvPolynomial.aeval (overCoords C g n) hU) ^ e


/-- **A fixed scalar seed family** (fxstart 47–80): a bottom system, its
coordinates and a path, fixed before the scale and the replica, independently of `q′` and `σ`. -/
structure SeedFamily (K₀ : IntermediateField ℚ k) where
  S : Bottom
  U : Coords S
  r : MovingGates.Route S Unit
  /-- The ground map from the fixed field of definition and the fixed geometric centre over it at
  `σ = 0` ([S] 13247–54, fxstart 68–77). -/
  ι : K₀ →+* S.A
  q₀ : S.A →+* k
  hq₀ : q₀.comp ι = algebraMap K₀ k
  centred : q₀ (U.u 0) = 0

/-- **A constant (Tate) block at one address** (fxstart 47–80): the marked chart of a seed family
at the addressed level, the labels of the actual register with the shears of the path, the frame
action, the constant markings along the path, the jet cutoff and the pole allowance. -/
structure SeedAt {K₀ : IntermediateField ℚ k} (fam : SeedFamily K₀) where
  M : MarkedChart fam.S
  L : Type
  [finL : Fintype L]
  [decL : DecidableEq L]
  shear : Fin (fam.r.n + 1) → Equiv.Perm L
  ρ : M.G → Equiv.Perm L
  hρ : ∀ g h, ρ (g * h) = ρ g * ρ h
  γ : (fam.r.withShear shear).Markings M fam.U
  hγ : ∀ i y, (γ i).1 y ∈ (TateSeeds.fibre fam.U).Rooted
  D : ℕ
  m : ℕ

attribute [instance] SeedAt.finL SeedAt.decL

/-- A finite type of ports with decidable equality. -/
structure Ports where
  X : Type
  [fin : Fintype X]
  [dec : DecidableEq X]

attribute [instance] Ports.fin Ports.dec

open VolumeComparison PeriodBounds Puiseux HodgeBounds FourierGates Groups in
/-- The tensor product of the seed gates of a list of constant blocks, in the cusp root alone. -/
def seedTensor {K₀ : IntermediateField ℚ k} {ι : Type} (fam : ι → SeedFamily K₀) :
    List (Σ t, SeedAt (fam t)) → Σ P : Ports, Air Unit qbar P.X
  | [] => ⟨⟨Unit⟩, 1⟩
  | b :: bs =>
    ⟨⟨(b.2.L × Bool × Fin b.2.D) × (seedTensor fam bs).1.X⟩,
      glTens (TateSeeds.seedGate b.2.ρ b.2.D b.2.m ((fam b.1).r.withShear b.2.shear) b.2.γ b.2.hγ,
        (seedTensor fam bs).2)⟩

/-- **The fixed spread** (trmark 95–121, 188–209, 245–249, trperiod 389–410), chosen before `M₀` and before the scale and the replica: ONE affine model `S` of
`U′ × (σ-line)` near the whole finite fibre over `T`, with its étale coordinates and the coordinate
`σ`; a chart `Cb` of `A` with a section `sb` of the universal extension over it, generators `g` of
`Cb.R`; the pullback `β` of these coordinates and of the vector coordinates to `S.A`; the principal
open `U` (`hU ≠ 0`); the field of definition `K₀`; the torsion point `T₀` of order prime to `2p`; the
degree of `U′ → U`; the paths (routes with trivial labels) and the scalar seed families. Labels,
markings and marking counts are chosen at the addressed level. -/
structure Spread (l : o.Charts f.π.toProjector) where
  S : Bottom
  U : Coords S
  σv : S.A
  adapted : U.Adapted
  hσv : σv = U.u 0
  Cb : SectionConjecture.AV.Chart (Projection.Geometry.target f.π.toProjector)
  sb : l.φ.W.family.Section Cb
  ιG : Type
  [fin : Fintype ιG]
  g : ιG → Cb.R
  gen : Algebra.adjoin k (Set.range g) = ⊤
  β : ιG ⊕ Fin f.π.a → S.A
  hU : MvPolynomial (ιG ⊕ Fin f.π.a) k
  K₀ : IntermediateField ℚ k
  emb : K₀ →+* S.A
  T₀ : l.φ.W.family.B k
  M₀ : ℕ
  coprime : Nat.Coprime M₀ (2 * p)
  torsion : M₀ • T₀ = 0
  deg : ℕ
  /-- The original wires of `Z₀` (trmark 7–31): a fixed integral wire lattice with the restriction
  `L'` and the kernel `K' ⊆ L'` of the central output. -/
  wires : Type
  [finW : Fintype wires]
  [decW : DecidableEq wires]
  L' : AddSubgroup (wires → ℤ)
  K' : AddSubgroup (wires → ℤ)
  hK : K' ≤ L'
  /-- **Étale parameters at zero on `l.T`** and the **designated group parameters** for recovering
  `Q` on the arc (trperiod 779–790, 981–992): both étale on one principal open
  `denA ≠ 0` at zero (they may agree). -/
  gA : ℕ
  uA : Fin gA → l.T.R
  vA : Fin gA → l.T.R
  denA : l.T.R
  hdenA : l.T.origin denA ≠ 0
  etaleU : ((algebraMap l.T.R (Localization.Away denA)).comp
    (MvPolynomial.aeval (R := k) uA).toRingHom).Etale
  etaleV : ((algebraMap l.T.R (Localization.Away denA)).comp
    (MvPolynomial.aeval (R := k) vA).toRingHom).Etale
  /-- **The étale torus chart `y′` of `B′`** on `U` (trperiod 389–395, 1098): the
  functions `yNum / hU^yPow` on the principal open of `B′` over `Cb`, units there, étale to the torus. -/
  yNum : Fin (2 * f.π.a) → MvPolynomial (ιG ⊕ Fin f.π.a) k
  yPow : ℕ
  yUnit : ∀ j, IsUnit (overFrac Cb g hU yNum yPow j)
  etaleY : (MvPolynomial.eval₂Hom ((algebraMap (MvPolynomial (Fin f.π.a) Cb.R)
      (Localization.Away (MvPolynomial.aeval (overCoords Cb g f.π.a) hU))).comp
      (algebraMap k (MvPolynomial (Fin f.π.a) Cb.R))) (overFrac Cb g hU yNum yPow)).Etale
  /-- **The torus functions `V = y′ ∘ (T₀ + l)`** (trperiod 445–452, 630–636): at the universal point of the principal open of `V` in `l.T`, the translate `T₀ + l` lies
  in the chart `Cb` (coordinates `xc`, `z`) over `U`, and the coordinates of `V` are `y′` there. -/
  Vy : TorusCharts.Values l.T (Fin (2 * f.π.a))
  tie : ∃ (xc : Cb.R →ₐ[k] Localization.Away Vy.den) (z : Fin f.π.a → Localization.Away Vy.den),
    l.φ.W.family.map xc sb.val + l.φ.W.family.ι _ z =
      l.φ.W.family.map (Algebra.ofId k _) T₀ +
        l.φ.W.family.map (IsScalarTower.toAlgHom k l.T.R (Localization.Away Vy.den))
          l.sectionAtZero.val ∧
    IsUnit (MvPolynomial.aeval (Sum.elim (xc ∘ g) z) hU) ∧
    ∀ j, ((Vy.coord j : (Localization.Away Vy.den)ˣ) : Localization.Away Vy.den) *
        MvPolynomial.aeval (Sum.elim (xc ∘ g) z) hU ^ yPow =
      MvPolynomial.aeval (Sum.elim (xc ∘ g) z) (yNum j)
  ιR : Type
  [finR : Fintype ιR]
  routes : ιR → MovingGates.Route S Unit
  ιT : Type
  [finT : Fintype ιT]
  tate : ιT → SeedFamily K₀
  nT : ℕ

attribute [instance] Spread.fin Spread.finR Spread.finT

namespace Spread

variable (G : Spread l)

/-- Coordinates of a point of `B′` over the chart: the chart point `x` and the vector values. -/
def coords (P : l.φ.W.family.B k) (x : G.Cb.R →ₐ[k] k) : G.ιG ⊕ Fin f.π.a → k :=
  Sum.elim (x ∘ G.g) (G.sb.values P)

/-- The lifts of `P` in the model at `σ = 0`, as centres under `toQ`: the pullback identity for
every coordinate, and `toQ` on the field of definition. -/
def LiftsAt (toQ : k →+* qbar) (P : l.φ.W.family.B k) : Set (G.S.A →+* qbar) :=
  {χ | χ G.σv = 0 ∧ χ.comp G.emb = toQ.comp (algebraMap G.K₀ k) ∧
    ∃ x : G.Cb.R →ₐ[k] k, G.Cb.point x = l.φ.W.family.π k P ∧
      ∀ c, χ (G.β c) = toQ (G.coords P x c)}

/-- `P` lies over the chosen open, and its lifts form the full fibre of `U′ → U`. -/
def Full (toQ : k →+* qbar) (P : l.φ.W.family.B k) : Prop :=
  (∃ x : G.Cb.R →ₐ[k] k, G.Cb.point x = l.φ.W.family.π k P ∧
      MvPolynomial.aeval (G.coords P x) G.hU ≠ 0) ∧
    (G.LiftsAt toQ P).Finite ∧ (G.LiftsAt toQ P).ncard = G.deg

/-- The common centre of a packet label: `T₀ + l(Q)` with `Q` the centre's division point. -/
def CommonFull {i q : ℕ} {Pkt : MarkedDraws.Packet r E D B W t i q}
    {Hl : D.ListOnOpen (fun z : Z => z.val) A.rate A.field A.exponent}
    (C : ∀ a : Pkt.Label, MarkedCentres.Centre Pkt a Hl) (a : Pkt.Label) : Prop :=
  G.Full (C a).ext.toQ (G.T₀ + PathReadings.sectionValue (C a))

/-- The marked chart of the addressed level at a lift. -/
structure AtLift (χ : G.S.A →+* qbar) where
  M : MarkedChart G.S
  centre : M.q = χ

end Spread

/-- **The sizes of one addressed schedule** (trwindow 200–225, trmean 138,
trchoice 351, trmark 272–300, trchoice 59–72, fxgrid 110): the window count `P = N_*/m_*`, the window
length `m_*`, the sample count `N_* = P m_*`, the cutoff `D_*` shared by the moving gates and the
stationary Tate preparation, and the cutoff `D_Tay` of the final scalar motions. -/
structure Sizes where
  P : ℕ
  mw : ℕ
  N : ℕ
  hN : N = P * mw
  [posP : NeZero P]
  [posN : NeZero N]
  Dstar : ℕ
  DTay : ℕ

/-- A joint marking at a marked chart: one marking along every fixed path, the same marking at a
shared vertex (the same centre and arc). -/
def Spread.JointMarking (G : Spread l) (M : MarkedChart G.S) : Type :=
  {γ : ∀ ir, (G.routes ir).Markings M G.U //
    ∀ ir ir' (v : Fin ((G.routes ir).n + 1)) (v' : Fin ((G.routes ir').n + 1)),
      (G.routes ir).centre v = (G.routes ir').centre v' →
      (G.routes ir).arc v = (G.routes ir').arc v' → (γ ir v).1 = (γ ir' v').1}

/-- **The skeleton at a centre** : the marked charts of the addressed
level at the lifts of `Pt`, the labels of the actual register, the shears of the paths and the
frame actions. -/
structure Skeleton (G : Spread l) (toQ : k →+* qbar) (Pt : l.φ.W.family.B k) where
  ch : ∀ χ ∈ G.LiftsAt toQ Pt, G.AtLift χ
  L : Type
  [finL : Fintype L]
  [decL : DecidableEq L]
  shear : ∀ χ (h : χ ∈ G.LiftsAt toQ Pt), G.JointMarking (ch χ h).M →
    ∀ ir : G.ιR, Fin ((G.routes ir).n + 1) → Equiv.Perm L
  ρ : ∀ χ (h : χ ∈ G.LiftsAt toQ Pt), (ch χ h).M.G → Equiv.Perm L
  hρ : ∀ χ h g g', ρ χ h (g * g') = ρ χ h g * ρ χ h g'

attribute [instance] Skeleton.finL Skeleton.decL Sizes.posP Sizes.posN

/-- The full joint fibre at `Pt`: a lift and a joint marking at the level's chart there. -/
def Skeleton.Fibre {G : Spread l} {toQ : k →+* qbar} {Pt : l.φ.W.family.B k}
    (sk : Skeleton G toQ Pt) : Type :=
  Σ χ : {χ // χ ∈ G.LiftsAt toQ Pt}, G.JointMarking (sk.ch χ.1 χ.2).M

/-- **The base of the moving argument of a list** (trperiod 808–819, 842–855, 989–993): on the common list the constant chart point of `Q_ϖ` from the centre; on the arc
the designated inverse of the designated entries `xs` of the arc of the stage, truncated at order `n`
(`n = k²`), with errors. -/
inductive MovingBase (G : Spread l) : Type
  | common (q : l.T.R →ₐ[k] k)
  | arc (n : ℕ) (xs : Fin G.gA → PowerSeries k)

/-- The arc lists. -/
def MovingBase.IsArc {G : Spread l} : MovingBase G → Prop
  | .common _ => False
  | .arc _ _ => True

/-- **The shared axes of a row** (trperiod 935–939, 981–1009, trchoice 6–10; blueprint Proof-Bands
§15): the `g` displacement axes `Δ`, the arc time `t` (of depth
`c_* k^a`; not the cusp, `σ` or the ramp), one error axis `e` for every ordinary scalar slot of `σ₀`
(group, horizontal, vertical; the designated group entries among them through `des`), and the `σ`
and cusp variables of the leaf gates, as variables of the row. -/
structure RowAxes (n : ℕ) (σ₀ J : Type) where
  Δ : Fin n → J
  t : J
  e : σ₀ → J
  des : Fin n → σ₀
  σ : J
  cusp : J

/-- The base point `Qb` of a list over `D`: the constant point `q` on the common list; on the arc
the point with reduction zero whose designated parameters are the truncated designated entries in
the arc variable `tA` plus the errors `eA`. -/
def MovingBase.Holds (G : Spread l) (toQ : k →+* qbar) {J' : Type} (tA : J') (eA : Fin G.gA → J')
    (Qb : l.T.R →ₐ[k] Formal toQ J') : MovingBase G → Prop
  | .common q => Qb = (Algebra.ofId k (Formal toQ J')).comp q
  | .arc n xs => (∀ x, MvPowerSeries.constantCoeff (Qb x : MvPowerSeries J' qbar) = toQ (l.T.origin x)) ∧
      ∀ j, (Qb (G.vA j) : MvPowerSeries J' qbar) =
        (∑ m ∈ Finset.range (n + 1),
          MvPowerSeries.C (toQ (PowerSeries.coeff m (xs j))) * MvPowerSeries.X tA ^ m) +
          MvPowerSeries.X (eA j)

open VolumeComparison PeriodBounds Puiseux HodgeBounds FourierGates in
/-- **The leaf gate of one point atom of a row with address `y`** (addendum (W1); trmark 126–150,
268–300; fxstart 47–80; trmean 205–222): the
lift and the joint marking are those of the row; one path `ir` of the joint marking with the shears,
labels and frame action of the skeleton; the substitution `sub` of the chart increments fitting the
root orders, renamed into `J` with the cusp root at `jc ≠ js`; the seed gates of a bounded list of
constant blocks with the same cusp root order and the same cutoff `D_*`; Fourier-pumped with `N_*`
samples and the cusp branch order `d`, with the identity on `R'`, reindexed to `P`, permuted by `τ`. -/
structure PointGate {G : Spread l} {toQ : k →+* qbar} {Pt : l.φ.W.family.B k}
    (sk : Skeleton G toQ Pt) (sz : Sizes) (y : sk.Fibre)
    (J K P : Type) [Fintype J] [Field K] [NumberField K] [Fintype P] [DecidableEq P]
    (eJ : J → ℕ+) (mb : MovingBase G) {σ₀ : Type} (ax : RowAxes G.gA σ₀ J) where
  ir : G.ιR
  C₁ : ℕ
  J' : Type
  [finJ' : Fintype J']
  [decJ' : DecidableEq J']
  sub : MovingGates.Subst G.U.Var J' qbar
  e' : J' → ℕ+
  w : MovingGates.Ink G.U.Var
  w' : MovingGates.Ink J'
  fits : sub.Fits (MovingGates.rootOrders (sk.ch y.1.1 y.1.2).M G.U) e' none w w'
  hsub : ∀ i z, ((y.2.1 ir) i).1 z ∈ sub.Rooted
  /-- The formal increment tuple at the lift (trmark 119–150, 226–231, trperiod 981–1009): a power series expansion of the chart at the lift `χ` (constant terms `χ`, the
  constants of `K₀` fixed), the coordinate `σ` going to the independent variable `σ` of the gate;
  the cusp and `σ` are kept, every étale coordinate `u (j+1)` is moved, by its increment. -/
  ξ : G.S.A →+* MvPowerSeries J' qbar
  hξ : ∀ f, MvPowerSeries.constantCoeff (ξ f) = y.1.1.1 f
  hξK : ∀ c, ξ (G.emb c) = MvPowerSeries.C (y.1.1.1 (G.emb c))
  hξσ : ξ (G.U.u 0) = MvPowerSeries.C (y.1.1.1 (G.U.u 0)) + MvPowerSeries.X (sub.ι (some 0))
  moved : sub.moved = Finset.univ.image (fun j : Fin G.U.g => (some j.succ : G.U.Var))
  incr : ∀ j : Fin G.U.g, sub.U (some j.succ) =
    MarkedCharts.sew J' qbar (ξ (G.U.u j.succ) - MvPowerSeries.C (y.1.1.1 (G.U.u j.succ)))
  tb : List (Σ t : G.ιT, SeedAt (G.tate t))
  len : tb.length ≤ G.nT
  seedRoot : ∀ b ∈ tb, b.2.M.e = (sk.ch y.1.1 y.1.2).M.e
  seedD : ∀ b ∈ tb, b.2.D = sz.Dstar
  seedCentre : ∀ b ∈ tb, b.2.M.q = toQ.comp (G.tate b.1).q₀
  ψM : J' ↪ J
  ψS : Unit ↪ J
  js : J
  jc : J
  hjs : js ≠ jc
  cuspM : ψM (sub.ι none) = jc
  /-- The chart variable `σ` of the substitution (`hξσ`) is renamed to the pump axis `js`
  (trwindow 209–217). -/
  sigmaM : ψM (sub.ι (some 0)) = js
  cuspS : ψS () = jc
  /-- The `σ` and cusp variables are those of the row (`ax.σ`, `ax.cusp`). -/
  hjsAx : js = ax.σ
  hjcAx : jc = ax.cusp
  roots : ∀ j', eJ (ψM j') = e' j'
  /-- **The moving argument** (trperiod 981–997; Proof-Displacement §2). The `g`
  axes `Δ`: new variables of the substitution, placed at the row's axes `ax.Δ` (the same axes on the
  two lists). -/
  Δ : Fin G.gA → J'
  hΔinj : Function.Injective Δ
  hΔnew : ∀ j, Δ j ∈ sub.new
  hΔr : ∀ j, ψM (Δ j) = ax.Δ j
  /-- The arc variable and the error variables of the designated entries (read on the arc only). -/
  tA : J'
  eA : Fin G.gA → J'
  /-- On the arc: `Δ`, `tA`, `eA` are jointly injective new variables, at the row's time and error
  axes (`tA` is the `t` of `midCentre` and of the pure `t` step). On the common list `t_*` is a
  constant and there are no `eA` axes. -/
  hArc : mb.IsArc → Function.Injective (Sum.elim Δ (Sum.elim (fun _ : Unit => tA) eA)) ∧
    tA ∈ sub.new ∧ (∀ j, eA j ∈ sub.new) ∧ ψM tA = ax.t ∧ ∀ j, ψM (eA j) = ax.e (ax.des j)
  /-- `ξ_A(Δ)`: the formal point of `l.T` with reduction zero and `u_j ↦ u_j(0) + Δ_j` (no
  reparametrization: it is determined by the étale parameters). -/
  δA : l.T.R →ₐ[k] Formal toQ J'
  hδ0 : ∀ x, MvPowerSeries.constantCoeff (δA x : MvPowerSeries J' qbar) = toQ (l.T.origin x)
  hδu : ∀ j, (δA (G.uA j) : MvPowerSeries J' qbar) =
    MvPowerSeries.C (toQ (l.T.origin (G.uA j))) + MvPowerSeries.X (Δ j)
  /-- The base point of the list. -/
  Qb : l.T.R →ₐ[k] Formal toQ J'
  hQb : mb.Holds G toQ tA eA Qb
  /-- The argument `Q + ξ_A(Δ)`, by the group law of `A` over `D`. -/
  xe : l.T.R →ₐ[k] Formal toQ J'
  hxe : (Projection.Geometry.target f.π.toProjector).map xe (Vertical.Family.chartPoint l.T) =
    (Projection.Geometry.target f.π.toProjector).map Qb (Vertical.Family.chartPoint l.T) +
      (Projection.Geometry.target f.π.toProjector).map δA (Vertical.Family.chartPoint l.T)
  /-- The moving point `Pe = T₀ + l(xe)` of `B′` over `D`: in the chart `Cb` with vector coordinates
  `zc`, over `U`, in the principal open of `V` (denominators invertible: nonzero constant terms). -/
  xc : G.Cb.R →ₐ[k] Formal toQ J'
  zc : Fin f.π.a → Formal toQ J'
  hPe : l.φ.W.family.map xc G.sb.val + l.φ.W.family.ι _ zc =
    l.φ.W.family.map (Algebra.ofId k (Formal toQ J')) G.T₀ +
      l.φ.W.family.map xe l.sectionAtZero.val
  hUe : IsUnit (MvPolynomial.aeval (Sum.elim (xc ∘ G.g) zc) G.hU)
  hden : IsUnit (xe G.Vy.den)
  /-- The coordinate test: `ξ` of the pulled back coordinates are the coordinates of `Pe`. -/
  hβ : ∀ c, ξ (G.β c) = (Sum.elim (xc ∘ G.g) zc c : MvPowerSeries J' qbar)
  d : ℕ
  [hd : NeZero d]
  hdc : d = (eJ jc : ℕ)
  φ : K →+* qbar
  ζ : K
  hζ : IsPrimitiveRoot ζ d
  R' : Type
  [finR' : Fintype R']
  [decR' : DecidableEq R']
  eM : Pump.Hub sz.N d ((sk.L × Bool × Fin sz.Dstar) × (seedTensor G.tate tb).1.X) × R' ≃ P
  τ : Equiv.Perm P

attribute [instance] PointGate.finJ' PointGate.decJ'

open VolumeComparison PeriodBounds Puiseux HodgeBounds FourierGates in
/-- The leaf gate of a `PointGate`, over `qbar`. -/
def PointGate.leaf {G : Spread l} {toQ : k →+* qbar} {Pt : l.φ.W.family.B k}
    {sk : Skeleton G toQ Pt} {sz : Sizes} {y : sk.Fibre}
    {J K P : Type} [Fintype J] [Field K] [NumberField K] [Fintype P] [DecidableEq P] {eJ : J → ℕ+}
    {mb : MovingBase G} {σ₀ : Type} {ax : RowAxes G.gA σ₀ J}
    (x : PointGate sk sz y J K P eJ mb ax) : Air J qbar P :=
  haveI := x.hd
  haveI := x.finR'
  haveI := x.decR'
  FullRows.leafGate x.js x.jc sz.N x.d x.φ x.hζ x.eM x.τ
    (FullRows.sampledOp x.ψM x.ψS
      (MovingGates.gate HahnSeries.C (sk.ρ y.1.1 y.1.2) sz.Dstar (x.C₁ * sz.Dstar) (sk.shear y.1.1 y.1.2 y.2 x.ir)
        fun i => MovingGates.substMarking x.sub ((y.2.1 x.ir) i).1 (x.hsub i))
      (seedTensor G.tate x.tb).2)

/-- The actual `y′` at the moving point, `V(xe) = y′(T₀ + l(Q + ξ_A(Δ)))` over `D` (`F.solves` over
`D`; TorusCharts/Values 35–53): the values for the scalar `y′` slots. -/
def PointGate.yMove {G : Spread l} {toQ : k →+* qbar} {Pt : l.φ.W.family.B k}
    {sk : Skeleton G toQ Pt} {sz : Sizes} {y : sk.Fibre}
    {J K P : Type} [Fintype J] [Field K] [NumberField K] [Fintype P] [DecidableEq P] {eJ : J → ℕ+}
    {mb : MovingBase G} {σ₀ : Type} {ax : RowAxes G.gA σ₀ J}
    (x : PointGate sk sz y J K P eJ mb ax) : Fin (2 * f.π.a) → Formal toQ x.J' :=
  G.Vy.atPoint x.xe x.hden

open VolumeComparison OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux

open scoped Classical in
/-- **The data of one marked full row** (`lem:compile5`, FullRows/Marked.lean): the port layout,
the placement addresses `I` of the point atoms and the references `J`, the instruction `u, v`, the
point gates, the preparation permutations `τ` of the references, the last gates, the present and
future ports of the window, the flags and the fill bounds. The sign and the threshold are supplied
by the menu entry. -/
structure RowData (L K : Type) [Fintype L] [Field K] [NumberField K] where
  M : OAI.NumberTheory.Transcendence.Schanuel.Presentation.PortLayout
  I : Type
  J : Type
  u : OAI.NumberTheory.Transcendence.Schanuel.Pairing.Term (FullRows.Atom I J)
  v : OAI.NumberTheory.Transcendence.Schanuel.Pairing.Term (FullRows.Atom I J)
  point : I → (FullRows.Block M L K)ˣ
  τ : J → Equiv.Perm M.port
  L₁ : (FullRows.Block M L K)ˣ
  L₂ : (FullRows.Block M L K)ˣ
  present : Set M.port
  future : Set M.port
  Y : Finset ℝ
  hY : Y.Nonempty
  C₁ : ℝ
  C₂ : ℝ

/-- The marked full row of `x` with sign `ε` and threshold `q`. -/
def RowData.mark {L K : Type} [Fintype L] [Field K] [NumberField K] (x : RowData L K) (ε : Bool)
    (q : ℝ) : FullRows.Mark L K :=
  FullRows.marked x.M x.u x.v x.point x.τ x.L₁ x.L₂ x.present x.future ε x.Y x.hY q x.C₁ x.C₂

/-- **The shape of a row**: everything of a row except its point and last gates (which live over the
variables and the field of its block), i.e. the projection forgetting budgets and the variable
family : the port layout, the instruction, the preparation permutations, the
window, the flags and the score bounds. -/
structure RowShape where
  M : OAI.NumberTheory.Transcendence.Schanuel.Presentation.PortLayout
  I : Type
  J : Type
  u : OAI.NumberTheory.Transcendence.Schanuel.Pairing.Term (FullRows.Atom I J)
  v : OAI.NumberTheory.Transcendence.Schanuel.Pairing.Term (FullRows.Atom I J)
  τ : J → Equiv.Perm M.port
  present : Set M.port
  future : Set M.port
  Y : Finset ℝ
  C₁ : ℝ
  C₂ : ℝ

/-- The shape of a row. -/
def RowData.shape {L K : Type} [Fintype L] [Field K] [NumberField K] (x : RowData L K) : RowShape :=
  ⟨x.M, x.I, x.J, x.u, x.v, x.τ, x.present, x.future, x.Y, x.C₁, x.C₂⟩

/-- The fill columns of a row of shape `sh`. -/
abbrev RowShape.Fill (sh : RowShape) : Type := FullRows.Cols sh.u sh.v ⊕ FullRows.Fills

/-- Move fills along an equality of shapes. -/
def moveFill {sh sh' : RowShape} {X : Type} (e : sh = sh') (w : sh.Fill → X) : sh'.Fill → X :=
  e ▸ w

/-- One block of marked rows for a `PriceRows.Suite` at scale `k`, cloud index `b` and replica `j`:
all data of `FullRows.suite` except the boundedness proof, the sign and the threshold. -/
structure SuiteData (k : ℝ) (b j : ℕ) where
  L : Type
  [fin : Fintype L]
  K : Type
  [field : Field K]
  [nf : NumberField K]
  e : L → ℕ+
  ι : K →+* qbar
  S : L → ℝ
  N : ℝ
  Z : ℝ
  one : 1 ≤ Z
  s : GrowthBudget K e
  t : GrowthBudget K e
  R : ℕ
  n : ℕ
  pos : 0 < n
  rows : Fin n → RowData L K

attribute [instance] SuiteData.fin SuiteData.field SuiteData.nf

/-- The suite `A` is the suite of the bounded marked rows of `D`, with sign `ε` and threshold `q`. -/
def SuiteData.Realizes {k : ℝ} {b j : ℕ} (D : SuiteData k b j) (hk : 2 ≤ k) (ε : Bool) (q : ℝ)
    (A : PriceRows.Suite hk b j) : Prop :=
  ∃ hm : ∀ a, ((D.rows a).mark ε q).Bounded (PriceRows.units hk b j) D.N D.S D.s D.t D.R,
    A = FullRows.suite hk b j D.ι D.S D.N D.Z D.one D.s D.t D.R D.pos (fun a => (D.rows a).mark ε q) hm

/-- The same rows without last gates: the negative rows of a common pair. -/
def SuiteData.deleteLast {κ : ℝ} {b j : ℕ} (S : SuiteData κ b j) : SuiteData κ b j :=
  { S with rows := fun a => { S.rows a with L₁ := 1, L₂ := 1 } }

/-- **Budgets, depths and variables of a block**: all of `SuiteData` except the rows. -/
structure Budget (k : ℝ) (b j : ℕ) where
  L : Type
  [fin : Fintype L]
  K : Type
  [field : Field K]
  [nf : NumberField K]
  e : L → ℕ+
  ι : K →+* qbar
  S : L → ℝ
  N : ℝ
  Z : ℝ
  one : 1 ≤ Z
  s : GrowthBudget K e
  t : GrowthBudget K e
  R : ℕ

attribute [instance] Budget.fin Budget.field Budget.nf

open scoped Classical in
/-- **The common internal rows of an H block** (trmean 205–222, trchoice 43–88): the rows of `S` with the same shapes (instructions, windows, flags, scores), with their own
budgets, depths and variables `B`, no last gates, and the point gates `pts`. -/
def SuiteData.rebudget {κ : ℝ} {b j : ℕ} (S : SuiteData κ b j) (B : Budget κ b j)
    (pts : ∀ a, (S.rows a).I → (FullRows.Block (S.rows a).M B.L B.K)ˣ) : SuiteData κ b j where
  L := B.L
  K := B.K
  e := B.e
  ι := B.ι
  S := B.S
  N := B.N
  Z := B.Z
  one := B.one
  s := B.s
  t := B.t
  R := B.R
  n := S.n
  pos := S.pos
  rows a :=
    { M := (S.rows a).M
      I := (S.rows a).I
      J := (S.rows a).J
      u := (S.rows a).u
      v := (S.rows a).v
      point := pts a
      τ := (S.rows a).τ
      L₁ := 1
      L₂ := 1
      present := (S.rows a).present
      future := (S.rows a).future
      Y := (S.rows a).Y
      hY := (S.rows a).hY
      C₁ := (S.rows a).C₁
      C₂ := (S.rows a).C₂ }

/-- A prescription of the paid menu: request, test, order, strike and alternative. -/
structure Presc (a d : ℕ) where
  ν : Request (2 * a) d
  test : LogBound.Test
  order : Bool
  q : ℝ
  alt : ℕ

/-- The same prescription in the forward order. -/
def Presc.fwd {a d : ℕ} (π : Presc a d) : Presc a d := { π with order := true }

/-- **The row in the order `o`** (trmean 8–17, 67–88, 135–180, flagpivot 43–109; blueprint
Proof-InternalSpecialization §5; `Reverse.flipFinite`, `Reverse.flipComplex`): for the reverse order
the terms, the upper bounds and the last gates in the other order; the leaf gates, the references,
the window and the flags stay. The scores of `canonicalScore` and the compiled matrices follow the
new order. -/
def RowData.orient {L K : Type} [Fintype L] [Field K] [NumberField K] (o : Bool) (x : RowData L K) :
    RowData L K :=
  { x with u := cond o x.u x.v, v := cond o x.v x.u, L₁ := cond o x.L₁ x.L₂, L₂ := cond o x.L₂ x.L₁,
           C₁ := cond o x.C₁ x.C₂, C₂ := cond o x.C₂ x.C₁ }

/-- The rows of a block in the order `o`. -/
def SuiteData.orient {κ : ℝ} {b j : ℕ} (o : Bool) (S : SuiteData κ b j) : SuiteData κ b j :=
  { S with rows := fun a => (S.rows a).orient o }

section Recipes

variable [NumberField f.π.F] [Algebra f.π.F ℂ] {place : Reverse.Place p}
  {Y : Roof qbar Set.univ} {pair : ThermalSamples.Pair p Y} {d : ℕ}
  {he : A.rate.exponent + A.exponent ≤ C₁} {hv : V.Fits B} {X : MarkedAgreement.Plan s c A}
  {Hl : D.ListOnOpen (fun z : Z => z.val) A.rate A.field A.exponent}
  {L : RationalRows.ListBound Hl (F.slots Z f.π.a)} {U₀ : ℕ → MarkedSelection.Opens D}


open scoped Classical in
open VolumeComparison PeriodBounds Puiseux HodgeBounds FourierGates Groups in
/-- **The rows of a block at a skeleton and addresses** : a finite full joint fibre with the same number of joint markings over
every lift; the addresses map the rows onto `fibre × Fin P` with the same number of rows over every
point (the full uniform list); ONE register `X` and, for every row, a bank identification
`rb : Fin (P·m_*) × X ≃ port` carrying the present and future ports of the row to the present and
future belt coordinates of its window (`FullRows.presentSet`, `futureSet`; FullRows/WindowFills); every
point gate of a row is, over `qbar`, the leaf gate at the address of that row, with its hub
identification the bank identification on the sample coordinates (`N_* = P m_*`), and its `y′`
values `yMove`, sewn and renamed into the row ring, the values `Yrow` at the joint fibre point
(trperiod 985–997) used by the last gate; at the positive
sign (in the forward order) both last gates are the replications `1_belt ⊗ T_b` on the same bank, of
register gates depending only on the joint fibre point (`compiled_plus_eq_marked` hT₁ hT₂): the moving object's actual last gate with cutoff `D_Tay` (the arc transports iff `arc`, at
the row's arc time) and the reference permutation; at the negative sign there are no final changes. -/
def RowsAt (G : Spread l) {toQ : k →+* qbar} {Pt : l.φ.W.family.B k} (sk : Skeleton G toQ Pt)
    (sz : Sizes) (sign arc : Bool) {κ : ℝ} {b j : ℕ} (S : SuiteData κ b j) (mb : MovingBase G)
    {σ₀ : Type} (ax : RowAxes G.gA σ₀ S.L) (addr : Fin S.n → sk.Fibre × Fin sz.P) {Zs : MarkedWires.Systems}
    {Kb : Region} {dJ R₀J : ℕ} (jc : JChoice Zs Kb σ₀ (2 * f.π.a) dJ R₀J) (θ : k) : Prop :=
  Finite sk.Fibre ∧
    (∃ c : ℕ, ∀ χ h, Nat.card (G.JointMarking (sk.ch χ h).M) = c) ∧
    (∃ rep : ℕ, 0 < rep ∧ ∀ yy, Nat.card {r // addr r = yy} = rep) ∧
    ∃ (X : Type) (_ : Fintype X) (_ : DecidableEq X)
      (rb : ∀ idx : Fin S.n, Fin (sz.P * sz.mw) × X ≃ (S.rows idx).M.port)
      (Yrow : sk.Fibre → Fin (2 * f.π.a) → Puiseux S.L qbar),
    (∀ idx : Fin S.n,
      (S.rows idx).present = rb idx '' {x | x.1 ∈ Set.range
        (OAI.NumberTheory.Transcendence.Schanuel.Window.port (addr idx).2 sz.mw)} ∧
      (S.rows idx).future = rb idx '' {x | x.1 ∈ Set.range
          (OAI.NumberTheory.Transcendence.Schanuel.Window.seat (addr idx).2 sz.mw) ∧
        x.1 ∉ Set.range (OAI.NumberTheory.Transcendence.Schanuel.Window.port (addr idx).2 sz.mw)}) ∧
    (∀ (idx : Fin S.n) (ι : (S.rows idx).I),
      ∃ x : PointGate sk sz (addr idx).1 S.L S.K (S.rows idx).M.port S.e mb ax,
        x.φ = S.ι ∧ upU S.ι ((S.rows idx).point ι) = x.leaf ∧
        (∀ j, Puiseux.rename x.ψM (MarkedCharts.sew x.J' qbar (x.yMove j)) = Yrow (addr idx).1 j) ∧
        ∃ eY : (Fin x.d × ((sk.L × Bool × Fin sz.Dstar) × (seedTensor G.tate x.tb).1.X)) × x.R' ≃ X,
          ∀ h dd yy r', x.eM ((h, dd, yy), r') = rb idx (finCongr sz.hN h, eY ((dd, yy), r'))) ∧
    (sign = true → jc.Dt = sz.DTay ∧
      ∃ (T₁ T₂ : sk.Fibre → Air S.L qbar X),
        (∀ y, (∃ (Sr H : Type) (_ : Fintype Sr) (_ : DecidableEq Sr) (_ : Fintype H)
            (_ : DecidableEq H), LastGateOf (S := Sr) (H := H) S.ι jc S.e arc ax.t (toQ θ)
              (Yrow y) (T₁ y)) ∧
          RefGateOf (T₂ y)) ∧
        ∀ idx : Fin S.n,
          upU S.ι (S.rows idx).L₁ =
            glReindex (rb idx) (glTens ((1 : Air S.L qbar (Fin (sz.P * sz.mw))), T₁ (addr idx).1)) ∧
          upU S.ι (S.rows idx).L₂ =
            glReindex (rb idx) (glTens ((1 : Air S.L qbar (Fin (sz.P * sz.mw))), T₂ (addr idx).1))) ∧
    (sign = false → ∀ idx : Fin S.n, (S.rows idx).L₁ = 1 ∧ (S.rows idx).L₂ = 1)

/-- The rows of a block are realized at `Pt` with the moving base `mb`: some skeleton, axes and
addresses. -/
def RowsRealized (G : Spread l) (toQ : k →+* qbar) (Pt : l.φ.W.family.B k) (sz : Sizes)
    (sign arc : Bool) {κ : ℝ} {b j : ℕ} (S : SuiteData κ b j) (mb : MovingBase G) (σ₀ : Type)
    {Zs : MarkedWires.Systems} {Kb : Region} {dJ R₀J : ℕ} (jc : JChoice Zs Kb σ₀ (2 * f.π.a) dJ R₀J)
    (θ : k) : Prop :=
  ∃ (sk : Skeleton G toQ Pt) (ax : RowAxes G.gA σ₀ S.L) (addr : Fin S.n → sk.Fibre × Fin sz.P),
    RowsAt G sk sz sign arc S mb ax addr jc θ

open scoped Classical in
/-- **The H rows** (trmark 119–150, trmean 205–222, 270–274):
the H lead rows `S` at the lifts of `T₀`, with arc last gates; the common internal rows
`S.rebudget B pts` (same shapes, own budgets, depths and variables, no last gates) with the point
gates `pts` at the lifts of `T₀ + l(Q)`, at the addresses carried by a bijection of the two full
fibres (the formal numbering); the point gates of the two rows at an atom share the path, the
increment bound, the seeds, the cusp branch order and the port permutation. -/
def HRealized (G : Spread l) (toQ : k →+* qbar) (Pt : l.φ.W.family.B k) (sz : Sizes)
    {κ : ℝ} {b j : ℕ} (S : SuiteData κ b j) (B : Budget κ b j)
    (pts : ∀ a, (S.rows a).I → (FullRows.Block (S.rows a).M B.L B.K)ˣ) (q : l.T.R →ₐ[k] k)
    (na : ℕ) (xs : Fin G.gA → PowerSeries k) {Zs : MarkedWires.Systems} {Kb : Region} {dJ R₀J : ℕ}
    {σ₀ : Type} (jc : JChoice Zs Kb σ₀ (2 * f.π.a) dJ R₀J) (θ : k) (axS : RowAxes G.gA σ₀ S.L)
    (axB : RowAxes G.gA σ₀ B.L) :
    Prop :=
  ∃ (sk : Skeleton G toQ G.T₀) (sk' : Skeleton G toQ Pt) (addr : Fin S.n → sk.Fibre × Fin sz.P)
    (β : sk.Fibre ≃ sk'.Fibre),
    RowsAt G sk sz true true S (.arc na xs) axS addr jc θ ∧
    RowsAt G sk' sz false false (S.rebudget B pts) (.common q) axB
      (fun idx => (β (addr idx).1, (addr idx).2)) jc θ ∧
    ∀ (idx : Fin S.n) (ι : (S.rows idx).I),
      ∃ (x : PointGate sk sz (addr idx).1 S.L S.K (S.rows idx).M.port S.e (.arc na xs) axS)
        (x' : PointGate sk' sz (β (addr idx).1) B.L B.K (S.rows idx).M.port B.e (.common q) axB),
        x.φ = S.ι ∧ upU S.ι ((S.rows idx).point ι) = x.leaf ∧
        x'.φ = B.ι ∧ upU B.ι (pts idx ι) = x'.leaf ∧
        x.ir = x'.ir ∧ x.C₁ = x'.C₁ ∧ x.tb = x'.tb ∧ x.d = x'.d ∧ x.τ = x'.τ

open scoped Classical in
open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights
  OAI.NumberTheory.Transcendence.VolumeComparison.PriceSelection in
/-- **The specialized identity at `p` for H, at one actual tuple** (trmark 136–145, trmean 205–222,
270–274, trchoice 76–88, trperiod 985–997; SignedSamples/Cap.lean `specialized_le`): at the embedding `z₀.1` of a successful sample, the values `x` and
depths `Warc` of the arc variables `arcV`, which contain the time axis and all error axes of the row
(and neither `Δ`, `σ` nor the cusp), with no poles on the error axes and zero slope at `t` at `p`;
`lam` maps the other variables to the shared axes with the same root orders and the same depths, and
`Δ`, `σ`, the cusp to the internal ones; a bijection `γ` of the rows preserving their shapes (the
actual evaluation matching, uniform on the disk). For every allowed shared tuple of the common
internal rows (every receiver test `g` of their suite) and every price at that embedding, with the
depths `W_g` equal to `Warc` on `arcV` and to the depths of `g` through `lam` elsewhere: the arc depth
condition holds at `A = w(u)` (later at `t`, rounded elsewhere), the tuple equal to `x` on `arcV` and
to the shared tuple through `lam` elsewhere is `Inside` the depths `W_g` (the tuple at which the
positive cap is applied), and the arc's original negative row `v` (the lead row without last gates,
in the order `o`) at this tuple, with the fills of `g` at `γ v`, has the value of the common internal
row `γ v`. On the time axis `x` is an `e_t`-th root of `θ` at the selected embedding (`θc`), on
the error axes `e`-th roots of the actual corrections `corr` (trperiod 842–855, 985–997), both through `glaze` of the local price
extension of the pool (as in `Fountain.swirl`), the roots taken downstairs in `ℂ_p`: `θp` is the
image of `θ` under the receiver embedding, of norm in `(0, 1)`, the arc depth of the time is
`T_* = −log ‖θp‖` and its shared depth `c_* w(u)` with `0 < c_* < T_*`. The local row obligations
of `SignedSamples.specialized_le` at this embedding (PriceBounds/Pointwise 32,
trchoice 56–60, 76–88): `T_* − c_* ≤ G`, the time pole `m_t / e_t ≤ k T`, every other axis
`Axis G k^{6·upper} k^σ h_j S_j`, and the offset `b ≤ C + G (D k^{6·upper} + log 2D)`. -/
def HSpecAt [HasFullValueGroup] (c : RowLaws.Parameters) (pool : Fountain p) (u : c.Λ) {κ : ℝ}
    (hk : 2 ≤ κ) {b j : ℕ} (o : Bool) (S : SuiteData κ b j) (B : Budget κ b j)
    (pts : ∀ a, (S.rows a).I → (FullRows.Block (S.rows a).M B.L B.K)ˣ) (q : ℝ)
    (z₀ : VolumeComparison.Slip qbar (JointSampling.prime p) (c.charge b u)) {nΔ : ℕ} {σ₀ : Type}
    (axS : RowAxes nΔ σ₀ S.L) (axB : RowAxes nΔ σ₀ B.L) (θp : ℂ_[p]) (corr : σ₀ → ℂ_[p])
    (Bd : Scales.Band) (σ G Dst Tt Ck : ℝ) : Prop :=
  0 < ‖θp‖ ∧ ‖θp‖ < 1 ∧
  ∃ (arcV : Set S.L) (xr : S.L → ℂ_[p]) (Warc : S.L → ℝ) (lam : S.L → B.L),
    axS.t ∈ arcV ∧ (∀ i, axS.e i ∈ arcV) ∧ (∀ i, axS.Δ i ∉ arcV) ∧ axS.σ ∉ arcV ∧ axS.cusp ∉ arcV ∧
    xr axS.t ^ (S.e axS.t : ℕ) = θp ∧ (∀ i, xr (axS.e i) ^ (S.e (axS.e i) : ℕ) = corr i) ∧
    Warc axS.t = -Real.log ‖θp‖ ∧
    (∃ cS : ℝ, 0 < cS ∧ cS < -Real.log ‖θp‖ ∧ S.S axS.t = cS * c.weight u ∧
      -Real.log ‖θp‖ - cS ≤ G) ∧
    (((FullRows.blockBudget S.s S.t S.R).m axS.t : ℤ) : ℝ) / ((S.e axS.t : ℕ) : ℝ) ≤ κ * Tt ∧
    (∀ jv, jv ≠ axS.t → PriceBounds.Axis G (PriceBounds.ordinary Bd κ) (κ ^ σ)
      ((FullRows.blockBudget S.s S.t S.R).h (JointSampling.prime p) (z₀.1.comp S.ι) jv) (S.S jv)) ∧
    (FullRows.blockBudget S.s S.t S.R).b (JointSampling.prime p) (z₀.1.comp S.ι) ≤
      Ck + G * (Dst * PriceBounds.ordinary Bd κ + Real.log (2 * Dst)) ∧
    (∀ i, (FullRows.blockBudget S.s S.t S.R).m (axS.e i) = 0) ∧
    (FullRows.blockBudget S.s S.t S.R).h (JointSampling.prime p) (z₀.1.comp S.ι) axS.t = 0 ∧
    (∀ i, i ∉ arcV → B.e (lam i) = S.e i ∧ B.S (lam i) = S.S i) ∧ (∀ i, lam (axS.Δ i) = axB.Δ i) ∧
    lam axS.σ = axB.σ ∧ lam axS.cusp = axB.cusp ∧
    ∃ (γ : Fin S.n ≃ Fin S.n)
      (hγ : ∀ v, ((S.orient o).rows (γ v)).shape = ((S.orient o).rows v).shape),
    ∀ (hm : ∀ a, ((((S.rebudget B pts).orient o).rows a).mark false q).Bounded
        (PriceRows.units hk b j) B.N B.S B.s B.t B.R)
      (g : PriceRows.FrostTest c (FullRows.suite hk b j B.ι B.S B.N B.Z B.one B.s B.t B.R S.pos
        (fun a => (((S.rebudget B pts).orient o).rows a).mark false q) hm) pool u)
      (zS : VolumeComparison.Slip qbar (JointSampling.prime p) (c.charge b u)), zS.1 = z₀.1 →
      RowMean.ArcDepth (PriceRows.units hk b j) S.S
          (fun jv => if jv ∈ arcV then Warc jv else g.W (lam jv)) axS.t (c.weight u) ∧
      OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux.Inside S.e
          (FullRows.blockBudget S.s S.t S.R).m
          (fun jv => if jv ∈ arcV then Warc jv else g.W (lam jv))
          (fun jv => if jv ∈ arcV then VolumeComparison.glaze pool.deluge.lift (xr jv) else pool.swirl g.slot g.wind g.x (lam jv)) ∧
      ∀ v : Fin S.n,
        (((S.orient o).deleteLast.rows v).mark false q).test.ice S.ι ⟨p, Fact.out⟩ pool.deluge.lift
            (fun jv => if jv ∈ arcV then VolumeComparison.glaze pool.deluge.lift (xr jv) else pool.swirl g.slot g.wind g.x (lam jv))
            (pool.deluge.ι ∘ moveFill (hγ v) (g.w (γ v))) zS =
          ((((S.rebudget B pts).orient o).rows (γ v)).mark false q).test.ice B.ι ⟨p, Fact.out⟩
            pool.deluge.lift (pool.swirl g.slot g.wind g.x) (pool.deluge.ι ∘ g.w (γ v)) zS

/-- Every row of `S` has the weight `W = #Rows · P` (Output/Price.lean). -/
def SuiteData.Weighs {κ : ℝ} {b j : ℕ} (S : SuiteData κ b j) (W : ℝ) (P : ℕ) : Prop :=
  ∀ idx : Fin S.n, W = Output.Family.weight (S.rows idx).u (S.rows idx).v (P : ℝ)

/-- **The scores of `S` are on the grid** (PriceRows/Scores 214–221, `scored_frost_square`): every column score (label scores and both fills) of every marked row of `S` at the threshold
`q`, in either sign, is a rational multiple of `w · log p`. -/
def SuiteData.OnGrid {κ : ℝ} {b j : ℕ} (S : SuiteData κ b j) (p : ℕ) (q w : ℝ) : Prop :=
  ∀ (idx : Fin S.n) (ε : Bool) col, ∃ r : ℚ, ((S.rows idx).mark ε q).score col = r * w * Real.log p

/-- **The recipe of the lists** (§23.8; trchoice 40–88, trmean 8–34, 205–222): the menus of
prescriptions, the strike grids of bounded size, the weights `#Rows · P`, the common counts, the sizes
of the schedules, the uniform tail laws, the strike steps, the arc entries of each stage and the marked
rows of every prescription. -/
structure Recipe (G : Spread l)
    (w : ∀ j, MarkedSelection.Working (OrdinaryLevels.refineOpens X Hl (U₀ j))) where
  menu : ℕ → ℕ → ℕ → Finset (Presc f.π.a d)
  /-- The strike grid at each precision, packet stage and replica, of bounded size. -/
  Q : ℕ → ℕ → ℕ → Finset ℝ
  Qn : ℕ
  alts : ℕ → ℕ → ℕ → Finset ℕ
  /-- The weight of each entry (`#Rows · P`), by precision, stage, replica, entry and cloud index. -/
  W : ℕ → ℕ → ℕ → Presc f.π.a d → ℕ → ℝ
  /-- **The common count** of each request (MarkedCatalogue/Display 121–131,
  OperandTests/Register 24–48, OperandTests/Phase 65–80): the length of the readings
  (`Reports.length`, the one `Addresses.size ν = g.arc.n`) and the number of rows of every block, for
  all five tests, both orders and every strike, by precision, stage, replica and cloud index. -/
  count : ℕ → ℕ → ℕ → ℕ → Request (2 * f.π.a) d → ℕ
  /-- The sizes of each addressed schedule. -/
  sizes : ℕ → ℕ → ℕ → ℕ → Presc f.π.a d → Sizes
  e₀ : ℝ
  M : ℕ
  /-- The fixed uniform tail laws of the paid comparisons (trchoice 352–367). -/
  ιA : Type
  [finA : Finite ιA]
  tails : ιA → Volume.Decay
  /-- The strike step of each grid: `Q = {i h | i ≤ ⌊M/h⌋}`. -/
  h : ℕ → ℕ → ℕ → ℝ
  /-- The arcs of each stage `i` in every ordinary scalar slot (trperiod 808–819, 842–855, 935–939): one arc per stage and slot, from the actual small division at that
  stage. -/
  xArc : ℕ → Division.Slots Z Z f.π.a → PowerSeries k
  marks : ∀ (j i m n : ℕ) (_ : Presc f.π.a d)
    (Pkt : MarkedDraws.Packet r E D B (OrdinaryLevels.refineOpens X Hl (U₀ j)).W t i (w j).w.q)
    (_ : ∀ a : Pkt.Label, MarkedCentres.Centre Pkt a Hl) (_ : Pkt.Label) (_ : Bool),
    SuiteData (r.round.k i : ℝ) n m

end Recipes

end

end SectionConjecture.LogBound.TorusSelection

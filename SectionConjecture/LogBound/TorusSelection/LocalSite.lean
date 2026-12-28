import SectionConjecture.LogBound.TorusSelection.GateTasks
import SectionConjecture.LogBound.TorusExpansion.ArcSources
import SectionConjecture.LogBound.TorusSelection.ArcCharts
import SectionConjecture.LogBound.InverseChart.UniformGerm
import SectionConjecture.LogBound.TorusExpansion.PricedRecords
import SectionConjecture.LogBound.TraceCharts.Perturbation
import SectionConjecture.LogBound.TorusExpansion.PairPrice
import SectionConjecture.LogBound.TraceCharts.SeedLines
import SectionConjecture.LogBound.TorusCharts.SeedPaths

/-!
# The local site of the gate assembly

Doubt 13 of #3672, `Certificates.localTask` of `Coverage.assemble` for #2098.
Trmark 193–220 and trperiod 981–1013. The order of choices is time and tolerance,
then `X` and `η`, every admissible disk and patch, a tail of `J`, one `N`
and `H`, then every admissible multiple, data and level condition.

* Before the disk: the Extra, the field `K₀` and the arc source `S` of
  `ArcChart.exists_for_with_series` for the arc chart `C` fixed by Prefix, so that
  `S` is `C.source a ha` (the inverse, order and primitive of `C`, which give the
  Lie frame of the flag, with Local's clearing factor `a`), a perturbation chart, and the mixed patch with its
  right data from `Perturbation.exists_data` for `ν = S.b` and the denominator
  of the common pullback `r.P` of all seeds.
* `X` contains `V.den`, the denominator `d₂` of the tower, `e.Y` and the
  prepared patch ball. `η` is below `‖d₂(0)‖`, the uniform separation
  radius of `S.b`, `V.limit` and the patch radius. The bound of
  `actual_disks` then holds on every admissible disk (`den_bound`).
* After `J`: `Q`, `A` with `S.Matches A` and `A.Centered`, then one order
  above the thresholds of every seed: `pair_priced_at_of_dvd` (price radius `z.δ`,
  root norm of `Q.rule.t`) and the packet menus of the seed, and of
  `priced_records` and `corrected` (`L = 0`), with `ε = γ / 16` and
  `δ′ = γ / 32`. One real price depth `R₀'` dominates the depths of all seeds
  (`orderedPairPrices_mono`) and is distinct from the natural `R₀`. The prices
  hold at every common root order `e` with `card G ∣ e ∣ C₀ * 2 ^ a`.

`η`, the tail of `J`, `N` and `H` are common to the finite family of seeds.
Each seed brings its line on its restriction `r.atSeed t` of one joint cover and
its frames, of any rank (`SeedLines`, `SeedLines.Frames`; the Prefix realization
supplies them). The pair prices use the line's spread at the bottom frame level
with its named cusp (`seedSpread`). The packet menus of seeds of any rank are a
named input `Menus` with their thresholds, until they are proved.
-/
set_option autoImplicit false

namespace SectionConjecture.LogBound.TorusSelection

noncomputable section

open SAV IntermediateField Filter Topology
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV Marking AffinePackets Fibres SmallDivision
open Counterexample.Coordinates.Prepared

attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Algebra.IsAlgebraic ℚ k] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {l : o.Charts f.π.toProjector}

open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open Counterexample.Original.Charts
open AV.Local Vertical.Coefficients RowAssembly
open Counterexample Counterexample.Coordinates
open MarkedSelection TorusCharts MarkedTransfer Vertical Division

namespace Coverage

open TorusLevels OAI.NumberTheory.Transcendence.Groups
open scoped Classical

variable {e : Setup l}

variable {a : StageAt e} {u : RegisterAt a}

open TorusExpansion TorusSamples

omit [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k] in
/-- The denominator bound of `actual_disks`, for every disk containing the denominator and of
radius below the norm of its value at the origin. -/
theorem den_bound {σ : Type} {u : σ → l.T.R} (T : Division.Tower l.sectionAtZero u)
    {B : Disk l.T ℂ_[p]} (hd : MvPolynomial.aeval u T.law.den ∈ B.s)
    (hr : B.r < ‖l.T.atZero ℂ_[p] (MvPolynomial.aeval u T.law.den)‖) (w : B.Point) :
    ‖l.T.atZero ℂ_[p] (MvPolynomial.aeval u T.law.den)‖ ≤
      ‖MvPolynomial.aeval (w.val ∘ u) T.law.den‖ := by
  set d := MvPolynomial.aeval u T.law.den
  have he : w.val d = MvPolynomial.aeval (w.val ∘ u) T.law.den := by
    unfold d
    rw [MvPolynomial.comp_aeval_apply]
    rfl
  rw [← he]
  have hm : ‖l.T.atZero ℂ_[p] d - w.val d‖ < ‖l.T.atZero ℂ_[p] d‖ := by
    rw [norm_sub_rev]
    exact (w.property d hd).trans_lt hr
  have hmax := IsUltrametricDist.norm_add_le_max (w.val d) (l.T.atZero ℂ_[p] d - w.val d)
  rw [add_sub_cancel] at hmax
  rcases le_max_iff.mp hmax with h₁ | h₁
  · exact h₁
  · exact absurd h₁ (not_le.mpr hm)

omit [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k] in
/-- The denominator does not vanish at the origin. -/
theorem den_pos {σ : Type} {u : σ → l.T.R} (T : Division.Tower l.sectionAtZero u) :
    0 < ‖l.T.atZero ℂ_[p] (MvPolynomial.aeval u T.law.den)‖ := by
  have h : l.T.origin (MvPolynomial.aeval u T.law.den) ≠ 0 := by
    rw [MvPolynomial.comp_aeval_apply]
    exact T.computes.zero
  rw [OriginChart.atZero, AlgHom.comp_apply, norm_pos_iff, ne_eq,
    map_eq_zero_iff (Algebra.ofId k ℂ_[p]) (Algebra.ofId k ℂ_[p]).injective]
  exact h

open Projection.Geometry Vertical.Family LocalSplitting.Receiver in
attribute [local instance] PairPatch.ring PairPatch.alg in
/-- Draft site certificate: the witnesses chosen by `Local`. -/
structure SiteCert (dc : l.T.R) (z : LocalAt u) where
  E : RationalRows.Extra (u.F.slots e.Y f.π.a)
  K₀ : IntermediateField ℚ k
  hK : e.A.field ⊔ E.ground.field ≤ K₀
  fin : FiniteDimensional ℚ K₀
  S : ArcSource l (fun y : e.Y => y.val)
  Dp : TraceCharts.Perturbation f.π.toProjector
  pe : S.b.J ≃ Fin f.π.a
  patch : PairPatch l.T dc ((fun y : e.Y => y.val) ∘ S.b.index) S.b.coord
  imm : AlgebraicGeometry.IsOpenImmersion (Pullback.pairMap l.T patch.left patch.right)
  pv : Dp.W.R →ₐ[k] patch.A
  right : patch.RightData
  hv₀ : patch.atOrigin.comp pv = Dp.W.origin
  hvp : (target f.π.toProjector).map pv (chartPoint Dp.W) =
    (target f.π.toProjector).map patch.right (chartPoint l.T)
  hargs : ∀ i, right.args (.inr i) = pv (Dp.params (pe i))
  Q : ArcInput (Reserved.points (Slots e.Y e.Y f.π.a) (Fin (2 * f.π.a))) K₀ z.J a.R₀
  A : OnTower Q.ground z.hv z.hw (fun y : e.Y => y.val) S.b (S.a ^ 2)
  hm : S.Matches A
  centered : A.Centered
  mem : ∀ i : e.Y, (i : l.T.R) ∈ z.B.s
  patch_s : e.A.patch.ball.s ⊆ z.B.s
  patch_r : z.B.r < e.A.patch.ball.r
  sep : z.B.r ≤ (S.b.uniform_eq e.gen ℂ_[p]).choose
  den : ∀ w : z.B.Point,
    ‖l.T.atZero ℂ_[p] (MvPolynomial.aeval (fun y : e.Y => y.val) e.T.law.den)‖ ≤
      ‖MvPolynomial.aeval (w.val ∘ fun y : e.Y => y.val) e.T.law.den‖
  R₀' : ℝ
  L : ℝ
  ε : ℝ
  δ' : ℝ
  hδ' : 0 < δ'
  hlt : δ' < ε
  hε : ε < 1
  hγ : ε < a.r.window.γ / 8
  ord : ℕ
  hL : L ≤ ord * Real.log p
  Y : Interpolation A ord z.data
  tail : ∀ᶠ h : ℝ in atTop, ∀ n, Y.CorrectsAt n R₀' h ε δ'
  priced : ∀ {E : IntermediateField f.π.F ℂ_[p]} {D : z.s.Ring c} {W : Set (D.S → ℂ_[p])}
      {H : D.ListOnOpen (fun y : e.Y => y.val) e.A.rate e.A.field e.A.exponent}
      (X : MarkedAgreement.Plan z.s c e.A), X.Included E → W ⊆ X.guard D →
      TorusCharts.Contains E Q.ground.F →
      ∀ᶠ i in atTop, Y.Priced (a.r.level i) (a.r.round.k i) ∧
        ∀ {t q : ℕ} (P : MarkedDraws.Packet a.r E D z.B W t i q)
          (C : ∀ b : P.Label, MarkedCentres.Centre P b H),
          Y.CorrectsRecords (P := P) (H := H) R₀' δ' C

section Seeds

open OAI.NumberTheory.Transcendence.Arith
open Marking AGp.Mark JointPlan PeriodBoxes Sampling
open TraceCharts
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open Polynomial MarkedCentres
open TorusCharts MarkedCharts LevelTorsors LegendreBlock
open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily Transport
open LocalSplitting Receiver Receiver.Pullback
attribute [local instance] PairPatch.ring PairPatch.alg
attribute [local instance] PairPatch.RightData.ring PairPatch.RightData.alg

omit [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k] in
/-- The common root bound holds from some order on, for any price depth. -/
theorem root_threshold {ρ : ℝ} (hρ : ρ < 1) (R : ℝ) :
    ∃ t₀ : ℕ, ∀ t ≥ t₀, Real.exp (-(t * Real.log p)) * (1 - ρ)⁻¹ ≤ Real.exp (-R) / 2 := by
  have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hlog : 0 < Real.log p := Real.log_pos hp
  have h1 : 0 < 1 - ρ := by linarith
  set c := Real.exp (-R) / 2 * (1 - ρ) with hc
  have hc0 : 0 < c := by positivity
  refine ⟨⌈-Real.log c / Real.log p⌉₊, fun t ht => ?_⟩
  have ht' : -Real.log c / Real.log p ≤ t := (Nat.le_ceil _).trans (by exact_mod_cast ht)
  have h2 : -Real.log c ≤ t * Real.log p := by rwa [div_le_iff₀ hlog] at ht'
  have h3 : Real.exp (-(t * Real.log p)) ≤ c :=
    (Real.exp_le_exp.mpr (by linarith)).trans_eq (Real.exp_log hc0)
  calc Real.exp (-(t * Real.log p)) * (1 - ρ)⁻¹ ≤ c * (1 - ρ)⁻¹ :=
        mul_le_mul_of_nonneg_right h3 (inv_nonneg.mpr h1.le)
    _ = Real.exp (-R) / 2 := by rw [hc, mul_assoc, mul_inv_cancel₀ h1.ne', mul_one]

variable {nᵣ Nᵣ : ℕ} {Vᵣ : Universal (Projection.Geometry.target f.π.toProjector) nᵣ}
  {Uᵣ : ScalarOpen Vᵣ.family}
  {Kᵣ Lᵣ : Type} [Field Kᵣ] [Field Lᵣ] [Algebra (MvPolynomial (Fin nᵣ) Uᵣ.C.R) Kᵣ]
  [Algebra Kᵣ Lᵣ] {Bᵣ : TorusCharts.Centre Uᵣ Nᵣ Kᵣ Lᵣ}
  {ϑ : Type} {Jᵣ Iᵣ Hᵣ : ϑ → Type} {Dᵣ : ∀ t, Bᵣ.Paths (Jᵣ t) (Iᵣ t) (Hᵣ t)}
  {σᵣ : k →+* ℂ} {sᵣ : Vᵣ.family.Normalized l.T} {ιᵣ : Type} {zᵣ : ιᵣ → l.T.R}

variable {Λ : Type}

/-- **The bottom spread of one seed.** Its line over the seed's cover `r.atSeed t` at the
bottom frame level, with the named cusp of the line as the hole of the pair prices. All
seeds share the pullback `r.P`. -/
abbrev seedSpread {r : (Centre.Paths.jointPaths Dᵣ).OnCover sᵣ zᵣ σᵣ} (Ls : SeedLines r)
    (F : Ls.Frames Λ) (t : ϑ) :=
  (Ls.line t).spread ((F.frames t).level 1)

/-- The packet menus of the seeds at an order, for one mixed chart: a named input of the
site until the menus of seeds of any rank exist. -/
abbrev SeedMenus (r : (Centre.Paths.jointPaths Dᵣ).OnCover sᵣ zᵣ σᵣ) :=
  ϑ → ∀ (ν : InverseChart.Parameters l.T.origin (fun g : e.Y => g.val))
    (patch : PairPatch l.T r.P.d ((fun g : e.Y => g.val) ∘ ν.index) ν.coord),
    patch.RightData → ℕ → Prop

variable [∀ t, Finite (Jᵣ t)] [∀ t, Nonempty (Jᵣ t)]

omit [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k]
  [∀ t, Finite (Jᵣ t)] [∀ t, Nonempty (Jᵣ t)] in
set_option maxHeartbeats 400000 in
/-- The pair prices only bound depths by `R₀`, so they persist for a larger depth. -/
theorem orderedPairPrices_mono {r : (Centre.Paths.jointPaths Dᵣ).OnCover sᵣ zᵣ σᵣ} {t : ϑ}
    {Sb : Bottom} {Wc : Coords Sb} {X : OverSpread Sb Wc (r.atSeed t)} {σ : Type} [Finite σ]
    {v : σ → l.T.R} {ν : InverseChart.Parameters l.T.origin v}
    {B : PairPatch l.T r.P.d (v ∘ ν.index) ν.coord} {right : ν.J → B.A}
    {het : (MvPolynomial.aeval (R := k) (Sum.elim (B.left ∘ v ∘ ν.index) right)).toRingHom.Etale}
    {d : ℕ} {j : Fin (d + 1) → Jᵣ t} {hc : Sb.c ∈ Sb.C.holes} {η K₀ : ℝ} {F : Finset Sb.A}
    {D₀ R R₀ R₀' : ℝ} {o C₀ : ℕ}
    (h : Interpolation.OrderedPairPrices X B right het j hc η K₀ F D₀ R R₀ o C₀)
    (hle : R₀ ≤ R₀') :
    Interpolation.OrderedPairPrices X B right het j hc η K₀ F D₀ R R₀' o C₀ := by
  unfold Interpolation.OrderedPairPrices at h ⊢
  dsimp only at h ⊢
  intro χ G₀ _ _ T hT e he hd
  obtain ⟨w, hw, rest⟩ := h χ T hT e he hd
  refine ⟨w, fun ξ => ?_, rest⟩
  obtain ⟨r₁, hr₁, hx⟩ := hw ξ
  refine ⟨r₁, hr₁, fun x => ⟨(hx x).1, fun f₀ => ?_⟩⟩
  obtain ⟨⟨a₁, C₁, ha₁, he₁, hd₁⟩, ⟨a₂, C₂, ha₂, he₂, hd₂⟩, C, C', hC', hC⟩ := (hx x).2 f₀
  exact ⟨⟨a₁, C₁, ha₁, he₁, fun o => (hd₁ o).trans hle⟩,
    ⟨a₂, C₂, ha₂, he₂, fun o => (hd₂ o).trans hle⟩, C, C', hC', hC.trans hle⟩

/-- **The local site for all seeds.** One site over the common pullback `r.P`,
with one order, one depth `R₀'` and one interpolation, and for every seed the
pair prices and both packet menus at that order. -/
structure SeedSite (r : (Centre.Paths.jointPaths Dᵣ).OnCover sᵣ zᵣ σᵣ)
    (C : ArcChart l (fun g : e.Y => g.val)) (Ls : SeedLines r) (F : Ls.Frames Λ)
    (Menus : SeedMenus (e := e) r) (C₀ : ℕ) (z : LocalAt u)
    extends SiteCert r.P.d z where
  /-- The arc source has the inverse, order and primitive of the prescribed chart. -/
  chart : ArcChart.ofSource S = C
  d : ϑ → ℕ
  j : ∀ t, Fin (d t + 1) → Jᵣ t
  hj : ∀ t, Function.Surjective (j t)
  pK : ϑ → ℝ
  pF : ∀ t, Finset (Ls.line t).M.D.R
  pD : ϑ → ℝ
  pR : ϑ → ℝ
  hpK : ∀ t, 1 ≤ pK t
  hpD : ∀ t, 0 ≤ pD t
  hpR : ∀ t, 0 ≤ pR t
  hR₀ : 0 ≤ R₀'
  root : Real.exp (-(ord * Real.log p)) *
      (1 - ‖algebraMap k ℂ_[p] Q.rule.t.val‖)⁻¹ ≤ Real.exp (-R₀') / 2
  prices : ∀ t, Interpolation.OrderedPairPrices (seedSpread Ls F t) patch
    (right.r ∘ right.coord) right.etale (j t) (Ls.line t).cusp_mem
    (min z.δ (S.b.uniform_eq e.gen ℂ_[p]).choose) (pK t) (pF t) (pD t) (pR t) R₀' ord C₀
  menus : ∀ t, Menus t S.b patch right ord

set_option maxHeartbeats 400000 in
/-- **Local, for all seeds at once.** One `η`, one tail of `J`, one `N` and one `H`
for the finite family of seeds; the order is above the thresholds of every seed. -/
theorem local_seeds [Finite ϑ] (u : RegisterAt a)
    (r : (Centre.Paths.jointPaths Dᵣ).OnCover sᵣ zᵣ σᵣ) (C : ArcChart l (fun g : e.Y => g.val))
    (Ls : SeedLines r) (F : Ls.Frames Λ) (Menus : SeedMenus (e := e) r)
    (hMenus : ∀ t ν patch right, ∃ c₃ : ℕ, ∀ c ≥ c₃, Menus t ν patch right c)
    (C₀ : ℕ) (hC₀ : 0 < C₀) :
    Local u (fun z => Nonempty (SeedSite r C Ls F Menus C₀ z)) := by
  have := e.A.finite
  have := Fintype.ofFinite ϑ
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr x.odd) even_two
  obtain ⟨sa, sha, E, hE₀⟩ := C.exists_for_with_series u.F (fun y : e.Y => y.val) e.gen
  obtain ⟨K₀, hK, hfin, hQ⟩ := hE₀ e.A.field
  set S := C.source sa sha with hS
  obtain ⟨Dp⟩ := TraceCharts.Perturbation.nonempty f.π.toProjector
  obtain ⟨pe, patch, imm, pv, right, hv₀, hvp, hargs⟩ := Dp.exists_data S.b r.P.d r.P.regular
  intro t₀ ht δ hδ hδ₁
  classical
  set d₂ := MvPolynomial.aeval (fun y : e.Y => y.val) e.T.law.den
  refine ⟨insert u.V.den (insert d₂ (e.Y ∪ e.A.patch.ball.s)),
    min (min ‖l.T.atZero ℂ_[p] d₂‖ (S.b.uniform_eq e.gen ℂ_[p]).choose)
      (min (u.V.limit ℂ_[p]) e.A.patch.ball.r),
    lt_min (lt_min (den_pos e.T) (S.b.uniform_eq e.gen ℂ_[p]).choose_spec.1)
      (lt_min (u.V.positive ℂ_[p]) e.A.patch.ball.pos), ?_⟩
  intro B hX hr hv W hw
  have hBY : ∀ i : e.Y, (i : l.T.R) ∈ B.s := fun i =>
    hX (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ i.2)))
  have hBs : e.A.patch.ball.s ⊆ B.s := fun x hx =>
    hX (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ hx)))
  have hBd := hX (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  filter_upwards [eventually_origin (p := p) (fun y : e.Y => y.val)] with J hJ
  intro hj'
  obtain ⟨Q, hQ'⟩ := hQ J (lt_trans a.hd a.hR)
  have hs : ∀ i : e.Y, (i : l.T.R) ∈ W.ball.s := fun i => hw.subset (hBY i)
  obtain ⟨A, hA, hI⟩ := hQ' hv hw hs hJ
  have hC : A.Centered := by
    obtain ⟨g, w, hE, hg, -⟩ := hA
    intro i
    change Q.ground.F.val.toRingHom
      (MvPowerSeries.coeff 0 (A.expansion.series (.inl (.inl i)))) = _
    rw [hE]
    change Q.ground.F.val.toRingHom (MvPowerSeries.coeff 0 (g (.inl i))) = _
    rw [← MvPowerSeries.coeff_map, hg (.inl i), MvPowerSeries.coeff_zero_eq_constantCoeff]
    exact (InverseChart.scale_constant _ _).trans (S.inverse.origin _)
  have hR1 : 1 < a.R₀ := lt_of_le_of_lt a.hd a.hR
  have hγ := a.r.window.gamma
  have hθ : ‖algebraMap k ℂ_[p] Q.rule.t.val‖ < 1 := by
    have hψ : (localPlace Q.ground.ξ).cHom.comp Q.ground.φ =
        (algebraMap k ℂ_[p]).comp Q.ground.F.val.toRingHom :=
      congrArg (algebraMap (PadicAlgCl p) ℂ_[p]).comp Q.ground.agrees
    change ‖((algebraMap k ℂ_[p]).comp Q.ground.F.val.toRingHom) Q.rule.t‖ < 1
    rw [← hψ, RingHom.comp_apply, Emb.norm_cHom]
    exact Q.rule.lt
  have hjs : ∀ t, ∃ (d : ℕ) (j : Fin (d + 1) → Jᵣ t), Function.Surjective j := fun t => by
    obtain ⟨n, ⟨g⟩⟩ := Finite.exists_equiv_fin (Jᵣ t)
    obtain ⟨x⟩ := (inferInstance : Nonempty (Jᵣ t))
    refine ⟨n, fun i => if h : (i : ℕ) < n then g.symm ⟨i, h⟩ else x, fun y => ⟨(g y).castSucc, ?_⟩⟩
    simp
  choose dj jj hjj using hjs
  have hpp : ∀ t, ∃ (K₁ : ℝ) (F₁ : Finset (Ls.line t).M.D.R) (D₁ R₁ R₂ : ℝ) (c₁ : ℕ),
      1 ≤ K₁ ∧ 0 ≤ D₁ ∧ 0 ≤ R₁ ∧ 0 ≤ R₂ ∧ ∀ o ≥ c₁,
        Real.exp (-(o * Real.log p)) * (1 - ‖algebraMap k ℂ_[p] Q.rule.t.val‖)⁻¹ ≤
          Real.exp (-R₂) / 2 ∧
        Interpolation.OrderedPairPrices (seedSpread Ls F t) patch (right.r ∘ right.coord)
          right.etale (jj t) (Ls.line t).cusp_mem (min δ (S.b.uniform_eq e.gen ℂ_[p]).choose)
          K₁ F₁ D₁ R₁ R₂ o C₀ :=
      fun t => by
    have h := Interpolation.pair_priced_at_of_dvd (seedSpread Ls F t) patch
      (right.r ∘ right.coord) right.etale (jj t) (hjj t) (Ls.line t).cusp_mem hp2 hθ e.gen hδ
      C₀ hC₀
    dsimp only at h
    exact h.2.2
  choose pK pF pD pR R₂ c₀ hpK hpD hpR hR₂ hc₀ using hpp
  choose c₃ hc₃ using fun t => hMenus t S.b patch right
  set R₀' := ∑ t, R₂ t with hR₀'
  have hR₀ : 0 ≤ R₀' := Finset.sum_nonneg fun t _ => hR₂ t
  have hle : ∀ t, R₂ t ≤ R₀' := fun t =>
    Finset.single_le_sum (fun t _ => hR₂ t) (Finset.mem_univ t)
  obtain ⟨c₄, hc₄⟩ := root_threshold (p := p) hθ R₀'
  obtain ⟨c₁, hc₁⟩ := Interpolation.priced_records (l := l) (z := fun y : e.Y => y.val)
    (T := e.T) (A₀ := W) (hv := hv) (hw := hw) (ν := S.b) (m₀ := S.a ^ 2) (C₁ := e.exponent)
    Q hR1 R₀' 0 (a.r.window.γ / 16) (a.r.window.γ / 32) (by linarith) (by linarith)
    (by linarith)
  obtain ⟨c₂, hc₂⟩ := Interpolation.corrected (l := l) (z := fun y : e.Y => y.val)
    (T := e.T) (A₀ := W) (hv := hv) (hw := hw) (ν := S.b) (m₀ := S.a ^ 2)
    MovingGates.Radial.correctedTuple Q hR1 R₀' 0 (a.r.window.γ / 16) (a.r.window.γ / 32)
    (by linarith) (by linarith) (by linarith)
  set o := max (max c₁ c₂) (max (max (∑ t, c₀ t) (∑ t, c₃ t)) c₄) with ho
  have h1 : c₁ ≤ o := (le_max_left _ _).trans (le_max_left _ _)
  have h2 : c₂ ≤ o := (le_max_right _ _).trans (le_max_left _ _)
  have h4 : c₄ ≤ o := (le_max_right _ _).trans (le_max_right _ _)
  have h0 : ∀ t, c₀ t ≤ o := fun t =>
    (Finset.single_le_sum (fun t _ => Nat.zero_le (c₀ t)) (Finset.mem_univ t)).trans
      ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))
  have h3 : ∀ t, c₃ t ≤ o := fun t =>
    (Finset.single_le_sum (fun t _ => Nat.zero_le (c₃ t)) (Finset.mem_univ t)).trans
      ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))
  obtain ⟨H, hH, hY⟩ := hI o
  refine ⟨1, one_pos, H, hH, ?_⟩
  intro s _ hsH data h
  have Y := (hY s hsH data).some
  exact ⟨{
    E := E, K₀ := K₀, hK := hK, fin := hfin, S := S, chart := rfl, Dp := Dp
    pe := pe, patch := patch, imm := imm, pv := pv, right := right, hv₀ := hv₀, hvp := hvp
    hargs := hargs
    Q := Q, A := A, hm := hA, centered := hC
    mem := hBY, patch_s := hBs
    patch_r := hr.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    sep := (hr.trans_le ((min_le_left _ _).trans (min_le_right _ _))).le
    den := den_bound e.T hBd (hr.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    R₀' := R₀', L := 0, ε := a.r.window.γ / 16, δ' := a.r.window.γ / 32
    hδ' := by linarith, hlt := by linarith, hε := by linarith, hγ := by linarith
    ord := o, hL := (hc₁ _ h1).1, Y := Y
    tail := (hc₂ _ h2).2.mono fun t ht n => ht Y n
    priced := fun X hi hg hF =>
      (hc₁ _ h1).2 Y a.r (by linarith) (fun i => hBY (S.b.index i)) X hi hg hF
    d := dj, j := jj, hj := hjj
    pK := pK, pF := pF, pD := pD, pR := pR, hpK := hpK, hpD := hpD, hpR := hpR, hR₀ := hR₀
    root := hc₄ o h4
    prices := fun t => orderedPairPrices_mono ((hc₀ t o (h0 t)).2) (hle t)
    menus := fun t => hc₃ t o (h3 t) }⟩

end Seeds

end Coverage
end
end SectionConjecture.LogBound.TorusSelection

import SectionConjecture.LogBound.TorusSelection.GateTasks
import SectionConjecture.LogBound.TorusExpansion.ArcSources
import SectionConjecture.LogBound.InverseChart.UniformGerm
import SectionConjecture.LogBound.TorusExpansion.PricedRecords
import SectionConjecture.LogBound.TraceCharts.Perturbation
import SectionConjecture.LogBound.TorusExpansion.PairPrice
import SectionConjecture.LogBound.MarkedCentres.PacketMenus

/-!
# The local site of the gate assembly

Doubt 13 of #3672, `Certificates.localTask` of `Coverage.assemble` for #2098.
Trmark 193–220 and trperiod 981–1013. The order of choices is time and tolerance,
then `X` and `η`, every admissible disk and patch, a tail of `J`, one `N`
and `H`, then every admissible multiple, data and level condition.

* Before the disk: the Extra, the field `K₀` and the arc source `S` of
  `exists_for_with_series`, and the mixed patch with its right data from
  `Perturbation.exists_data` for `ν = S.b` and the cover denominator.
* `X` contains `V.den`, the denominator `d₂` of the tower, `e.Y` and the
  prepared patch ball. `η` is below `‖d₂(0)‖`, the uniform separation
  radius of `S.b`, `V.limit` and the patch radius. The bound of
  `actual_disks` then holds on every admissible disk (`den_bound`).
* After `J`: `Q`, `A` with `S.Matches A` and `A.Centered`, then one order
  above the thresholds of `pair_priced_at` (price radius `z.δ`, root norm of
  `Q.rule.t`), `packet_menus` (`b₀ = 1`), `priced_records` and `corrected`
  (`L = 0`), with `ε = γ / 16` and `δ′ = γ / 32`. The real price depth is
  the one of `pair_priced_at`, distinct from the natural `R₀`.

The cover, block model, passes, frames, bottom spread and its holes are
parameters here; the Prefix certificate supplies them.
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
structure SiteCert (Dp : TraceCharts.Perturbation f.π.toProjector) (dc : l.T.R)
    (z : LocalAt u) where
  E : RationalRows.Extra (u.F.slots e.Y f.π.a)
  K₀ : IntermediateField ℚ k
  hK : e.A.field ⊔ E.ground.field ≤ K₀
  fin : FiniteDimensional ℚ K₀
  S : ArcSource l (fun y : e.Y => y.val)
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

section Mixed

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

variable {nᵣ Nᵣ : ℕ} {Vᵣ : Universal (Projection.Geometry.target f.π.toProjector) nᵣ}
  {Uᵣ : ScalarOpen Vᵣ.family}
  {Kᵣ Lᵣ : Type} [Field Kᵣ] [Field Lᵣ] [Algebra (MvPolynomial (Fin nᵣ) Uᵣ.C.R) Kᵣ]
  [Algebra Kᵣ Lᵣ] {Bᵣ : TorusCharts.Centre Uᵣ Nᵣ Kᵣ Lᵣ} {Jᵣ Iᵣ Hᵣ : Type}
  {Dᵣ : Bᵣ.Paths Jᵣ Iᵣ Hᵣ} {σᵣ : k →+* ℂ} {sᵣ : Vᵣ.family.Normalized l.T}
  {ιᵣ : Type} {zᵣ : ιᵣ → l.T.R} {Cᵣ : Dᵣ.OnCover sᵣ zᵣ σᵣ}
  {Tᵣ : Type} [CommRing Tᵣ] [IsDomain Tᵣ] {pᵣ : Bᵣ.ring[X] →+* Tᵣ} {qᵣ : Tᵣ →+* Bᵣ.ring}
  {Pᵣ : PuncturedLineData Bᵣ.ring} {Qᵣ : PuncturedLineData Tᵣ}
  {Aᵣ : Type} {Yᵣ : Aᵣ → Tᵣ} (Rᵣ : BlockModel Cᵣ pᵣ qᵣ Pᵣ Qᵣ Yᵣ)
  {Eᵣ : IntermediateField ℚ ℂ} [FiniteDimensional ℚ Eᵣ] {cᵣ : Eᵣ} {aᵣ : LegendreBlock.Pair cᵣ}
  {Λ₀ : Type} [DecidableEq Λ₀] [Finite Λ₀]
  (paths : Λ₀ → Pass Rᵣ.cage.W (chart cᵣ).U) (frames : ∀ i, BlockFrames Rᵣ.cage aᵣ (paths i))
  [DecidableEq Jᵣ] [Finite Jᵣ] [Nonempty Jᵣ]
  {Sᵣ : Bottom} {Wcᵣ : Coords Sᵣ} (Xᵣ : OverSpread Sᵣ Wcᵣ Cᵣ) {dᵣ : ℕ} (jᵣ : Fin (dᵣ + 1) → Jᵣ)
  (hc : Sᵣ.c ∈ Sᵣ.C.holes)

/-- The site with the mixed chart thresholds: the exact order, the pair prices
and both packet menus at that order. -/
structure MixedSite (Dp : TraceCharts.Perturbation f.π.toProjector) (z : LocalAt u)
    extends SiteCert Dp Cᵣ.P.d z where
  pK : ℝ
  pF : Finset Sᵣ.A
  pD : ℝ
  pR : ℝ
  hpK : 1 ≤ pK
  hpD : 0 ≤ pD
  hpR : 0 ≤ pR
  hR₀ : 0 ≤ R₀'
  root : Real.exp (-(ord * Real.log p)) *
      (1 - ‖algebraMap k ℂ_[p] Q.rule.t.val‖)⁻¹ ≤ Real.exp (-R₀') / 2
  prices : Interpolation.PairPrices Xᵣ patch (right.r ∘ right.coord) right.etale jᵣ hc
    (min z.δ (S.b.uniform_eq e.gen ℂ_[p]).choose) pK pF pD pR R₀' ord
  menus : PacketMenus Rᵣ paths frames S.b patch right (OverSpread.pair_zero (C := Cᵣ) patch)
    (Q₀ := Q) (A₁ := A) (le_refl 1) ord

set_option maxHeartbeats 400000 in
theorem local_mixed (u : RegisterAt a) (Dp : TraceCharts.Perturbation f.π.toProjector)
    (hj : Function.Surjective jᵣ) :
    Local u (fun z => Nonempty (MixedSite Rᵣ paths frames Xᵣ jᵣ hc Dp z)) := by
  have := e.A.finite
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr x.odd) even_two
  obtain ⟨E, K₀, S, hK, hfin, hQ⟩ :=
    exists_for_with_series u.F (fun y : e.Y => y.val) e.gen e.A.field
  obtain ⟨pe, patch, imm, pv, right, hv₀, hvp, hargs⟩ := Dp.exists_data S.b Cᵣ.P.d Cᵣ.P.regular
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
  have hpp := Interpolation.pair_priced_at Xᵣ patch (right.r ∘ right.coord) right.etale jᵣ hj hc
    hp2 hθ e.gen hδ
  dsimp only at hpp
  obtain ⟨-, -, pK, pF, pD, pR, R₀', c₀, hpK, hpD, hpR, hR₀, hc₀⟩ := hpp
  obtain ⟨c₃, hc₃⟩ := packet_menus Rᵣ paths frames S.b patch right
    (OverSpread.pair_zero (C := Cᵣ) patch) (Q₀ := Q) (A₁ := A) (le_refl 1) hp2
  obtain ⟨c₁, hc₁⟩ := Interpolation.priced_records (l := l) (z := fun y : e.Y => y.val)
    (T := e.T) (A₀ := W) (hv := hv) (hw := hw) (ν := S.b) (m₀ := S.a ^ 2) (C₁ := e.exponent)
    Q hR1 R₀' 0 (a.r.window.γ / 16) (a.r.window.γ / 32) (by linarith) (by linarith)
    (by linarith)
  obtain ⟨c₂, hc₂⟩ := Interpolation.corrected (l := l) (z := fun y : e.Y => y.val)
    (T := e.T) (A₀ := W) (hv := hv) (hw := hw) (ν := S.b) (m₀ := S.a ^ 2)
    MovingGates.Radial.correctedTuple Q hR1 R₀' 0 (a.r.window.γ / 16) (a.r.window.γ / 32)
    (by linarith) (by linarith) (by linarith)
  set o := max (max c₁ c₂) (max c₀ c₃) with ho
  have h1 : c₁ ≤ o := (le_max_left _ _).trans (le_max_left _ _)
  have h2 : c₂ ≤ o := (le_max_right _ _).trans (le_max_left _ _)
  have h0 : c₀ ≤ o := (le_max_left _ _).trans (le_max_right _ _)
  have h3 : c₃ ≤ o := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨H, hH, hY⟩ := hI o
  refine ⟨1, one_pos, H, hH, ?_⟩
  intro s _ hsH data h
  have Y := (hY s hsH data).some
  exact ⟨{
    E := E, K₀ := K₀, hK := hK, fin := hfin, S := S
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
    pK := pK, pF := pF, pD := pD, pR := pR, hpK := hpK, hpD := hpD, hpR := hpR, hR₀ := hR₀
    root := (hc₀ o h0).1, prices := (hc₀ o h0).2, menus := hc₃ o h3 }⟩

end Mixed

end Coverage
end
end SectionConjecture.LogBound.TorusSelection

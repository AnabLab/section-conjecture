import SectionConjecture.LogBound.MarkedCentres.TapeInputs

/-!
# The trace for one H key on the original outer law

Trmean 190–268 and 316–323. Select an active reference after fixing the
outer observation and use its one cover for the two negative lists,
for every algebra homomorphism over the prescribed embedding.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.MarkedCentres

open SAV Filter Topology OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
open AV SmallDivision Vertical Division Complexity Equations JetHeight
open Counterexample Counterexample.Coordinates Counterexample.Coordinates.Prepared
open Projection.Geometry
attribute [local instance] Counterexample.Coordinates.completedAlgebra

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y} {c : x.Coordinates} {o : x.Original}
  {b : c.Prepared o.I.u} {f : b.Fixed} {C₁ : ℕ} {r : Stages f C₁}
  {E : IntermediateField f.π.F ℂ_[p]} {l : o.Charts f.π.toProjector}
  {s : l.Multiple} {D : s.Ring c}
  {σ ρ : Type} {u : σ → l.T.R} {z : ρ → l.T.R} {T : Tower l.sectionAtZero u}
  {α : Rate T.forms} {K : IntermediateField ℚ k} {e : ℕ}
  {H : D.ListOnOpen z α K e}
  {B : Disk l.T ℂ_[p]} {W : Set (D.S → ℂ_[p])} {t i : ℕ}

open OAI.NumberTheory.Transcendence PeriodBounds PeriodBounds.ExactCosts
open MarkedDraws
attribute [local instance] Packet.ground Packet.tower

open Marking AGp.Mark JointPlan PeriodBoxes Sampling

variable [Algebra f.π.F ℂ]
  {U₀ : Set ((model f.π.A).pt (base f.π.F ℂ))}
  (w : Box f.π.A (2 * f.π.a) U₀)
  {P : Packet r E D B W t i w.q} (C : ∀ a : P.Label, Centre P a H)

open CategoryTheory AlgebraicGeometry Limits TraceCharts Trace TraceRows
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open Filter Topology Metric Polynomial InternalSheets MovingGates
open Real (exp)

open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors LegendreBlock
open SampleDisc VolumeComparison Puiseux
open scoped TensorProduct Classical

variable {n N : ℕ} {V : Universal (target f.π.toProjector) n}
  {Uᵣ : ScalarOpen V.family} {Kᵣ L : Type} [Field Kᵣ] [Field L]
  [Algebra (MvPolynomial (Fin n) Uᵣ.C.R) Kᵣ] [Algebra Kᵣ L]
  {Bᵣ : TorusCharts.Centre Uᵣ N Kᵣ L} {J I Hᵣ : Type} {Dᵣ : Bᵣ.Paths J I Hᵣ}
  {σᵣ : k →+* ℂ} {sᵣ : V.family.Normalized l.T}
  {ι : Type} {zᵣ : ι → l.T.R} {Cᵣ : Dᵣ.OnCover sᵣ zᵣ σᵣ}
  {Tᵣ : Type} [CommRing Tᵣ] {pᵣ : Bᵣ.ring[X] →+* Tᵣ} {qᵣ : Tᵣ →+* Bᵣ.ring}
  {Pᵣ : PuncturedLineData Bᵣ.ring} {Q : PuncturedLineData Tᵣ}

open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily Transport

variable [IsDomain Tᵣ]
  {A : Type} {Y : A → Tᵣ} (R : BlockModel Cᵣ pᵣ qᵣ Pᵣ Q Y)
  {Eᵣ : IntermediateField ℚ ℂ} [FiniteDimensional ℚ Eᵣ]
  {cᵣ : Eᵣ} {a : LegendreBlock.Pair cᵣ}

local notation "N₁" => Cᵣ.P.Cover Bᵣ.ring

variable {Λ₀ : Type} [DecidableEq Λ₀]
  (paths : Λ₀ → Pass R.cage.W (chart cᵣ).U)
  (frames : ∀ i, BlockFrames R.cage a (paths i))
  (levels : Λ₀ → ℕ)

variable [DecidableEq J]

variable [Fintype Λ₀] [Fintype J] [FiniteDimensional Kᵣ L]

local notation "R₁" => Localization.Away Cᵣ.P.d

open OAI.Analysis.Harmonic MeasureTheory Arith ReceiverCost RowLaws PriceRows
open scoped OAI.Analysis.Harmonic EmbeddingLaw
open CostedLists Volume SignedSamples Scored Trace MarkedCatalogue
open Tensor Schanuel Schanuel.Presentation Schanuel.Window Schanuel.ThermalPrice
open Schanuel.Pairing Schanuel.Circuit Pivot FullRows LocalSplitting Specialize Receiver
open Receiver.Pullback
attribute [local instance] Packet.positive TraceRows.Slots.outer_prob
attribute [local instance] PairPatch.ring PairPatch.alg
attribute [local instance] PairPatch.RightData.ring PairPatch.RightData.alg
attribute [local instance] MarkedRows.fintype MarkedRows.field MarkedRows.number

variable (org : Origin f.π.A f.π.a)
    {ι₀ : Type} [Fintype ι₀] (cuts : ι₀ → Cut f.π.A) (hg : 0 < f.π.a)

local notation "zone" => SectionChart.region (Divisors.sections (Cut.divisors org cuts hg) w.c)

variable {X₁ I₀ : Type} [Fintype X₁] [Fintype I₀]
  {slot : X₁ → l.T.R} {δ : I₀ → l.T.R} (patch : PairPatch l.T Cᵣ.P.d slot δ)
  (rightData : patch.RightData)
  (hz : patch.atOrigin.toRingHom.comp patch.plus.toRingHom = Cᵣ.P.zeroPoint)
  {w₀ b₀ N₀ d₀ : ℕ} (h₀ : 1 ≤ b₀)
  {X I₁ J₁ : Type} [Fintype X] [DecidableEq X] {bank : Scored.Bank X}
  (leaf : Fin w₀ → I₁ → R.SheetLeaf paths frames levels b₀ N₀ d₀ bank.Leg)
  {b₁ j₁ : ℕ} {q₁ M₁ A₁ K₁ : ℝ} {c₁ : RowLaws.Parameters}
  (gates : ArcGates w P c₁ b₁ j₁ (R.sheetCount paths frames levels w₀) M₁ q₁ A₁)
  (price : ℝ) (axes : CommonAxes (gates.internal price) f.π.a K₁)
  (u₁ v₁ : Term (Atom I₁ J₁)) (perm : Fin w₀ → J₁ → Equiv.Perm bank.Leg)
  (present future : Fin w₀ → Set bank.Leg) (cost₁ cost₂ : Fin w₀ → ℝ)
  [NeZero N₀] [NeZero d₀]

local notation "count₀" => R.sheetCount paths frames levels w₀

variable (roof : Roof qbar Set.univ) (ren : X ≃ bank.Leg)
  (i₀ : ι₀) (hT : (targetCart f.π.toProjector).hom ⁻¹ᵁ (cuts i₀).locus ≤
    (principalEmb l.T Cᵣ.P.d).opensRange)
  (disc : ((Cᵣ.P.Cover Bᵣ.ring) →+* ℂ) → ℂ → R.M.D.R →+* ℂ)
  {H₀ L₀ : ℝ} (hb : ∀ χ, overPeriod org cuts hg
    (periodProjection (targetCart f.π.toProjector) Cᵣ) L₀ χ → R.coverDisc H₀ L₀ disc χ)
  (hw : 0 < w₀) (rate : ℝ)

local notation "level₀" => units (P.two w) b₁ j₁
local notation "domain₀" => Region.domain zone L₀
local notation "target₀" => targetCart f.π.toProjector

local notation "fallback₀" q => (fun j => complexWindow (fun _ => 1) (perm j) ren
  (present j) (future j) (cost₁ j) (cost₂ j) q)

local notation "Towers" =>
  (⨂[N₁] t : Λ₀ × J, R.sheet (frames (Prod.fst t)) (levels (Prod.fst t)) (Prod.snd t))

local notation "allPaths" => (fun t : Λ₀ × J => paths (Prod.fst t))
local notation "allFrames" => (fun t : Λ₀ × J => frames (Prod.fst t))
local notation "allLevels" => (fun t : Λ₀ × J => levels (Prod.fst t))
local notation "xb" => R.coverReading allPaths allFrames allLevels Prod.snd


variable (hopen : IsOpenImmersion (pairMap l.T patch.left patch.right))

include hopen in
set_option maxHeartbeats 400000 in
/-- Apply both readings on the change of graph supplied by the ground field. -/
private theorem assign_tape (x₁ : axes.slots.Outer b₁) (a₀ : P.Label)
    (φ : P.point.C.sample.s.L →ₐ[f.π.F] ℂ)
    (he : φ.toRingHom = x₁.1.1.comp (subq P.point.C.sample.s.L))
    (hwire : bank.W.Plain ren) {x₀ : Space f.π.a} (hmem : x₀ ∈ domain₀)
    (ev : P.Label → Evaluation Cᵣ (zone).B domain₀)
    (hev : ∀ a : P.Label,
      letI : Algebra k ℂ := (x₁.1.1.comp (C a).ext.toQ).toAlgebra
      have hi : (algebraMap k ℂ).comp f.π.incl = algebraMap f.π.F ℂ := (C a).arch_incl x₁.1.1 φ he
      (ev a).emb = x₁.1.1.comp (C a).ext.toQ ∧
      ∀ v ∈ domain₀, (ev a).u v = chartValue l.T (pointAt hi target₀ org.lie v))
    (z : P.Label × UnitAddTorus (Fin f.π.a))
    (hmove :
        ∃ (d : R₁ ≃+* R₁) (j : N₁ ≃+* N₁) (e : Towers ≃+* Towers),
          j.toRingHom.comp R.coverBase = R.coverBase ∧
          (∀ a, j (algebraMap R₁ N₁ a) = algebraMap R₁ N₁ (d a)) ∧
          (∀ a, e (algebraMap N₁ Towers a) = algebraMap N₁ Towers (j a)) ∧
          (∀ v ∈ domain₀, ((ev z.1).ρ hmem v).comp d.toRingHom = (ev a₀).ρ hmem v) ∧
          ∀ u : Towers →+* qbar, (xb u).comp j.toRingHom = xb (u.comp e.toRingHom) ∧
            R.SameReadings paths frames levels u (u.comp e.toRingHom)) :
    let m := gates.internal price a₀
    let obs := axes.slots.recover b₁ (x₁, a₀, (0 : UnitAddTorus (Fin f.π.a)))
    let τ := x₁.1.1
    let _alg : Algebra k ℂ := (τ.comp (C a₀).ext.toQ).toAlgebra
    let hi : (algebraMap k ℂ).comp f.π.incl = algebraMap f.π.F ℂ := (C a₀).arch_incl τ φ he
    ∀ (ζ : m.K) (hζ : IsPrimitiveRoot ζ d₀) (jσ jκ : m.L)
      (hσ : m.e jσ = 1) (hs : H₀ * (1 + L₀) < m.S jσ) (hk' : H₀ * (1 + L₀) < m.S jκ)
      (hκ : ∀ i c, (m.e jκ).val =
        Nat.card (GL (Ix × Ix) (ZMod (2 ^ levels (leaf i c).moving.i))))
      (U₁ : Fin w₀ → I₁ → Type) (_fU : ∀ j c, Fintype (U₁ j c))
      (ψ : ∀ j c, U₁ j c ↪ m.L) (ψ' : Unit ↪ m.L) (hψ : ψ' () = jκ)
      (series : ∀ j c, Air (U₁ j c) qbar (leaf j c).moving.Port)
      (p₀ : Fin w₀ → I₁ → GrowthBudget m.K (m.e ∘ ψ'))
      (hseed : ∀ j c, Stored m.ι (p₀ j c) (leaf j c).seed)
      (hprice : ∀ j c i, (p₀ j c).h none ((palette m obs).1.1.comp m.ι) i ≤ m.S (ψ' i))
      {ρ ρ₀ : ℝ} (hρ : 1 < ρ) (hlt : ρ < ρ₀)
      (hr : ∀ z ∈ ball (0 : m.L → ℂ) ρ₀, ∀ j, H₀ * (1 + L₀) < m.S j →
        ‖scale m.e m.S j z‖ ^ (m.e j).val < exp (-H₀ * (1 + L₀))),
      let strike := (level₀).R * q₁
      let fallback : Fin w₀ → Stack.Window bank (level₀).lam (Branch.compile u₁)
        (SignalTerms.scores 1 (-strike) (Branch.compile v₁)) := fallback₀ strike
      let F₀ := R.sheetCover paths frames levels target₀ org cuts hg i₀ hi (ev a₀) hmem hT w.c
        (Set.Subset.refl _) (hev a₀).2 disc h₀ leaf m obs hζ jσ jκ hb hρ hlt hr hσ hs hk' hκ
        ψ ψ' hψ series p₀ hseed hprice perm ren present future cost₁ cost₂ strike fallback
        ((zone).open_domain L₀) hw
      OnTape w C R paths frames levels org cuts hg patch rightData hz h₀ leaf gates price
        axes u₁ v₁ perm present future cost₁ cost₂ H₀ L₀ x₁ a₀ z.1 z.2 jσ jκ ζ →
      let o' := axes.slots.recover b₁ (x₁, z)
      (∃ y ∈ (zone).C, F₀.Assigned (gates.lead price z.1) o' v₁ y) ∧
      ∀ t ∈ (zone).D, TraceRows.project (zone).B t =
          w.c.values P.point.Z.points P.point.C.sample.s P.readings.shift φ z.1 →
        let path := fun s => t + org.κ (axes.ray x₁ z.2 z.1 s)
        ∀ ρ > 1, DifferentiableOn ℂ path (ball 0 ρ) →
          Set.MapsTo path (ball 0 ρ) domain₀ →
            F₀.Assigned (gates.internal price z.1) o' v₁ (path 1) := by
  intro m obs τ alg hi ζ hζ jσ jκ hσ hs hk' hκ U₁ fU ψ ψ' hψ series p₀ hseed hprice ρ ρ₀
    hρ hlt hr strike fallback F₀ row
  refine row.elim fun ZA h => h.elim fun ZB h => h.elim fun fa h => h.elim
    fun fb h => h.elim fun EA h => h.elim fun EB h => h.elim fun dA h => h.elim
    fun dB h => h.elim fun uA h => h.elim fun uB h => h.elim fun ΓA h => h.elim
    fun ΓB h => h.elim fun ga h => h.elim fun na h => h.elim fun gb h => h.elim
    fun nb h => h.elim fun b₂ h => h.elim fun rA h => h.elim fun rB h => h.elim
    fun twist h => h.elim fun pair h => h.elim fun qb h => h.elim fun hl h => h.elim
    fun hright h => h.elim fun hbase h => h.elim fun oa h => h.elim fun ob h => h.elim
    fun yA h => h.elim fun yB h => h.elim fun la h => h.elim fun lb h => h.elim
    fun rowsA h => h.elim fun rowsB h => h.elim fun hfA h => h.elim fun hfB h => h.elim
    fun ρA h => h.elim
    fun hρA read => ?_
  refine hmove.elim fun d h => h.elim fun j h => h.elim fun e h => ?_
  have hj₀ := h.1
  have hj := h.2.1
  have he' := h.2.2.1
  have hρ₁ := h.2.2.2.1
  have he₀ := h.2.2.2.2
  let χ := (C z.1).ext.toQ
  have hi' := (C z.1).arch_incl τ φ he
  let starts := {t ∈ (zone).D | TraceRows.project (zone).B t =
    w.c.values P.point.Z.points P.point.C.sample.s P.readings.shift φ z.1}
  let pathB := fun t s => t + org.κ (axes.ray x₁ z.2 z.1 s)
  let : NeZero count₀ := ⟨(gates.second a₀).pos.ne'⟩
  have assign := R.assigned_pair (v := v₁) paths frames levels target₀ org cuts hg i₀ hi
    (ev a₀) hmem hT w.c (Set.Subset.refl _) (hev a₀).2 disc h₀ leaf m (gates.lead price z.1)
    (gates.internal price z.1) hζ jσ jκ hb hρ hlt hr hσ hs hk' hκ x₁ a₀ z.1 0 z.2 ψ ψ' hψ
    series p₀ hseed hprice perm ren present future cost₁ cost₂ fallback ((zone).open_domain L₀)
    hw patch rightData uA uB b₂ χ rA rB twist (ev z.1) hi' (hev z.1).2 d j e hj he' hρ₁ hj₀ he₀
    hopen hz pair ((C z.1).g.q (r.level i)) qb hl hright hbase oa ob yA yB hfA hfB hwire
    (zone).C starts pathB hρA la lb rowsA rowsB
  have result := assign (fun t ht =>
    (letI : Algebra k ℂ := (τ.comp χ).toAlgebra
     (C z.1).ordered_start patch N₁ rB.base pair hopen τ φ he rfl hi' twist qb hl hright
       org cuts hg w.c t ht.2)) (read hi').1 (read hi').2
  exact ⟨result.1, fun t ht hproj => result.2 t ⟨ht, hproj⟩⟩

local notation "π₀" => pullback.fst f.π.A.sch.hom (ground f.π.toProjector)

variable {K₀ : IntermediateField ℚ k} (hK : TorusCharts.Contains E K₀)
  [Nonempty X]

include hK hopen in
set_option maxHeartbeats 400000 in
/-- The actual two negative lists, on the outer law of the issued axes.
Use an active label only to choose the reference. All observed labels
retain their own marks and both Taylor comparisons. -/
theorem covered_on_tape {s₀ : Finset l.T.R}
    (ht : ∀ (u v : l.T.R →+* ℂ),
      (u.comp (algebraMap k l.T.R)).comp f.π.incl =
        (v.comp (algebraMap k l.T.R)).comp f.π.incl →
      (∀ z ∈ s₀, u z = v z) →
      Spec.map (CommRingCat.ofHom u) ≫ l.T.emb ≫ π₀ =
        Spec.map (CommRingCat.ofHom v) ≫ l.T.emb ≫ π₀)
    {t₀ : Finset k} (hfix : ∀ γ : k ≃+* k, (∀ a ∈ t₀, γ a = a) →
      ∃ (d : R₁ ≃+* R₁) (j : N₁ ≃+* N₁),
        (∀ c, d (algebraMap k R₁ c) = algebraMap k R₁ (γ.symm c)) ∧
        (∀ a ∈ s₀, d (algebraMap l.T.R R₁ a) = algebraMap l.T.R R₁ a) ∧
        j.toRingHom.comp ((Cᵣ.P.fromSpread Bᵣ.ring).comp R.M.A.incl) =
          (Cᵣ.P.fromSpread Bᵣ.ring).comp R.M.A.incl ∧
        j.toRingHom.comp R.coverBase = R.coverBase ∧
        ∀ a, j (algebraMap R₁ N₁ a) = algebraMap R₁ N₁ (d a))
    (hk : ∀ x ∈ t₀, x ∈ K₀)
    (hU : U₀ ⊆ TraceRows.good (Cut.divisors org cuts hg).M)
    (hL : (CommonAxes.observation_disk zone org).choose ≤ L₀)
    (hK₁ : (CommonAxes.observation_disk zone org).choose_spec.choose ≤ K₁)
    (both : (zone).ContainsBoth K₁ L₀)
    {C₀ c₀ N₂ D₂ : ℝ} (hC : 0 < C₀) (hc : 0 < c₀) {m₀ : ℕ}
    (hheat : bank.Heated level₀ N₂) (hsize : BankSize (r.round.k i) b₁ j₁ D₂ X)
    (hcharge : 8 * D₂ + 2 ≤ N₂) (hm : u₁.size + v₁.size ≤ m₀)
    (hm' : (m₀ : ℝ) + 2 ≤ N₂) (ha : 0 ≤ rate) (hwire : bank.W.Plain ren)
    (hdata : TapeInputs w C R paths frames levels org cuts hg patch rightData hz h₀ leaf
      gates price axes u₁ v₁ perm present future cost₁ cost₂ roof ren i₀ hT disc hb hw rate) :
    Covered (R := roof) (w := w) (gates.lead price) (gates.internal price) axes.slots
      zone K₁ L₀ (TraceBounds.ofControl zone hC hc (rowControl N₂ (rowRate m₀ rate))).cost := by
  have applyRows := assign_tape w C R paths frames levels org cuts hg patch rightData hz h₀ leaf
    gates price axes u₁ v₁ perm present future cost₁ cost₂ ren i₀ hT disc hb hw hopen
  have G₀ := outer_graphs C hK R paths frames levels org cuts hg i₀ w.c L₀ hT
    axes.slots roof b₁ ht hfix hk
  refine covered_of_physical_rows (v := c₁) (bank := bank) (u := u₁) (v₀ := v₁)
    (gates.lead price) (gates.internal price) (Cut.divisors org cuts hg) axes hU both
    hC hc hheat hsize hcharge hm hm' ha ?_
  dsimp only
  unfold TapeInputs at hdata
  filter_upwards [G₀, hdata] with x₁ hx hd active φ he
  refine active.elim fun a₀ ha₀ => ?_
  refine (hx φ he).elim fun ev hs₀ => ?_
  have hev := hs₀.1
  have hmove := hs₀.2
  refine (hd a₀ ha₀).elim fun ζ h => h.elim fun hζ h => h.elim fun jσ h => h.elim
    fun jκ h => h.elim fun hσ h => h.elim fun hs h => h.elim fun hk' h => h.elim
    fun hκ h => h.elim fun U₁ h => h.elim fun fU h => h.elim fun ψ h => h.elim
    fun ψ' h => h.elim fun hψ h => h.elim fun series h => h.elim fun p₀ h => h.elim
    fun hseed h => h.elim fun hprice h => h.elim
    fun bound rows => ?_
  let m := gates.internal price a₀
  let τ := x₁.1.1
  let : Algebra k ℂ := (τ.comp (C a₀).ext.toQ).toAlgebra
  have hi := (C a₀).arch_incl τ φ he
  obtain ⟨x₀, hx₀⟩ := (zone).nonempty
  have hmem := both.arc hx₀
  obtain ⟨ρ₀, hρ₀, hr⟩ := SampleDisc.radius m.e m.S H₀ L₀
  obtain ⟨ρ, hρ, hlt⟩ := exists_between hρ₀
  let obs := axes.slots.recover b₁ (x₁, a₀, (0 : UnitAddTorus (Fin f.π.a)))
  let strike := (level₀).R * q₁
  let fallback : Fin w₀ → Stack.Window bank (level₀).lam (Branch.compile u₁)
    (SignalTerms.scores 1 (-strike) (Branch.compile v₁)) := fallback₀ strike
  let F₀ := R.sheetCover paths frames levels target₀ org cuts hg i₀ hi (ev a₀) hmem hT w.c
    (Set.Subset.refl _) (hev a₀).2 disc h₀ leaf m obs hζ jσ jκ hb hρ hlt hr hσ hs hk' hκ
    ψ ψ' hψ series p₀ hseed hprice perm ren present future cost₁ cost₂ strike fallback
    ((zone).open_domain L₀) hw
  refine ⟨_, _, inferInstance, F₀, _, _, _, (Real.exp_pos _).le, (Real.exp_pos _).le, le_rfl, le_rfl,
    le_rfl, bound hi (ev a₀) hmem (hev a₀).2 hρ hlt hr, ?_⟩
  refine (exists_common_lifts w P (Cut.divisors org cuts hg) hU φ).elim fun centre hp => ?_
  filter_upwards [rows] with z hz₁ hz'
  have hcentre := hp z.1 hz'
  rw [he] at hz'
  have result := applyRows x₁ a₀ φ he hwire hmem ev hev z (hmove z.1 a₀ hmem)
    ζ hζ jσ jκ hσ hs hk' hκ U₁ fU ψ ψ' hψ series p₀ hseed hprice hρ hlt hr (hz₁ hz')
  have hdisk := (CommonAxes.observation_disk zone org).choose_spec.choose_spec axes hK₁ z.1
  refine hdisk.elim fun ρ h => ?_
  have hpath := h.2 L₀ hL _ hcentre.1.1 x₁ z.2
  refine ⟨result.1, _, result.2 _ hcentre.1.1 hcentre.1.2 ρ h.1 hpath.1 hpath.2.1, ?_⟩
  rw [hpath.2.2.2]
  exact hcentre.2 _

end SectionConjecture.LogBound.MarkedCentres

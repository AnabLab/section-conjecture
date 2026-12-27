import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FlagRealization.DetectorProbes
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.FormalDetection.Specialization
import OAI.NumberTheory.Transcendence.MumfordTate.Laurent.Basic

/-!
# Doubt 2: pinned detection with loss at the slopes `0` and `1` only, reflected generically

Part of #2721 (oai-miner's review, comment 8107064145, section 2). The pinned action of a generic
flag category over a field `K₀` needs, for each detector, `Detects C₀ π₀ G₀ m` over `K₀`. At a
stage, OAI proves `Detects` only through `detects_of_probes` (a scan in the stage field `L`, then
`liftScalar` along the injective `d.σ`); a scalar modulo the kernel of a non-injective
specialization says nothing about the generic operator. This file is the test oai-miner asked
for (chit #378080): the stage proof only uses the slopes `0` and `1`, so it gives the stronger
`DetectsOn {0, 1}`, and that reflects along any field embedding `σ : K₀ →+* S.K`.

* `DetectsOn T N π F m`: `Detects`, with the loss assumed only at the slopes in `T`; it is
  stronger than `Detects` (`DetectsOn.detects`, (A)).
* (B) `DetectsOn.of_scale`: reflection along a field embedding `σ`, through `LossMod.scale` on
  the Laurent fields (`LaurentSeries.mapHom σ`) and `liftScalar`.
* (C) `detectsOn_of_probes`: `detects_of_probes`, with the scan asking for loss only on `T`.
* (D) `detectsOn_zero_one`: the hypotheses of `FlagRealization.detects` give
  `DetectsOn {0, 1}`; the scan uses the slope `1` at `x ≠ 0` and the slope `0` (through a probe at
  some `u ≠ 0` and `TestFamily.zero`) at `x = 0`.
* (E) `detectsOn_generic`, **conditional**: if one stage comes with a field embedding
  `σ : K₀ →+* S.K` under which the detector matrices and the two Laurent flags at `0` and `1` are
  base changes of generic ones, then the generic detector detects. Nothing here supplies such an
  injective stage, nor the generic flags: the flag at `0` is the constant flag of the packet
  (`TestFamily.zero`), the flag at `1` the arc flag of `TestFamily.one`, and producing a generic
  arc whose base change is that arc flag is a separate step (#3680 only compares two given
  specializations on the same ray). If no injective stage can be supplied, oai-miner's fallback
  (density of good detector points for each fixed `m` and each putative `H`, `D`) is deferred.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedCategory.Pinned

open Matrix
open scoped PowerSeries LaurentSeries Kronecker
open OAI.NumberTheory.Transcendence Groups PeriodBounds MarkedSystems FormalFlags
open OAI.AlgebraicGeometry.ZilberPink OAI.AlgebraicGeometry.ZilberPink.FlagGeneration
open Period Availability Nonstandard Transport

/-- `castL` commutes with a coefficient embedding on Laurent fields. -/
theorem castL_map {I J K L : Type} [Field K] [Field L] (σ : K →+* L) (N : Matrix I J K) :
    castL (N.map σ) = (castL N).map (LaurentSeries.mapHom σ) :=
  Matrix.ext fun _ _ => (LaurentSeries.mapHom_algebraMap σ _).symm

section Abstract

variable {I J K L : Type} [Fintype I] [Fintype J] [DecidableEq J] [Field K] [Field L]

/-- `Detects`, with the loss tested only at the slopes in `T`. -/
def DetectsOn (T : Set K) (N : Matrix I I K) (π : Matrix J I K)
    (F : K → ModuleFlag K⸨X⸩ I) (m : ℤ) : Prop :=
  ∀ (H : Matrix I I K) (D : Matrix J J K),
    H * N = 0 → π * H = D * π →
    (∀ c ∈ T, LossMod (castL N) (F c) m (castL H)) →
    ∃ a : K, D = a • (1 : Matrix J J K)

/-- (A) Loss on fewer slopes is a weaker test: `DetectsOn T` gives `Detects`. -/
theorem DetectsOn.detects [CharZero K] {T : Set K} {N : Matrix I I K} {π : Matrix J I K}
    {F : K → ModuleFlag K⸨X⸩ I} {m : ℤ} (h : DetectsOn T N π F m) : Detects N π F m :=
  fun H D h0 h1 loss => h H D h0 h1 fun c _ => loss c


/-- (B) Reflection along a field embedding `σ`: the generic flags `F` scaled by `σ` on
Laurent fields are the flags `G` at the slopes `σ c`, `c ∈ T`. -/
theorem DetectsOn.of_scale (σ : K →+* L) {T : Set K} {N : Matrix I I K}
    {π : Matrix J I K} {F : K → ModuleFlag K⸨X⸩ I} {G : L → ModuleFlag L⸨X⸩ I} {m : ℤ}
    (hG : ∀ c ∈ T, G (σ c) = (F c).vecScale (LaurentSeries.mapHom σ))
    (h : DetectsOn (σ '' T) (N.map σ) (π.map σ) G m) : DetectsOn T N π F m := by
  intro H D h0 h1 loss
  have loss' : ∀ c ∈ σ '' T, LossMod (castL (N.map σ)) (G c) m (castL (H.map σ)) := by
    rintro _ ⟨c, hc, rfl⟩
    rw [hG c hc, castL_map σ, castL_map σ]
    exact (LossMod.scale (LaurentSeries.mapHom σ)).mpr (loss c hc)
  obtain ⟨a, ha⟩ := h (H.map σ) (D.map σ)
    (by rw [← Matrix.map_mul, h0, Matrix.map_zero _ σ.map_zero])
    (by rw [← Matrix.map_mul, ← Matrix.map_mul, h1]) loss'
  exact liftScalar σ D a ha

variable [DecidableEq I] {R : Type} [CommRing R] [Algebra K R] [IsDomain R] [CharZero L]

/-- (C) `detects_of_probes`, with the scan asking for loss only at the slopes in `T`. -/
theorem detectsOn_of_probes (T : Set K)
    {C : Matrix I I K} {π : Matrix J I K} {F : K → ModuleFlag K⸨X⸩ I} {m : ℤ}
    (d : Loop K R L) (P : GL I L) (Q : GL J L) (N : Matrix I I L)
    (β : Matrix J I L)
    (reel : ∀ c ∈ T, d.DescendsToFractionField (F c))
    (pn : ∃ t : L, t ≠ 0 ∧ P.val * C.map d.σ = t • (N * P.val))
    (sq : β * P.val = Q.val * π.map d.σ)
    (scan : ∀ (B : Matrix I I L) (A : Matrix J J L), B * N = 0 → β * B = A * β →
      (∀ (p : d.Probe), ∀ c ∈ T, LossMod N ((p.view (F c)).map P.val) m B) →
      ∃ a : L, A = a • (1 : Matrix J J L)) :
    DetectsOn T C π F m := by
  intro H D h0 h1 loss
  let B := P.val * H.map d.σ * (P⁻¹).val
  let A := Q.val * D.map d.σ * (Q⁻¹).val
  have bp : B * P.val = P.val * H.map d.σ := by
    unfold B
    rw [Matrix.mul_assoc, P.inv_mul, Matrix.mul_one]
  have aq : A * Q.val = Q.val * D.map d.σ := by
    unfold A
    rw [Matrix.mul_assoc, Q.inv_mul, Matrix.mul_one]
  clear_value A B
  obtain ⟨t, ne, tn⟩ := pn
  have bn : B * N = 0 := by
    apply P.isUnit.mul_right_cancel
    rw [Matrix.zero_mul, Matrix.mul_assoc, ← smul_eq_zero_iff_right ne,
        ← Matrix.mul_smul, ← tn, ← Matrix.mul_assoc, bp, Matrix.mul_assoc,
        ← Matrix.map_mul, h0]
    simp
  have sq' : β * B = A * β := by
    apply mat_cancel_right (msurj_gl P)
    rw [Matrix.mul_assoc, bp, ← Matrix.mul_assoc β, sq, Matrix.mul_assoc,
        ← Matrix.map_mul, h1, Matrix.map_mul, ← Matrix.mul_assoc, ← aq,
        Matrix.mul_assoc, Matrix.mul_assoc, sq]
  obtain ⟨a, e⟩ := scan B A bn sq' fun p c hc =>
    ((LossMod.probe p (reel c hc)).mpr (loss c hc)).rotate
      (tn.trans (Matrix.mul_smul ..).symm) bp
  apply liftScalar d.σ D a
  apply Q.isUnit.mul_left_cancel
  rw [← aq, e, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one]

end Abstract

open FlagRealization

variable [Tangent.Current]

/-- (D) The stage detector (`FlagRealization.detects`) only needs the loss at the slopes
`0` and `1`. -/
theorem detectsOn_zero_one : ∀ᵂ M, ∀ [AutWorld M] [TwoAdic M] {S : Scale} {X : InternalSystem}
    {g : JumpContext S X} {t : Test S X}
    {n : Ix} [Finite n.E] {Y : EstimateFamily n} {L : link X Y}
    {j : S.Pick → Y.Step}
    {d m e : ℕ} {A : Coeff S.K n.E} {C : Matrix n.E n.E S.K}
    {F : ModuleFlag S.K n.E} {G : S.K → ModuleFlag S.K⸨X⸩ n.E}
    [Finite X.rank.E] (_ : DiscChoices S) (p : S.Pick) {f : Matrix X.rank.E n.E S.K},
    Packet g.x g.j t d m Y L j e A C F G → Y.ArcCertified S j e →
    BettiComparison (S.twist p) (periodMatrices Y j p) (bettiResidue Y) (bettiProjection Y L)
      C f →
    DetectsOn {0, 1} C f G m := by
  eventually M =>
  intro _ _ S X g t n _ Y L j d m e A C F G _ c p f h perf detectorComparison
  let y := Y.landing (j p)
  obtain ⟨l⟩ := c.pool p
  have arcData (t) : l.d.DescendsToFractionField (G t) ∧ (G t).Good := by
    obtain ⟨_, _, cu, e⟩ := h.arcs.cue t
    rw [← e]
    exact ⟨(perf.reads cu p).reel l, cu.ready.good⟩
  rw [← l.sigma] at detectorComparison
  obtain ⟨Q, q⟩ := detectorComparison.sq
  refine detectsOn_of_probes _ l.d _ Q _ _ (fun t _ => (arcData t).1)
    detectorComparison.is_residueOp q ?_
  intro H D z s loss
  obtain ⟨r, pos, wet⟩ := c.radius
  refine ‡scan Y L m y H D r h.scans ?_ pos z s ?_
  · have e := h.jumps p
    transfer +zeta +merge [e]
    rw [e]; exact ⟨_, rfl⟩
  obtain ⟨W, cu, one⟩ := h.arcs.one
  change Y.ArcInput S j (axis Y L) W at cu
  have rd := perf.reads cu p
  rw [‡axis_direction] at rd
  intro x small
  have w := wet x small
  refine ⟨rd.continuous w, rd.straight w, ?_⟩
  suffices ∃ (b : l.d.Probe) (t : S.K), t ∈ ({0, 1} : Set S.K) ∧
      ((b.view (G t)).map (periodMatrices Y j p).val) = Y.flag (Y.visit y (axis Y L) x) by
    obtain ⟨b, t, ht, e⟩ := this
    rw [← e]
    exact ⟨(b.view_good (arcData t).1 (arcData t).2).map (msurj_gl _), loss b t ht⟩
  by_cases n : x ≠ 0
  · exact ⟨l.probe w n, 1, by simp, by rw [← one, ← l.view_ne _ w n]; exact rd.view l w⟩
  obtain rfl : x = 0 := not_ne_iff.mp n
  obtain ⟨u, su, nu⟩ : ∃ u, cnorm u < r ∧ u ≠ 0 := by
    transfer [pos]
    refine ⟨(↑(r / 2) : ℂ), ?_, by exact_mod_cast (half_pos pos).ne'⟩
    rwa [Complex.norm_real, Real.norm_of_nonneg (half_pos pos).le, half_lt_self_iff]
  refine ⟨l.probe (wet u su) nu, 0, by simp, ?_⟩
  rw [h.arcs.zero, Loop.Probe.view_scale, l.sigma, ‡visit_zero]
  exact (centered Y j (g := g) h perf p).2

/-- (E), conditional on an injective stage. Generic detection from one stage with a field
embedding `σ : K₀ →+* S.K`: if the detector matrices and the Laurent flags at the slopes `0`,
`1` are the base changes of generic ones, the generic detector detects, with loss tested at
`0`, `1` only. -/
theorem detectsOn_generic : ∀ᵂ M, ∀ [AutWorld M] [TwoAdic M] {S : Scale} {X : InternalSystem}
    {g : JumpContext S X} {t : Test S X}
    {n : Ix} [Finite n.E] {Y : EstimateFamily n} {L : link X Y}
    {j : S.Pick → Y.Step}
    {d m e : ℕ} {A : Coeff S.K n.E} {C : Matrix n.E n.E S.K}
    {F : ModuleFlag S.K n.E} {G : S.K → ModuleFlag S.K⸨X⸩ n.E}
    [Finite X.rank.E] (_ : DiscChoices S) (p : S.Pick) {f : Matrix X.rank.E n.E S.K}
    {K₀ : Type} [Field K₀] (σ : K₀ →+* S.K)
    (C₀ : Matrix n.E n.E K₀) (π₀ : Matrix X.rank.E n.E K₀) (G₀ : K₀ → ModuleFlag K₀⸨X⸩ n.E),
    Packet g.x g.j t d m Y L j e A C F G → Y.ArcCertified S j e →
    BettiComparison (S.twist p) (periodMatrices Y j p) (bettiResidue Y) (bettiProjection Y L)
      C f →
    C = C₀.map σ → f = π₀.map σ →
    (∀ c ∈ ({0, 1} : Set K₀), G (σ c) = (G₀ c).vecScale (LaurentSeries.mapHom σ)) →
    DetectsOn {0, 1} C₀ π₀ G₀ m := by
  eventually M =>
  intro _ _ S X g t n _ Y L j d m e A C F G _ c p f K₀ _ σ C₀ π₀ G₀ h perf s hC hf hG
  have hD : DetectsOn {0, 1} C f G m := ‡detectsOn_zero_one (g := g) c p h perf s
  subst hC hf
  refine DetectsOn.of_scale σ hG ?_
  rwa [Set.image_pair, map_zero, map_one]

end SectionConjecture.LogBound.SeedCategory.Pinned

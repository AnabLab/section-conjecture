import SectionConjecture.LogBound.TraceCharts.RoomJoint
import SectionConjecture.LogBound.TraceCharts.ContinuedMarks
import SectionConjecture.LogBound.TraceCharts.JointWindow
import SectionConjecture.LogBound.TraceCharts.BlockWindow

/-!
# Differentiability of the continued vertex marks on a graph lift

Rescale the base coordinates independently of the angular variables.
An arbitrarily small graph neighbourhood then suffices for samples
whose displacements have already been fixed.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open Filter Topology Metric Polynomial
open Real (exp)

namespace RoomMarks

variable {ι κ : Type} [Fintype ι] [Fintype κ] {z₀ : ι → ℂ} {ρ ρ₀ : ℝ}

private theorem scale_graph {U : Set (ι → ℂ)} (hU : U ∈ 𝓝 z₀) (hρ₀ : 0 < ρ₀) :
    ∃ (y : (ι → ℂ) → ι → ℂ) (Z : (ι ⊕ κ → ℂ) → ι → ℂ),
      DifferentiableAt ℂ y z₀ ∧
      Set.MapsTo Z (ball (Sum.elim (y z₀) 0) ρ₀) U ∧
      AnalyticOnNhd ℂ Z (ball (Sum.elim (y z₀) 0) ρ₀) ∧
      ∀ z w, Z (Sum.elim (y z) w) = z := by
  obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.mp hU
  let a : ℂ := ↑(ε / ρ₀)
  have ha : ‖a‖ = ε / ρ₀ := by simp [a, abs_of_pos hε, abs_of_pos hρ₀]
  have hapos : 0 < ‖a‖ := ha.symm ▸ div_pos hε hρ₀
  let y : (ι → ℂ) → ι → ℂ := fun z => a⁻¹ • z
  let Z : (ι ⊕ κ → ℂ) → ι → ℂ := fun v => a • fun i => v (.inl i)
  have hZ (z : ι → ℂ) (u : κ → ℂ) : Z (Sum.elim (y z) u) = z :=
    smul_inv_smul₀ (norm_pos_iff.mp hapos) _
  refine ⟨y, Z, by unfold y; fun_prop, ?_, ?_, hZ⟩
  · intro v hv
    apply h
    rw [mem_ball, dist_pi_lt_iff hρ₀] at hv
    rw [mem_ball, dist_pi_lt_iff hε]
    intro i
    have hzi : a * y z₀ i = z₀ i := congrFun (hZ z₀ 0) i
    change dist (a * v (.inl i)) (z₀ i) < ε
    rw [← hzi, dist_eq_norm, ← mul_sub, norm_mul]
    have hi : ‖v (.inl i) - y z₀ i‖ < ρ₀ := by simpa [dist_eq_norm] using hv (.inl i)
    refine (mul_lt_mul_of_pos_left hi hapos).trans_eq ?_
    rw [ha, div_mul_cancel₀ _ hρ₀.ne']
  · intro v _
    refine analyticAt_pi_iff.mpr fun i => ?_
    change AnalyticAt ℂ (fun u : ι ⊕ κ → ℂ => a * u (.inl i)) v
    exact analyticAt_const.mul ((ContinuousLinearMap.proj (R := ℂ)
      (φ := fun _ : ι ⊕ κ => ℂ) (.inl i)).analyticAt v)

variable {J T R : Type} [CommRing T] [CommRing R]
  [Algebra R[X] T] [Algebra.Etale R[X] T] {D : PuncturedLineData T} {c : J → T}
  {G : Type} [Group G] {F : Torsor D.B G} {e : ℕ+} {j : J} (r : Room (c j) F e)
  {x : (ι → ℂ) → R →+* ℂ} {b : (ι → ℂ) → ℂ → T →+* ℂ} {A L : ℝ}

/-- The central sheet determines a differentiable marking at every
fixed angular sample with nonvanishing peg. The fallback point of
the base family may itself depend on the graph marking. -/
theorem differentiableAt_moving [IsDomain r.D] (ev : T →+* R)
    (hx : ∀ᶠ z in 𝓝 z₀, ∀ a, AnalyticAt ℂ (fun z => x z a) z)
    (hb : ∀ᶠ z in 𝓝 z₀, b z 0 = (x z).comp ev ∧
      ∀ s : ℂ, ‖s‖ < exp (-A * (1 + L)) →
        (∀ a, b z s (algebraMap R[X] T a) = eval₂ (x z) s a) ∧
        (∀ t, AnalyticAt ℂ (fun s => b z s t) s) ∧ VertexBounds c D.holes A L (b z s))
    (hρ : 0 < ρ) (hlt : ρ < ρ₀) {s t : (κ → ℂ) → ℂ}
    (hs : AnalyticOnNhd ℂ s (ball 0 ρ₀)) (ht : AnalyticOnNhd ℂ t (ball 0 ρ₀))
    (hs' : ∀ w ∈ ball 0 ρ₀, ‖s w‖ < exp (-A * (1 + L)))
    (ht' : ∀ w ∈ ball 0 ρ₀, ‖t w‖ ^ e.val ≤ exp (-A * (1 + L)))
    (p₀ : (ι → ℂ) → r.D →+* ℂ)
    {δ : (ι → ℂ) → r.E →+* ℂ} (hδ : ∀ a, ContinuousAt (fun z => δ z a) z₀)
    (habove : ∀ᶠ z in 𝓝 z₀, ∀ d,
      δ z (algebraMap r.D r.E d) = baseFamily r (b z ∘ s) t (p₀ z) 0 d)
    (q₀ : F →+* ℂ) {w : κ → ℂ} (hw : w ∈ ball (0 : κ → ℂ) ρ)
    (hpeg : ∀ pt : r.E →+* ℂ,
      (∀ d, pt (algebraMap r.D r.E d) = baseFamily r (b z₀ ∘ s) t (p₀ z₀) w d) →
      pt r.peg ≠ 0) (f : F) :
    DifferentiableAt ℂ
      (fun z => continued r (baseFamily r (b z ∘ s) t (p₀ z)) ρ (δ z) q₀ w f) z₀ := by
  have hρ₀ := hρ.trans hlt
  obtain ⟨U, hU, hbase⟩ := joint_base r ev hx hb
  obtain ⟨y, Z, hy, hZU, hZ, hZy⟩ := scale_graph (κ := κ) hU hρ₀
  let W : (ι ⊕ κ → ℂ) → κ → ℂ := fun v k => v (.inr k)
  let B := ball (Sum.elim (y z₀) (0 : κ → ℂ)) ρ₀
  have hWB : Set.MapsTo W B (ball 0 ρ₀) := by
    intro v hv
    rw [mem_ball, dist_pi_lt_iff hρ₀]
    exact fun k => (dist_pi_lt_iff hρ₀).mp hv (.inr k)
  have hW : AnalyticOnNhd ℂ W B := fun _ _ =>
    analyticAt_pi_iff.mpr fun k => (ContinuousLinearMap.proj (R := ℂ)
      (φ := fun _ : ι ⊕ κ => ℂ) (.inr k)).analyticAt _
  obtain ⟨hne, hp⟩ := hbase hZU hZ (hs.comp hW hWB) (ht.comp hW hWB)
    (fun v hv => hs' _ (hWB hv)) (fun v hv => ht' _ (hWB hv)) (p₀ z₀)
  let P : (ι ⊕ κ → ℂ) → r.D →+* ℂ :=
    fun v => baseFamily r (b (Z v) ∘ s) t (p₀ (Z v)) (W v)
  have hP (d : r.D) : AnalyticOnNhd ℂ (fun v => P v d) B := by
    intro v hv
    refine (hp d v hv).congr ?_
    filter_upwards [isOpen_ball.mem_nhds hv] with v hv
    unfold P
    rw [baseFamily_of_ne r _ _ _ (hne v hv),
      baseFamily_of_ne r _ _ _ (show (shade D (c j) e).eval₂
        ((b (Z v) ∘ s) (W v)) (t (W v)) ≠ 0 from hne v hv)]
    rfl
  have hEq (z : ι → ℂ) :
      (fun u => P (Sum.elim (y z) u)) = baseFamily r (b z ∘ s) t (p₀ z) := by
    funext u
    unfold P
    rw [hZy]
    rfl
  have hd := differentiableAt_continued r (P := P) hy hρ hlt hP hδ
    (by
      filter_upwards [habove] with z hz d
      exact (hz d).trans (congrArg (fun m => m d) (congrFun (hEq z) 0)).symm)
    q₀ hw (fun pt hpt => hpeg pt fun d =>
      (hpt d).trans (congrArg (fun m => m d) (congrFun (hEq z₀) w))) f
  simpa only [hEq] using hd

end RoomMarks

open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors LegendreBlock
open SampleDisc VolumeComparison Puiseux
open scoped TensorProduct Classical

variable {k : Type} [Field k] [CharZero k] {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {J I H : Type} {D : B.Paths J I H}
  {σ : k →+* ℂ} {O : OriginChart G} {s : V.family.Normalized O}
  {ι : Type} {z : ι → O.R} {C : D.OnCover s z σ}
  {T : Type} [CommRing T] {p : B.ring[X] →+* T} {q : T →+* B.ring}
  {P : PuncturedLineData B.ring} {Q : PuncturedLineData T}

open OAI.AlgebraicGeometry.ZilberPink Coefficients LegendreFamily Transport

namespace SeedLine

variable {c₀ : T} (R : SeedLine C p q P Q c₀) [IsAlgClosed k] [IsDomain T]
    {F : SeedFrames R.cage.W} {b₁ : ℕ} {e₀ : ℕ+}
    (he : Nat.card (GL F.I (ZMod (2 ^ b₁))) ∣ e₀.val) (j : J)

local notation "N₁" => C.P.Cover B.ring
local notation "rr" => R.seedRoom he j
local notation "fromOrigin" => RingHom.comp (C.P.fromSpread B.ring) R.M.A.incl

variable {I₀ Λ : Type} [Fintype I₀] [Fintype Λ] {e : Λ → ℕ+} {W : Λ → ℝ}
  {iσ iκ : Λ} {H₀ L₀ ρ ρ₀ : ℝ} {z₀ : I₀ → ℂ}

/-- Each angular sample of a vertex gives a differentiable function
of the base coordinates of the lifted graph. The larger radius only
enters the bound on the scaled displacements. -/
theorem seedDifferentiableAt_sample (u : (I₀ → ℂ) → N₁ →+* ℂ)
    (δ : ∀ z, Sol (u z) (R.seedSheet he j))
    (b : (I₀ → ℂ) → ℂ → R.M.D.R →+* ℂ)
    (hx : ∀ᶠ z in 𝓝 z₀, ∀ a, AnalyticAt ℂ (fun w => u w ((fromOrigin) a)) z)
    (hδ : ∀ a, ContinuousAt (fun z => (δ z).toRingHom.comp (R.seedRes he j) a) z₀)
    (hb : ∀ᶠ z in 𝓝 z₀, b z 0 = ((u z).comp (fromOrigin)).comp R.M.D.ev ∧
      ∀ s : ℂ, ‖s‖ < exp (-H₀ * (1 + L₀)) →
        (∀ a, b z s (algebraMap R.M.A.R[X] R.M.D.R a) = eval₂ ((u z).comp (fromOrigin)) s a) ∧
        (∀ t, AnalyticAt ℂ (fun s => b z s t) s) ∧
        VertexBounds R.M.centre R.M.line.holes H₀ L₀ (b z s))
    (hρ : 1 < ρ) (hlt : ρ < ρ₀)
    (hr : ∀ z ∈ ball (0 : Λ → ℂ) ρ₀, ∀ l, H₀ * (1 + L₀) < W l →
      ‖scale e W l z‖ ^ (e l).val < exp (-H₀ * (1 + L₀)))
    (hσ : e iσ = 1) (hκ : (e iκ).val = e₀.val)
    (hs : H₀ * (1 + L₀) < W iσ) (hk : H₀ * (1 + L₀) < W iκ)
    (ζ : Circle) (θ : Λ → Circle)
    (q₀ : (R.seedLevel F b₁).A →+* ℂ)
    (f : (R.seedLevel F b₁).A) :
    let rot : ℂ := if R.M.centre j ∈ R.M.line.holes then ζ else 0
    let t := fun w => rot * scale e W iκ w
    let P := fun z => RoomMarks.baseFamily (rr) (b z ∘ scale e W iσ) t
      ((u z).comp (R.seedCentreMap he j))
    DifferentiableAt ℂ (fun z => RoomMarks.continued (rr) (P z) ρ
      ((δ z).toRingHom.comp (R.seedRes he j)) q₀ (ray θ 1) f) z₀ := by
  intro rot t P
  have := R.seedRoom_domain he j
  have := R.M.D.etale
  have hrot : ‖rot‖ ≤ 1 := by unfold rot; split <;> simp
  have hd : rot = 0 ∨ R.seedOrder e₀ j = e iκ := by
    by_cases hj : R.M.centre j ∈ R.M.line.holes
    · right
      have hjc : R.M.centre j = R.M.cusp :=
        (R.spread (F.level b₁)).centre_eq_cusp _ hj
      apply Subtype.ext
      simp only [seedOrder, hjc]
      exact hκ.symm
    · left
      simp [rot, hj]
  have h₀ := hb.self_of_nhds
  have hStart : b z₀ 0 = (u z₀).comp R.coverBase := h₀.1
  have hGood : ∀ s : ℂ, ‖s‖ < exp (-H₀ * (1 + L₀)) →
      (∀ t, AnalyticAt ℂ (fun w => b z₀ w t) s) ∧
        VertexBounds R.M.centre R.M.line.holes H₀ L₀ (b z₀ s) :=
    fun s h => (h₀.2 s h).2
  have hp := R.seedSampled_room he j
    (δ z₀)
    hStart hGood (hρ.trans hlt) hr hσ hκ hs hk ζ
  refine RoomMarks.differentiableAt_moving (rr) R.M.D.ev hx hb
    (zero_lt_one.trans hρ) hlt (s := scale e W iσ) (t := t)
    (fun z _ => analytic_scale e W iσ z)
    (fun z _ => analyticAt_const.mul (analytic_scale e W iκ z)) ?_ ?_
    (fun z => (u z).comp (R.seedCentreMap he j)) hδ ?_ q₀
    (maps_ray θ hρ (by simp)) (hp.2.2.2.2.2 θ) f
  · intro z hz
    simpa [hσ] using hr z hz iσ hs
  · intro z hz
    unfold t
    rcases hd with h | h
    · rw [h, zero_mul, norm_zero, zero_pow (R.seedOrder e₀ j).pos.ne']
      exact (Real.exp_pos _).le
    rw [h, norm_mul]
    exact (pow_le_pow_left₀ (by positivity)
      (mul_le_of_le_one_left (norm_nonneg _) hrot) _).trans (hr z hz iκ hk).le
  · filter_upwards [hb] with z hz
    have h0 : (b z ∘ scale e W iσ) 0 = (u z).comp R.coverBase := by
      rw [Function.comp_apply, scale_zero]
      exact hz.1
    intro x
    rw [RoomSheets.baseFamily_central (rr) (R.seedClear F b₁ j)
      (b z ∘ scale e W iσ) t _ (u z) h0 (by simp [t, scale_zero])]
    exact RingHom.congr_fun (R.seedRes_above he j (δ z)) x

end SeedLine

namespace BlockModel

variable [IsAlgClosed k] [IsDomain T]
  {A : Type} {Y : A → T} (R : BlockModel C p q P Q Y)
  {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {c : E} {a : LegendreBlock.Pair c}

variable {Λ₀ : Type} [DecidableEq Λ₀]
  (paths : Λ₀ → Pass R.cage.W (chart c).U)
  (frames : ∀ i, BlockFrames R.cage a (paths i))
  (levels : Λ₀ → ℕ) (vertices : Λ₀ → J)

local notation "N₁" => C.P.Cover B.ring
local notation "rAt" i => R.room (frames i) (levels i) (vertices i)
local notation "cmAt" i => R.centreMap (frames i) (levels i) (vertices i)
local notation "sheetAt" i => R.sheet (frames i) (levels i) (vertices i)
local notation "Joint" => (⨂[N₁] i, sheetAt i)

local notation "xb" => R.coverReading paths frames levels vertices
local notation "cb" => R.chartReading paths frames levels vertices
local notation "δb" i => R.roomReading paths frames levels vertices i
local notation "Γ" b => GL (Ix × Ix) (ZMod (2 ^ b))

/-- The restriction of a joint graph point to a sheet is a point
over its reading of the translated cover. -/
def sheetReading (i : Λ₀) (u : Joint →+* ℂ) : Sol (xb u) (sheetAt i) :=
  let l := PiTensorProduct.singleAlgHom (R := N₁) (A := fun j => sheetAt j) i
  ⟨u.comp l.toRingHom, fun d => congrArg u (l.commutes d)⟩

variable {I₀ Λ : Type} [Fintype I₀] [Fintype Λ] {e : Λ → ℕ+} {W : Λ → ℝ}
  {iσ iκ : Λ} {H₀ L₀ ρ ρ₀ : ℝ} {z₀ : I₀ → ℂ}

/-- Each angular sample of a vertex gives a differentiable function
of the base coordinates of the lifted graph. The larger radius only
enters the bound on the scaled displacements. -/
theorem differentiableAt_sample (i : Λ₀) (u : (I₀ → ℂ) → Joint →+* ℂ)
    (b : (I₀ → ℂ) → ℂ → R.M.D.R →+* ℂ)
    (hx : ∀ᶠ z in 𝓝 z₀, ∀ a, AnalyticAt ℂ (fun w => cb (u w) a) z)
    (hδ : ∀ a, ContinuousAt (fun z => (δb i) (u z) a) z₀)
    (hb : ∀ᶠ z in 𝓝 z₀, b z 0 = (cb (u z)).comp R.M.D.ev ∧
      ∀ s : ℂ, ‖s‖ < exp (-H₀ * (1 + L₀)) →
        (∀ a, b z s (algebraMap R.M.A.R[X] R.M.D.R a) = eval₂ (cb (u z)) s a) ∧
        (∀ t, AnalyticAt ℂ (fun s => b z s t) s) ∧
        VertexBounds R.M.centre R.M.line.holes H₀ L₀ (b z s))
    (hρ : 1 < ρ) (hlt : ρ < ρ₀)
    (hr : ∀ z ∈ ball (0 : Λ → ℂ) ρ₀, ∀ l, H₀ * (1 + L₀) < W l →
      ‖scale e W l z‖ ^ (e l).val < exp (-H₀ * (1 + L₀)))
    (hσ : e iσ = 1) (hκ : (e iκ).val = Nat.card (Γ (levels i)))
    (hs : H₀ * (1 + L₀) < W iσ) (hk : H₀ * (1 + L₀) < W iκ)
    (ζ : Circle) (θ : Λ → Circle)
    (q₀ : (R.lineLevel (frames i) (levels i)).A →+* ℂ)
    (f : (R.lineLevel (frames i) (levels i)).A) :
    let rot : ℂ := if R.M.centre (vertices i) ∈ R.M.line.holes then ζ else 0
    let t := fun w => rot * scale e W iκ w
    let P := fun z => RoomMarks.baseFamily (rAt i) (b z ∘ scale e W iσ) t
      ((xb (u z)).comp (cmAt i))
    DifferentiableAt ℂ (fun z => RoomMarks.continued (rAt i) (P z) ρ
      ((δb i) (u z)) q₀ (ray θ 1) f) z₀ :=
  R.toSeedLine.seedDifferentiableAt_sample (F := (frames i).toSeedFrames) (b₁ := levels i)
    (e₀ := (frames i).toSeedFrames.order (levels i)) (e := e) (W := W)
    (iσ := iσ) (iκ := iκ) (H₀ := H₀) (L₀ := L₀) (ρ := ρ) (ρ₀ := ρ₀)
    dvd_rfl (vertices i) (fun z => xb (u z))
    (fun z => R.sheetReading paths frames levels vertices i (u z))
    b hx hδ hb hρ hlt hr hσ hκ hs hk ζ θ q₀ f

end BlockModel

end SectionConjecture.LogBound.TraceCharts

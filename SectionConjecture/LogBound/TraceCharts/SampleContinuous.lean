import SectionConjecture.LogBound.TraceCharts.RouteSample
import SectionConjecture.LogBound.TraceCharts.SeedMark
import Mathlib.Topology.Homotopy.Lifting

/-!
# Continuity of a fixed angular sample as the graph point varies

Lift the real radius of the angular sample in two steps, first to
the moving chart and then to the room. Continuity of the initial
graph readings is enough for joint continuity of both lifts.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open Filter Topology Metric Polynomial
open Real (exp)
open SampleDisc

/-- A family of paths through an étale algebra over a polynomial ring.
The continuous starts and separately lifted paths determine a continuous
lift of the whole family. -/
theorem EtaleLift.continuous_lift_eval₂ {A T Y : Type} [CommRing A] [CommRing T]
    [TopologicalSpace Y] (π : A[X] →+* T) (hπ : π.Etale)
    (a : Y → unitInterval → A →+* ℂ) (t : unitInterval → ℂ) (v : Y → unitInterval → T →+* ℂ)
    (ha : ∀ x, Continuous (fun p : unitInterval × Y => a p.2 p.1 x))
    (ht : Continuous t) (hv : ∀ y x, Continuous (fun s => v y s x))
    (hv₀ : ∀ x, Continuous (fun y => v y 0 x))
    (he : ∀ y s P, v y s (π P) = P.eval₂ (a y s) (t s)) (x : T) :
    Continuous (fun p : unitInterval × Y => v p.2 p.1 x) := by
  let _ := π.toAlgebra
  have : Algebra.Etale A[X] T := hπ
  let q : unitInterval × Y → Sol (algebraMap ℤ ℂ) T :=
    fun p => ⟨v p.2 p.1, fun _ => by simp⟩
  have hloc : IsLocalHomeomorph (Sol.restrict A[X] (ι := algebraMap ℤ ℂ) (B := T)) :=
    Analytic.HolIsoAt.isLocalHomeomorph (Sol.holIsoAt_restrict A[X])
  have hbase : Continuous (Sol.restrict A[X] ∘ q) := by
    apply Sol.isEmbedding.continuous_iff.mpr
    refine continuous_pi fun P => ?_
    change Continuous (fun p : unitInterval × Y => v p.2 p.1 (π P))
    simp only [he]
    induction P using Polynomial.induction_on' with
    | add p r hp hr =>
      simp only [eval₂_add]
      exact hp.add hr
    | monomial n b =>
      simp only [eval₂_monomial]
      exact (ha b).mul ((ht.comp continuous_fst).pow n)
  have hq : Continuous q := hloc.continuous_lift (T2Space.isSeparatedMap _) ⟨_, hbase⟩
    (g := q) rfl (Sol.isEmbedding.continuous_iff.mpr (continuous_pi hv₀))
    (fun y => Sol.isEmbedding.continuous_iff.mpr (continuous_pi (hv y)))
  exact (continuous_apply x).comp (Sol.isEmbedding.continuous_iff.mp hq)

namespace RoomMarks

variable {A G : Type} [CommRing A] [Group G] {C : PuncturedLineData A} {c : A}
  {F : Torsor C.B G} {e : ℕ+} (r : Room c F e) {Λ : Type} [Fintype Λ]

/-- Continuity at a fixed angle follows by lifting the radius.
The starting room points and the bases along that radius vary continuously. -/
theorem continuous_continued {Y : Type} [TopologicalSpace Y]
    (a : Y → (Λ → ℂ) → A →+* ℂ) (t : (Λ → ℂ) → ℂ) (p₀ : Y → r.D →+* ℂ)
    {ρ : ℝ} (hρ : 1 < ρ) (δ : Y → r.E →+* ℂ) (q₀ : F →+* ℂ) (θ : Λ → Circle)
    (ha : ∀ x, Continuous (fun p : unitInterval × Y => a p.2 (ray θ p.1.val) x))
    (ht : Continuous t) (hδ : ∀ x, Continuous (fun y => δ y x))
    (hshade : ∀ y z, z ∈ ball 0 ρ → (shade C c e).eval₂ (a y z) (t z) ≠ 0)
    (hs : ∀ y, Nonempty (DiskSheets r.E 0 ρ (baseFamily r (a y) t (p₀ y))))
    (h0 : ∀ y x, δ y (algebraMap r.D r.E x) = baseFamily r (a y) t (p₀ y) 0 x)
    (hpeg : ∀ y (pt : r.E →+* ℂ), (∀ x, pt (algebraMap r.D r.E x) =
      baseFamily r (a y) t (p₀ y) (ray θ 1) x) → pt r.peg ≠ 0)
    (f : F) :
    Continuous fun y => continued r (baseFamily r (a y) t (p₀ y)) ρ (δ y) q₀ (ray θ 1) f := by
  let u (s : unitInterval) := ray θ s.val
  have hu : Continuous u := by unfold u SampleDisc.ray; fun_prop
  have hu₀ : u 0 = 0 := by ext; simp [u, SampleDisc.ray]
  have hu₁ : u 1 = ray θ 1 := by simp [u]
  have hin (s) : u s ∈ ball 0 ρ := maps_ray θ hρ (by
    simpa [abs_of_nonneg s.property.1] using s.property.2)
  let Sh (y) := (hs y).some
  have hρ' := zero_lt_one.trans hρ
  let i (y) := (Sh y).through hρ' (δ y) (h0 y)
  let v (y) (s : unitInterval) := (Sh y).b (i y) (u s)
  have hv (y x) : Continuous (fun s => v y s x) :=
    continuous_iff_continuousAt.mpr fun s =>
      ((Sh y).holo (i y) x _ (hin s)).continuousAt.comp hu.continuousAt
  have hv₀ (x) : Continuous (fun y => v y 0 x) := by
    refine (hδ x).congr fun y => ?_
    unfold v i
    rw [hu₀, DiskSheets.b_through]
  have he (y s P) : v y s (r.rail P) = P.eval₂ (a y (u s)) (t (u s)) := by
    refine rail_of_above r (ht := hshade y _ (hin s)) (fun x => ?_) P
    exact ((Sh y).above (i y) (hin s) x).trans
      (RingHom.congr_fun (baseFamily_of_ne r (a y) t (p₀ y) (hshade y _ (hin s))) x)
  have hc (x) : Continuous (fun y => v y 1 x) :=
    (EtaleLift.continuous_lift_eval₂ r.rail r.rail_etale (fun y => a y ∘ u)
      (t ∘ u) v ha (ht.comp hu) hv hv₀ he x).comp (continuous_const.prodMk continuous_id)
  have hw : ray θ 1 ∈ ball 0 ρ := hu₁ ▸ hin 1
  have hn (y) : v y 1 r.peg ≠ 0 := by
    unfold v
    rw [hu₁]
    exact hpeg y _ ((Sh y).above (i y) hw)
  obtain ⟨x, n, hx⟩ := exists_mark_eq_div r f
  refine ((hc x).div ((hc r.peg).pow n) (fun y => pow_ne_zero n (hn y))).congr fun y => ?_
  have hne := hn y
  unfold v at hne ⊢
  rw [hu₁] at hne ⊢
  rw [continued_eq_sheetMarks r (Sh y) hρ' (δ y) (h0 y) q₀ hw,
    sheetMarks_of_ne r (Sh y) hρ' (δ y) (h0 y) q₀ hne, hx]
  rfl

end RoomMarks

open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors LegendreBlock
open VolumeComparison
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

variable [IsAlgClosed k] [IsDomain T] {c₀ : T} (R : SeedLine C p q P Q c₀)
    {F : SeedFrames R.cage.W} {b₁ : ℕ} {e₀ : ℕ+}
    (he : Nat.card (GL F.I (ZMod (2 ^ b₁))) ∣ e₀.val) (j : J)

variable {Λ : Type} [Fintype Λ] {e : Λ → ℕ+} {W : Λ → ℝ}
  {iσ iκ : Λ} {H₀ L₀ ρ : ℝ} {Z : Type} [TopologicalSpace Z] {D₀ : Set Z}

/-- Continuation on one seed line only needs continuity on the base and
its own room. The remaining sheets may have different frame groups. -/
theorem continuousOn_seedSample (χ : Z → C.P.Cover B.ring →+* ℂ)
    (δ : ∀ y, Sol (χ y) (R.seedSheet he j))
    (hc : ∀ x, ContinuousOn (fun y => χ y x) D₀)
    (hδ : ∀ x, ContinuousOn (fun y => (δ y).toRingHom (R.seedRes he j x)) D₀)
    (b : Z → ℂ → R.M.D.R →+* ℂ)
    (hb : ∀ y ∈ D₀, R.seedDiscAt H₀ L₀ (χ y) (b y))
    (hρ : 1 < ρ)
    (hr : ∀ z ∈ ball (0 : Λ → ℂ) ρ, ∀ l, H₀ * (1 + L₀) < W l →
      ‖scale e W l z‖ ^ (e l).val < exp (-H₀ * (1 + L₀)))
    (hσ : e iσ = 1) (hs : H₀ * (1 + L₀) < W iσ) (hk : H₀ * (1 + L₀) < W iκ)
    (hκ : (e iκ).val = e₀.val)
    (ζ : Circle) (θ : Λ → Circle) (p₀ : (R.seedLevel F b₁).A →+* ℂ)
    (f : (R.seedLevel F b₁).A) :
    ContinuousOn (fun y =>
      R.seedSample he j (δ y) (b y) e W iσ iκ ρ ζ θ p₀ f) D₀ := by
  let cb (y : D₀) := (χ y.val).comp ((C.P.fromSpread B.ring).comp R.M.A.incl)
  have h (y : D₀) := R.seedSampled_room he j (δ y.val)
    (hb _ y.property).1 (fun s h => ((hb _ y.property).2 s h).2) hρ hr hσ hκ hs hk ζ
  let rot : ℂ := if R.M.centre j ∈ R.M.line.holes then ζ else 0
  let t := fun z => rot * scale e W iκ z
  let α (y : D₀) := b y.val ∘ scale e W iσ
  let s (τ : unitInterval) := scale e W iσ (ray θ τ.val)
  have hsc : Continuous s := by
    unfold s scale SampleDisc.ray
    fun_prop
  have hlt (τ : unitInterval) : ‖s τ‖ < exp (-H₀ * (1 + L₀)) := by
    have ht : (τ.val : ℂ) ∈ closedBall 0 1 := by
      simpa [abs_of_nonneg τ.property.1] using τ.property.2
    simpa [hσ] using hr _ (maps_ray θ hρ ht) iσ hs
  have ha (x) : Continuous (fun p : unitInterval × D₀ => α p.2 (ray θ p.1.val) x) := by
    refine EtaleLift.continuous_lift_eval₂ (algebraMap R.M.A.R[X] R.M.D.R)
      (RingHom.etale_algebraMap.mpr R.M.D.etale) (fun y _ => cb y) s
      (fun y τ => b y.val (s τ)) ?_ hsc ?_ ?_ ?_ x
    · intro d
      have hcb : Continuous (fun y => cb y d) :=
        (hc (C.P.fromSpread B.ring (R.M.A.incl d))).domRestrict
      exact hcb.comp continuous_snd
    · intro y d
      exact continuous_iff_continuousAt.mpr fun τ =>
        ((((hb _ y.property).2 _ (hlt τ)).2.1 d).continuousAt.comp hsc.continuousAt)
    · intro d
      have hzero : s 0 = 0 := by simp [s, scale_ray]
      simp only [hzero]
      refine (hc (C.P.fromSpread B.ring (R.M.A.incl (R.M.D.ev d)))).domRestrict.congr
        fun y => ?_
      rw [(hb _ y.property).1]
      rfl
    · exact fun y τ => ((hb _ y.property).2 _ (hlt τ)).1
  apply continuousOn_iff_continuous_domRestrict.mpr
  exact RoomMarks.continuous_continued (R.seedRoom he j) α t
    (fun y => (χ y.val).comp (R.seedCentreMap he j))
    hρ (fun y => (δ y.val).toRingHom.comp (R.seedRes he j)) p₀ θ ha (by unfold t scale; fun_prop)
    (fun x => (hδ x).domRestrict)
    (fun y => (h y).1) (fun y => (h y).2.2.2.1)
    (fun y => (h y).2.2.2.2.1) (fun y => (h y).2.2.2.2.2 θ) f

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
local notation "sheetAt" i => R.sheet (frames i) (levels i) (vertices i)
local notation "Joint" => (⨂[N₁] i, sheetAt i)

local notation "xb" => R.coverReading paths frames levels vertices
local notation "Γ" b => GL (Ix × Ix) (ZMod (2 ^ b))

local notation "levelAt" i => R.lineLevel (frames i) (levels i)

variable {Λ : Type} [Fintype Λ] {e : Λ → ℕ+} {W : Λ → ℝ}
  {iσ iκ : Λ} {H₀ L₀ ρ : ℝ} {Z : Type} [TopologicalSpace Z] {D₀ : Set Z}

/-- At fixed angular samples the actual marking is continuous on
every continuous family of graph points, for any choice of moving
discs satisfying the pointwise disc conditions. -/
theorem continuousOn_sampleMark (graph : Z → Joint →+* ℂ)
    (hg : ∀ x, ContinuousOn (fun y => graph y x) D₀)
    (b : (Joint →+* ℂ) → ℂ → R.M.D.R →+* ℂ)
    (hb : ∀ y ∈ D₀, R.discAt paths frames levels vertices H₀ L₀ b (graph y))
    (hρ : 1 < ρ)
    (hr : ∀ z ∈ ball (0 : Λ → ℂ) ρ, ∀ l, H₀ * (1 + L₀) < W l →
      ‖scale e W l z‖ ^ (e l).val < exp (-H₀ * (1 + L₀)))
    (hσ : e iσ = 1) (hs : H₀ * (1 + L₀) < W iσ) (hk : H₀ * (1 + L₀) < W iκ)
    (i : Λ₀) (hκ : (e iκ).val = Nat.card (Γ (levels i)))
    (ζ : Circle) (θ : Λ → Circle) (p₀ : (levelAt i).A →+* ℂ) (f : (levelAt i).A) :
    ContinuousOn (fun y =>
      R.sampleMark paths frames levels vertices b e W iσ iκ ρ i ζ θ p₀ (graph y) f) D₀ := by
  exact R.toSeedLine.continuousOn_seedSample (F := (frames i).toSeedFrames) (b₁ := levels i)
    (e₀ := (frames i).toSeedFrames.order (levels i)) (e := e) (W := W)
    (iσ := iσ) (iκ := iκ) (H₀ := H₀) (L₀ := L₀) (ρ := ρ) dvd_rfl (vertices i)
    (fun y => xb (graph y)) (fun y => R.sheetReading paths frames levels vertices i (graph y))
    (fun x => hg (algebraMap N₁ Joint x))
    (fun x => hg (R.roomToJoint paths frames levels vertices i x))
    (fun y => b (graph y)) hb hρ hr hσ hs hk hκ ζ θ p₀ f

end BlockModel

end SectionConjecture.LogBound.TraceCharts

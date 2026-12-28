import SectionConjecture.LogBound.TraceCharts.VertexMarking
import SectionConjecture.LogBound.TraceCharts.BlockWindow

/-!
# Reading the actual marking from the sampled frame room

Trmark 189–209 and 437–466. The angular ray moves just the sigma
coordinate and the rooted variable at cusp vertices. At ordinary
vertices the rooted increment stays zero.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors Polynomial LegendreBlock

open SampleDisc VolumeComparison Puiseux Metric
open Real (exp)
open scoped Classical

open Arith MovingGates

namespace SampleDisc

variable {S : Bottom} (U : Coords S)

/-- The window keeps only the sigma coordinate and the rooted line
variable. The remaining Taylor increments vanish. -/
def increments (s t : ℂ) (j : U.Var) : ℂ :=
  j.elim t fun i => if i = 0 then s else 0

private theorem depth_lt {J : Type} {e : J → ℕ+} {D : J → ℝ} {i : J} {n : ℕ+}
    {w : ℝ} {x : ℂ} (hx : ‖x‖ ≤ rad e D i) (hn : n = e i) (h : w < D i) :
    ∃ r : ℝ, w < r ∧ ‖x‖ < exp (-(r / (n.val : ℝ))) := by
  obtain ⟨r, hr, hr'⟩ := exists_between h
  subst n
  exact ⟨r, hr, hx.trans_lt (Real.exp_lt_exp.mpr (neg_lt_neg
    ((div_lt_div_iff_of_pos_right (by exact_mod_cast (e i).pos : 0 < ((e i).val : ℝ))).mpr hr')))⟩

/-- Strict price at the two moving positions provides an outer corner
in all the Taylor variables. No loss depends on the root order. -/
private theorem corner {Λ : Type} {e : Λ → ℕ+} {W : Λ → ℝ} {iσ iκ : Λ}
    (θ : Λ → Circle) {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1)
    (d : U.Var → ℕ+) (hσ : d (some 0) = e iσ) (hκ : d none = e iκ)
    (H : U.Var → ℝ) (hs : H (some 0) < W iσ) (hk : H none < W iκ) :
    let w := increments U (tint e W θ iσ) (ζ * tint e W θ iκ)
    ∃ r : U.Var → ℝ, (∀ i, H i < r i) ∧ ∀ i, ‖w i‖ < rad d r i := by
  intro w
  have h (i : U.Var) : ∃ r : ℝ, H i < r ∧ ‖w i‖ < exp (-(r / ((d i).val : ℝ))) := by
    rcases i with _ | i
    · apply depth_lt (e := e) (D := W) _ hκ hk
      change ‖ζ * tint e W θ iκ‖ ≤ _
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hζ).trans (norm_tint e W θ iκ).le
    by_cases hi : i = 0
    · subst i
      exact depth_lt (norm_tint e W θ iσ).le hσ hs
    exact ⟨H (some i) + 1, lt_add_one _, by simp [w, increments, hi, Real.exp_pos]⟩
  choose r hr hr' using h
  exact ⟨r, hr, hr'⟩

end SampleDisc

section Moving

variable {k E T : Type} [Field k] [CharZero k] [CommRing E] [CommRing T] {g : ℕ}
  {f : MvPolynomial (Fin g) k →+* E} {A : RationalChart f}
  {p : E[X] →+* T} {q : T →+* E} (D : MovingChart A p q)

/-- Along the moving disc only the first chart coordinate varies. -/
theorem along_sigma {a : ℂ → D.R →+* ℂ} {x : A.R →+* ℂ} {s : ℂ}
    (ha : ∀ y, a s (D.ψ y) = eval₂ x s y)
    (h₀ : ∀ y, a 0 (D.ψ y) = eval₂ x 0 y) (i : Fin (g + 1)) :
    a s (D.u i) = a 0 (D.u i) + if i = 0 then s else 0 := by
  cases i using Fin.cases with
  | zero =>
    change a s (D.ψ X) = a 0 (D.ψ X) + _
    rw [ha, h₀, eval₂_X, eval₂_X, ite_eq_left rfl, zero_add]
  | succ i =>
    change a s (D.ψ (C (A.chart (MvPolynomial.X i)))) =
      a 0 (D.ψ (C (A.chart (MvPolynomial.X i)))) + _
    rw [ha, h₀, eval₂_C, eval₂_C, ite_eq_right (Fin.succ_ne_zero i), add_zero]

end Moving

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

variable [IsAlgClosed k] [IsDomain T]
  {c₀ : T} (R : SeedLine C p q P Q c₀)
  {F : SeedFrames R.cage.W} {b : ℕ} {e₀ : ℕ+}
  (he : Nat.card (GL F.I (ZMod (2 ^ b))) ∣ e₀.val)
  (j : J) {Λ : Type} [Fintype Λ] {e : Λ → ℕ+} {W : Λ → ℝ}
  {iσ iκ : Λ} {H₀ L₀ ρ : ℝ}

local notation "r" => R.seedRoom he j

variable {b₀ : ℕ} (h₀ : 1 ≤ b₀) (hb : b₀ ≤ b) (χ : C.P.Cover B.ring →+* qbar)
  (δ : Sol χ (R.seedSheet he j))

local notation "U₀" => R.M.D.coords R.M.line R.M.cusp (F.level b₀)
local notation "M₀" => R.seedMarked he h₀ hb (χ.comp R.coverBase)
local notation "X₀" => R.spread (F.level b₀)
local notation "lift₀" => R.seedRoomLift he j h₀ hb χ δ

/-- At the angular sample the continued sheet evaluates the formal
route marking. The room lift needs absolute convergence only on a
neighbourhood of its own origin. -/
theorem seedContinued_sample
    (τ : qbar →+* ℂ)
    {a : ℂ → R.M.D.R →+* ℂ} (ha₀ : a 0 = (τ.comp χ).comp R.coverBase)
    {ψ : R.M.A.R →+* ℂ}
    (ha : ∀ s : ℂ, ‖s‖ < exp (-H₀ * (1 + L₀)) →
      (∀ x, a s (R.M.D.ψ x) = eval₂ ψ s x) ∧
      (∀ t, AnalyticAt ℂ (fun z => a z t) s) ∧
        VertexBounds R.M.centre R.M.line.holes H₀ L₀ (a s))
    (hρ : 1 < ρ) (hr : ∀ z ∈ ball (0 : Λ → ℂ) ρ, ∀ i, H₀ * (1 + L₀) < W i →
      ‖scale e W i z‖ ^ (e i).val < exp (-H₀ * (1 + L₀)))
    (hσ : e iσ = 1) (hκ : (e iκ).val = e₀.val)
    (hs : H₀ * (1 + L₀) < W iσ) (hk : H₀ * (1 + L₀) < W iκ)
    (ζ : Circle) (θ : Λ → Circle)
    {ink : Ink (U₀).Var}
    (hlit : ∀ {l : ℕ} {Z : Type} (j : Fin (l + 1) → J) (shear : Fin (l + 1) → Equiv.Perm Z)
      (γ : ((X₀).route j shear).Markings M₀ U₀), Lit ink ((X₀).route j shear) γ)
    (hs' : ink.h (Emb.ofCompleted none τ) (some 0) < W iσ)
    (hk' : ink.h (Emb.ofCompleted none τ) none < W iκ)
    (hsmall : ∃ d > 0, ∀ z : (U₀).Var → ℂ, (∀ i, ‖z i‖ < d) →
      (∀ x, Absolute τ z (RoomEndpoint.series lift₀ x)) ∧
      (z none ≠ 0 → ∀ f, Absolute τ z ((lift₀).marking f)))
    (q₀ : (R.seedLevel F b).A →+* ℂ) :
    let u := a ∘ scale e W iσ
    let rot : ℂ := if R.M.centre j ∈ R.M.line.holes then ζ else 0
    let t := fun z => rot * scale e W iκ z
    let P := RoomMarks.baseFamily r u t ((τ.comp χ).comp (R.seedCentreMap he j))
    let w := increments U₀ (tint e W θ iσ) ((ζ : ℂ) * tint e W θ iκ)
    let φ : (M₀).F.A →+* Puiseux (U₀).Var qbar := (R.seedSampledVertex he j h₀ hb χ δ).1
    ∀ f, Absolute τ w (φ f) ∧
      RoomMarks.continued r P ρ ((δ.map τ).toRingHom.comp (R.seedRes he j)) q₀ (ray θ 1) f =
        eval τ w (φ f) := by
  intro u rot t P w φ
  have hsamp := R.seedSampled_room he j (δ.map τ) ha₀ (fun s hs => (ha s hs).2) hρ hr hσ hκ hs hk ζ
  let Sh := hsamp.2.2.2.1.some
  have hc : rootOrders M₀ U₀ none = e iκ := by apply Subtype.ext; exact hκ.symm
  have hp := (hlit (l := 0) (fun _ => j) (fun _ => Equiv.refl Unit)
    (fun _ => R.seedSampledVertex he j h₀ hb χ δ) 0).2
  obtain ⟨d, hd, hw⟩ := corner U₀ θ (Circle.norm_coe ζ).le (rootOrders M₀ U₀) hσ.symm hc
    (ink.h (Emb.ofCompleted none τ)) hs' hk'
  refine EndpointBase.continued_vertex lift₀ τ (w := w) (a := u) (t := t)
    (p₀ := (τ.comp χ).comp (R.seedCentreMap he j)) hsmall Sh hsamp.2.1 hsamp.1
    (SampleDisc.analytic_ray θ) (maps_ray θ hρ) ?_ ?_ ?_ ?_ (zero_lt_one.trans hρ)
    ((δ.map τ).toRingHom.comp (R.seedRes he j)) hsamp.2.2.2.2.1 ?_ hp hd hw q₀
  · intro z hz i
    have hm := hr _ (maps_ray θ hρ hz) _ hs
    rw [hσ, show (1 : ℕ+).val = 1 from rfl, pow_one] at hm
    have hi := along_sigma R.M.D (ha _ hm).1
      (ha 0 (by rw [norm_zero]; exact Real.exp_pos _)).1 i
    rw [ha₀, scale_ray] at hi
    change a (scale e W iσ (ray θ z)) (R.M.D.u i) = _ + _
    rw [scale_ray, hi]
    change ((τ.comp χ).comp R.coverBase) (R.M.D.u i) +
      (if i = 0 then z * tint e W θ iσ else 0) =
      ((τ.comp χ).comp R.coverBase) (R.M.D.u i) + z * (if i = 0 then tint e W θ iσ else 0)
    rw [mul_ite, mul_zero]
  · intro z _
    change rot * scale e W iκ (ray θ z) = z *
      (if R.M.centre j ∈ R.M.line.holes then (ζ : ℂ) * tint e W θ iκ else 0)
    rw [scale_ray]
    unfold rot
    split <;> simp [mul_left_comm]
  · change (ζ : ℂ) * tint e W θ iκ ≠ 0
    exact mul_ne_zero (by simp) (norm_pos_iff.mp
      ((rad_pos e W iκ).trans_eq (norm_tint e W θ iκ).symm))
  · funext i
    simp [SampleDisc.ray]
  · intro x
    exact congrArg τ (R.seedRoomLift_constant he j h₀ hb χ δ x).symm

end SeedLine

namespace BlockModel

variable [IsAlgClosed k] [IsDomain T]
  {A : Type} {Y : A → T} (R : BlockModel C p q P Q Y)
  {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {c : E} {a : LegendreBlock.Pair c} {f : Pass R.cage.W (chart c).U}
  (F : BlockFrames R.cage a f)

local notation "Γ" b => GL (Ix × Ix) (ZMod (2 ^ b))

variable (b : ℕ) (j : J) {Λ : Type} [Fintype Λ] {e : Λ → ℕ+} {W : Λ → ℝ}
  {iσ iκ : Λ} {H₀ L₀ ρ : ℝ}

local notation "r" => R.room F b j

variable {b₀ : ℕ} (h₀ : 1 ≤ b₀) (hb : b₀ ≤ b) (χ : C.P.Cover B.ring →+* qbar)
  (δ : Sol χ (R.sheet F b j))

local notation "U₀" => R.M.D.coords R.M.line R.M.cusp (F.level b₀)
local notation "M₀" => R.marked F h₀ hb (χ.comp R.coverBase)
local notation "X₀" => R.spread (F.level b₀)
local notation "lift₀" => R.roomLift F b j h₀ hb χ δ

open EndpointBase

/-- A formal marking of the original route from a sheet at the
translated centre. Only cusp vertices have a moving root. -/
def sampledVertex :
    {ψ : (M₀).F.A →+* Puiseux (U₀).Var qbar //
      IsVertex M₀ U₀ (R.M.centre j)
        (if R.M.centre j ∈ R.M.line.holes then Polynomial.X else 0) ψ} :=
  R.toSeedLine.seedSampledVertex (F := F.toSeedFrames)
    (e := F.toSeedFrames.order b) dvd_rfl j h₀ hb χ δ

local notation "he₀" => dvd_rfl
local notation "seedLift" => R.toSeedLine.seedRoomLift (F := F.toSeedFrames)
    (e := F.toSeedFrames.order b) he₀ j h₀ hb χ δ
local notation "seedM" => R.toSeedLine.seedMarked (F := F.toSeedFrames)
    (e := F.toSeedFrames.order b) he₀ h₀ hb (χ.comp R.coverBase)

private theorem seed_small (τ : qbar →+* ℂ)
    (hsmall : ∃ d > 0, ∀ z : (U₀).Var → ℂ, (∀ i, ‖z i‖ < d) →
      (∀ x, Absolute τ z (RoomEndpoint.series lift₀ x)) ∧
      (z none ≠ 0 → ∀ f, Absolute τ z ((lift₀).marking f))) :
    ∃ d > 0, ∀ z : (U₀).Var → ℂ, (∀ i, ‖z i‖ < d) →
      (∀ x, Absolute τ z (RoomEndpoint.series seedLift x)) ∧
      (z none ≠ 0 → ∀ f, Absolute τ z ((seedLift).marking f)) := hsmall

private theorem seed_lit {ink : Ink (U₀).Var}
    (hlit : ∀ {l : ℕ} {Z : Type} (j : Fin (l + 1) → J) (shear : Fin (l + 1) → Equiv.Perm Z)
      (γ : ((X₀).route j shear).Markings M₀ U₀), Lit ink ((X₀).route j shear) γ) :
    ∀ {l : ℕ} {Z : Type} (j : Fin (l + 1) → J) (shear : Fin (l + 1) → Equiv.Perm Z)
      (γ : ((X₀).route j shear).Markings seedM U₀), Lit ink ((X₀).route j shear) γ := hlit

set_option maxHeartbeats 400000 in
/-- At the angular sample the continued sheet evaluates the formal
route marking. The room lift needs absolute convergence only on a
neighbourhood of its own origin. -/
theorem continued_sample
    (τ : qbar →+* ℂ)
    {a : ℂ → R.M.D.R →+* ℂ} (ha₀ : a 0 = (τ.comp χ).comp R.coverBase)
    {ψ : R.M.A.R →+* ℂ}
    (ha : ∀ s : ℂ, ‖s‖ < exp (-H₀ * (1 + L₀)) →
      (∀ x, a s (R.M.D.ψ x) = eval₂ ψ s x) ∧
      (∀ t, AnalyticAt ℂ (fun z => a z t) s) ∧
        VertexBounds R.M.centre R.M.line.holes H₀ L₀ (a s))
    (hρ : 1 < ρ) (hr : ∀ z ∈ ball (0 : Λ → ℂ) ρ, ∀ i, H₀ * (1 + L₀) < W i →
      ‖scale e W i z‖ ^ (e i).val < exp (-H₀ * (1 + L₀)))
    (hσ : e iσ = 1) (hκ : (e iκ).val = Nat.card (Γ b))
    (hs : H₀ * (1 + L₀) < W iσ) (hk : H₀ * (1 + L₀) < W iκ)
    (ζ : Circle) (θ : Λ → Circle)
    {ink : Ink (U₀).Var}
    (hlit : ∀ {l : ℕ} {Z : Type} (j : Fin (l + 1) → J) (shear : Fin (l + 1) → Equiv.Perm Z)
      (γ : ((X₀).route j shear).Markings M₀ U₀), Lit ink ((X₀).route j shear) γ)
    (hs' : ink.h (Emb.ofCompleted none τ) (some 0) < W iσ)
    (hk' : ink.h (Emb.ofCompleted none τ) none < W iκ)
    (hsmall : ∃ d > 0, ∀ z : (U₀).Var → ℂ, (∀ i, ‖z i‖ < d) →
      (∀ x, Absolute τ z (RoomEndpoint.series lift₀ x)) ∧
      (z none ≠ 0 → ∀ f, Absolute τ z ((lift₀).marking f)))
    (q₀ : (R.lineLevel F b).A →+* ℂ) :
    let u := a ∘ scale e W iσ
    let rot : ℂ := if R.M.centre j ∈ R.M.line.holes then ζ else 0
    let t := fun z => rot * scale e W iκ z
    let P := RoomMarks.baseFamily r u t ((τ.comp χ).comp (R.centreMap F b j))
    let w := increments U₀ (tint e W θ iσ) ((ζ : ℂ) * tint e W θ iκ)
    let φ : (M₀).F.A →+* Puiseux (U₀).Var qbar := (R.sampledVertex F b j h₀ hb χ δ).1
    ∀ f, Absolute τ w (φ f) ∧
      RoomMarks.continued r P ρ ((δ.map τ).toRingHom.comp (R.res F b j)) q₀ (ray θ 1) f =
        eval τ w (φ f) := by
  have h := R.toSeedLine.seedContinued_sample (F := F.toSeedFrames) (b := b)
    (e₀ := F.toSeedFrames.order b) (e := e) (W := W) (iσ := iσ) (iκ := iκ)
    (H₀ := H₀) (L₀ := L₀) (ρ := ρ) (a := a) (ψ := ψ) (ink := ink)
    dvd_rfl j h₀ hb χ δ τ ha₀ ha hρ hr hσ hκ hs hk ζ θ
    (R.seed_lit F b h₀ hb χ hlit) hs' hk'
    (R.seed_small F b j h₀ hb χ δ τ hsmall) q₀
  exact h

end BlockModel
end SectionConjecture.LogBound.TraceCharts

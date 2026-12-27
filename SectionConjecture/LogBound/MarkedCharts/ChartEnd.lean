import SectionConjecture.LogBound.MarkedCharts.NominatedReadings

/-!
# One projected path for the whole nominated tuple

Trmark 386–425. For each of the two calculations restrict a single
path over the convergent parameter ring. The horizontal centre fixes
the initial evaluation of every normalized increment. Its actual
terminal value determines the short root seen by the receiver.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.MarkedCharts.LevelFactors

open AlgebraicGeometry Matrix OAI.NumberTheory.Transcendence
open PeriodBounds MarkedSystems TorusCharts.LevelMarkings EtalePathAction
open VolumeComparison Puiseux Arith PadicSchanuel Radicals ArcGates
open HahnSeries (C)

variable {R I K J : Type} [CommRing R] [Field K] [Fintype J]
    {u : I → Rˣ} {a : R →+* K} {v : Option Nat.Primes} {σ : K →+* completedAt v}

/-- Horizontal functions on the same convergence ring as the vertex
sections. Both arguments are interior. Only the horizontal base is
evaluated at the algebraic centre. -/
structure ChartEnd (u : I → Rˣ) (a : R →+* K) (σ : K →+* completedAt v)
    (J : Type) [Fintype J] where
  e : J → ℕ+
  h : J → ℝ
  z : J → completedAt v
  w : J → completedAt v
  first : ∀ j, ‖z j‖ < rad e h j
  last : ∀ j, ‖w j‖ < rad e h j
  ρ : R →+* ↥(absoluteRing σ z ⊓ absoluteRing σ w)
  centre : ∀ r, eval σ z (ρ r).val = σ (a r)
  g : I → Puiseux J K
  based : ∀ i, Based (g i)
  bill : ∀ i, Bill e v σ h 0 0 (g i)
  series : ∀ i, (ρ (u i)).val = C (a (u i)) * (1 + g i)

namespace ChartEnd

variable (E : ChartEnd u a σ J) (τ : completedAt v →+* ℂ)

local notation "B" => (absoluteRing σ E.z ⊓ absoluteRing σ E.w)
local notation "x₀" => atParameter τ (inf_le_left : B ≤ absoluteRing σ E.z)
local notation "x₁" => atParameter τ (inf_le_right : B ≤ absoluteRing σ E.w)

/-- A path chosen upstairs, before projecting to individual factors. -/
abbrev Above := Line x₀ x₁

theorem exists_above : Nonempty (E.Above τ) := by
  have : IsDomain (Puiseux J K) := HodgeBounds.CompositeHeights.coreDomain J K
  exact EtSite.path_nonempty ..

def point : R →+* ℂ := (x₁).comp E.ρ

theorem start : (x₀).comp E.ρ = (τ.comp σ).comp a :=
  RingHom.ext fun r => congrArg τ (E.centre r)

/-- Project the given path, reindexing only its initial point. -/
def project (q : E.Above τ) : Line ((τ.comp σ).comp a) (E.point τ) :=
  fromBase (E.start τ) (restrictLine E.ρ q)

def change (i : I) : ℂ := τ (eval σ E.w (E.g i))

theorem initial (i : I) : eval σ E.z (E.g i) = 0 := by
  have hg : Absolute σ E.z (E.g i) := absoluteM_of_lt (E.bill i) E.first () ()
  have eq := E.centre (u i)
  rw [E.series, eval_mul (absolute_C _) (absolute_one.add hg), eval_C,
    eval_add absolute_one hg, eval_one] at eq
  have ne := (((u i).isUnit.map a).map σ).ne_zero
  exact add_left_cancel ((mul_left_cancel₀ ne (eq.trans (mul_one _).symm)).trans
    (add_zero _).symm)

theorem value (i : I) :
    (τ.comp σ) (a (u i)) * (1 + E.change τ i) = E.point τ (u i) := by
  have hg : Absolute σ E.w (E.g i) := absoluteM_of_lt (E.bill i) E.last () ()
  change τ (σ (a (u i))) * (1 + τ (eval σ E.w (E.g i))) = τ (eval σ E.w (E.ρ (u i)).val)
  rw [E.series, eval_mul (absolute_C _) (absolute_one.add hg), eval_C,
    eval_add absolute_one hg, eval_one, map_mul, map_add, map_one]

variable [CharZero K] {ν : AbsoluteValue ℂ ℝ} {l b : ℕ}

def short (l : ℕ) (i : I) : ℂ :=
  τ (eval σ E.w (radical (2 ^ l) (E.g i) : Puiseux J K))

theorem branch (hw : wild v (2 ^ l) = 0) (hν : ∀ x, ν (τ x) = ‖x‖)
    (hv : IsNonarchimedean ν) (i : I) :
    Branch (2 ^ l) ν (E.change τ i) (E.short τ l i) :=
  branch_eval_radical τ hw hν hv (E.bill i) (E.based i) E.last


section Pricing
variable {L D : Type} [Fintype L] [Field D] [CharZero D]
    {σ₀ : D →+* completedAt v} {e : L → ℕ+} {h : L → ℝ}
    {w : L → completedAt v} {i : I} {P : D} {r : Kˣ} {f : Puiseux L D}

/-- Compare the priced calculation over its finite coefficient field
with the actual normalized series on the algebraic chart. The centre
root and the evaluated coordinate determine the same increment. -/
theorem priced_root (hw : wild v (2 ^ l) = 0) (hν : ∀ x, ν (τ x) = ‖x‖)
    (hv : IsNonarchimedean ν) (hf : Based f) (H : Bill e v σ₀ h 0 0 f)
    (hw' : ∀ j, ‖w j‖ < rad e h j)
    (hr : (r : K) ^ (2 ^ l : ℕ) = a (u i)) (hp : σ₀ P = σ r)
    (hy : τ ((σ₀ P) ^ (2 ^ l : ℕ) * (1 + eval σ₀ w f)) = E.point τ (u i)) :
    τ (σ₀ P * eval σ₀ w (radical (2 ^ l) f : Puiseux L D)) =
      τ (σ r) * E.short τ l i := by
  have he : τ (eval σ₀ w f) = E.change τ i := by
    rw [hp, ← map_pow, hr, map_mul, map_add, map_one] at hy
    have nz := ((((u i).isUnit.map a).map σ).map τ).ne_zero
    exact add_left_cancel (mul_left_cancel₀ nz (hy.trans (E.value τ i).symm))
  have hb := branch_eval_radical τ hw hν hv H hf hw'
  rw [he] at hb
  rw [map_mul, hp, hb.unique (E.branch τ hw hν hv i)]
end Pricing

variable [ConnectedSpace (PrimeSpectrum R)] {N : Type}
    {ι : N → Type} [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)]
    (F : ∀ n, Torsor R (GL (ι n) (ZMod (2 ^ (b + 1)))))

theorem principal (h₂ : IsUnit (2 : R)) (hw : wild v (2 ^ (b + 1)) = 0)
    (hν : ∀ x, ν (τ x) = ‖x‖) (hv : IsNonarchimedean ν)
    (q : E.Above τ) (t : Frames (family F u) a) :
    PrincipalAt F u h₂ (E.project τ q) ν (E.change τ) (fun j => (t j).map (τ.comp σ)) :=
  PrincipalAt.of_series F u τ h₂ hw hν hv E.first E.last E.ρ E.g E.bill E.based E.initial
    a t E.series (E.start τ) q

end ChartEnd

open TorusActions

variable [CharZero K] [IsAlgClosed K]
    [ConnectedSpace (PrimeSpectrum R)] {N : Type}
    {ι : N → Type} [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)]
    {b l : ℕ} {c : R →+* K}
    (F : ∀ n, Torsor R (GL (ι n) (ZMod (2 ^ (b + 1))))) (u : I → Rˣ)

/-- Choose all the sections before the place and the two charts.
Only the evaluated point coordinates have to agree across the pair. -/
theorem projected_readings (h₂ : IsUnit (2 : R))
    (g : ∀ n, Sol a (F n).A) (k : ∀ n, Sol c (F n).A)
    (s : Endpoint (2 ^ l) (fun i => Units.map a.toMonoidHom (u i))) (hl : l ≤ b + 1) :
    ∃ (t : Frames (family F u) a) (t' : Frames (family F u) c)
      (s' : Endpoint (2 ^ l) (fun i => Units.map c.toMonoidHom (u i))),
      s'.ζ = s.ζ ∧ (∀ n, t (.inl n) = g n ∧ t' (.inl n) = k n) ∧
    ∀ {v : Option Nat.Primes} {σ : K →+* completedAt v}
      (τ : completedAt v →+* ℂ) (ν : AbsoluteValue ℂ ℝ),
      (∀ x, ν (τ x) = ‖x‖) → IsNonarchimedean ν → ν 2 = 1 →
      wild v (2 ^ (b + 1)) = 0 → wild v (2 ^ l) = 0 →
    ∀ {J J' : Type} [Fintype J] [Fintype J']
      (E : ChartEnd u a σ J) (E' : ChartEnd u c σ J')
      (q : E.Above τ) (q' : E'.Above τ)
      (same : ∀ i, E'.point τ (u i) = E.point τ (u i)),
      letI := etale F u h₂
      let f : Frames (family F u) (E.point τ) :=
        fun j => sol (E.project τ q) ((t j).map (τ.comp σ))
      let f' : Frames (family F u) (E'.point τ) :=
        fun j => sol (E'.project τ q') ((t' j).map (τ.comp σ))
      let e := (roots F u (E.point τ)).atLevel hl f
      let e' := (overCommon F u same).atLevel hl f'
      (e.ζ : ℂ) = τ (σ s.ζ) ∧ (e'.ζ : ℂ) = τ (σ s.ζ) ∧
      (∀ i, τ (σ (s.r i)) * E.short τ l i = (e.r i : ℂ)) ∧
      (∀ i, τ (σ (s'.r i)) * E'.short τ l i = (e'.r i : ℂ)) := by
  obtain ⟨t, t', s', hs, hsys, H⟩ := nominated_readings F u h₂ g k s hl
  refine ⟨t, t', s', hs, hsys, ?_⟩
  intro v σ τ ν hν hv odd hw hw' J J' _ _ E E' q q' same
  exact H (τ.comp σ) _ _ (E.project τ q) (E'.project τ q') ν hv odd
    (E.change τ) (E.short τ l) (E'.change τ) (E'.short τ l)
    (E.branch τ hw' hν hv) (E'.branch τ hw' hν hv)
    (E.value τ) (E'.value τ) same
    (E.principal τ F h₂ hw hν hv q t) (E'.principal τ F h₂ hw hν hv q' t')

end SectionConjecture.LogBound.MarkedCharts.LevelFactors

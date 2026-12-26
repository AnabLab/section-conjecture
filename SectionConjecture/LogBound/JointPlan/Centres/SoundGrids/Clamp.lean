import SectionConjecture.LogBound.Active.Vanishing
import SectionConjecture.LogBound.GridInputs.Assembly
import OAI.AlgebraicGeometry.ZilberPink.Grid.Scale.EdgeCost

/-!
# The second raw sheet of the rate argument

`Proof-ProbeRate` §§1–4 (blueprint, #2349), for the Hodge grids of §23.8, `trsync.tex` 112–116.
Let `x_i` be certified paths (`Tuning.Ellipse`) at depths `n_i` on engines `e_i` whose heights
`k_i` tend to infinity along an ultrafilter. For a clamp parameter `D` and a constant `C`, put
`h_i = max(1, k_i / C)`, clamp every state of `x_i` at the height `h_i` with parameter `D`, and
take the wave of the clamped path:

* `SoundGrids.clampHeight`, `SoundGrids.clampPath`, `SoundGrids.clampSheet`: `h_i`, `x'_i` and
  `W'_i = wave(x'_i)` (`Proof-ProbeRate` §3);
* `SoundGrids.Bounds`: the ordinary bounds of `Proof-ProbeRate` §4 for a sheet, at almost every
  index and uniformly in the sites;
* `SoundGrids.bounds`: the clamped wave satisfies them as soon as `C > 2 max(load D, 50)`;
* `SoundGrids.exists_clamp_same`: for a suitable choice of `D` and `C` the clamped wave and the
  original wave represent the same limiting objects at every fixed site (§§1–3).
-/

namespace SectionConjecture.LogBound.GridInputs.SoundGrids

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds
open Nonstandard Grid
open Filter Topology

/-- `Proof-ProbeRate` §1: the second height `h = max(1, k / C)` of an engine. -/
def clampHeight (e : Engine) (C : ℝ) : ℝ :=
  max 1 (e.k / C)

/-- `Proof-ProbeRate` §3: the path `x'(j) = clamp(h, D, x(j))`, clamped at the second height
`h = max(1, k / C)` with clamp parameter `D`. -/
def clampPath {e : Engine} (D C : ℝ) (x : Tuning.Path e) : Tuning.Path e :=
  fun j => SweepEstimates.clamp (clampHeight e C) D (x j)

/-- `Proof-ProbeRate` §3: the second raw sheet `W' = wave(x')`, the wave of the clamped path. -/
def clampSheet {e : Engine} (D C : ℝ) (x : Tuning.Path e) : LocalScale e.arena :=
  Tuning.wave (clampPath D C x)

/-- `Proof-ProbeRate` §4: the ordinary bounds on a sheet `W_i` on the arenas of engines `e_i`,
at almost every index and uniformly in the sites, which give the fields of the grid frame at
every rate after transfer. `K` is the additive constant in the diagonal energy (`5000 C` in the
note), and `n_i` the depth of the certificates.

* the cells are localized and Maxwell, and have dilation bound `50`;
* the diagonal energy `k H(W(p,q), W(p+1,q-1))` is nonnegative, and at most
  `2^d (log k / (n + 1) + K)` for `d = |p + q - 1|` and `|p| + d ≤ n`;
* `X ≥ 0`; the rightward `X` is at most `1000 (1 + 50²)` when the three neighbouring diagonal
  energies `H` are at most one; `X ≤ 2 (100 · 2^s)²` from `(u, v)` down to `(p, q)` when
  `u + v ≤ 1`, with `s = u + v - p - q`;
* every finite family of cells of depth at most `d` has orbit bound `m² 16^d exp(k / 2)`, with
  `m` the number of cells. -/
structure Bounds (E : ℕ → Engine) (L : Filter ℕ) (n : ℕ → ℕ)
    (W : ∀ i, LocalScale (E i).arena) (K : ℝ) : Prop where
  good : ∀ᶠ i in L, ∀ j, (W i j).Localized ∧ (W i j).Maxwell
  dial : ∀ᶠ i in L, ∀ j, Vec.DilationSpeedBound (W i j) 50
  nonneg : ∀ᶠ i in L, ∀ p q : ℤ, 0 ≤ Vec.gauge.H (W i (p, q)) (W i (p + 1, q - 1))
  diagonal : ∀ᶠ i in L, ∀ p q : ℤ, p.natAbs + Tuning.depth p q ≤ n i →
    (E i).k * Vec.gauge.H (W i (p, q)) (W i (p + 1, q - 1)) ≤
      2 ^ Tuning.depth p q * (Tuning.rho (E i) / (n i + 1) + K)
  X0 : ∀ᶠ i in L, ∀ j j', 0 ≤ Vec.gauge.X (W i j) (W i j')
  signs : ∀ᶠ i in L, ∀ p q : ℤ,
    Vec.gauge.H (W i (p, q + 1)) (W i (p + 1, q)) ≤ 1 →
    Vec.gauge.H (W i (p, q)) (W i (p + 1, q - 1)) ≤ 1 →
    Vec.gauge.H (W i (p - 1, q + 1)) (W i (p, q)) ≤ 1 →
      Vec.gauge.X (W i (p, q)) (W i (p + 1, q)) ≤ 1000 * (1 + 50 ^ 2)
  Xlow : ∀ᶠ i in L, ∀ p q u v : ℤ, u + v ≤ 1 → p ≤ u → q ≤ v →
    Vec.gauge.X (W i (u, v)) (W i (p, q)) ≤ 2 * (2 ^ ((u + v) - (p + q)).toNat * 100) ^ 2
  orbit : ∀ᶠ i in L, ∀ (I : Type) [Fintype I] [DecidableEq I] (js : I → ℤ × ℤ) (d : ℕ),
    (∀ a, Tuning.depth (js a).1 (js a).2 ≤ d) →
      OrbitBound (StateSpace.cfamily fun a => W i (js a))
        ((Fintype.card I : ℝ) ^ 2 * 16 ^ d * Real.exp ((E i).k / 2))

variable {E : ℕ → Engine} {L : Ultrafilter ℕ} {n : ℕ → ℕ} {x : ∀ i, Tuning.Path (E i)}

/-- `Proof-ProbeRate` §4 ("Bounds uniform in the site variables"): for `C > 2 max(load D, 50)`
the clamped wave satisfies the ordinary bounds, with `K = 5000 C`. The clamped states are
Maxwell and localized at the height `h_i ≥ 1`, the clip and the normalized operations preserve
this (dilation bound `50`, `local_dial` at width `1/2`); every pair of clamped states has shear
bound `exp(load(D) h_i)` (`Clamped.shear`), which the normalized rounds multiply by `16` per
depth, and `load(D) h_i ≤ k_i / 2` once `h_i = k_i / C`. The diagonal energy is the clamp
estimate `k H(x'(j), x'(j+1)) ≤ k H(x(j), x(j+1)) + 5000 k / h` (`H_clamp`) at depth zero, and
doubles at each depth; the two `X` bounds are the diamond inequalities. -/
theorem bounds (hk : Tendsto (fun i => (E i).k) L atTop)
    (hx : ∀ᶠ i in (L : Filter ℕ), Tuning.Ellipse (E i) (n i) (x i)) {D C : ℝ}
    (hC : 2 * max (SweepEstimates.load D) 50 < C) :
    Bounds E L n (fun i => clampSheet D C (x i)) (5000 * C) := by
  sorry

/-- `Proof-ProbeRate` §§1–3, for the Hodge grids of §23.8, `trsync.tex` 112–116: let `x_i` be
certified paths at depths `n_i` tending to infinity on engines whose heights tend to infinity.
For a suitable clamp parameter `D` and a constant `C > 2 max(load D, 50)`, the clamped wave
`W'_i = wave(clamp(h_i, D, x_i))` and the original wave `W_i = wave(x_i)` represent the same
limiting objects at every fixed site: both directional defects, divided by `log k_i`, tend to
zero.

On paper: `D = girth(g)` for a bond `g` dominating the visibility bond and the central pole
budget. The phase meter rescaled by `λ_i = max(C⁻¹, k_i⁻¹)` obeys the meter laws at the heights
`h_i` (§1); the positive beacon clamped at `h_i` has the object of the beacon, which is the unit
positive object of an actual activation (§2, `brackets` and `repeatable.fixed`); so the clipped
endpoints `x'_i(1)` and `x_i(1)` lie between the same halves of the beacon and have the same
object, and conservation of defect along the two antidiagonal paths, whose consecutive pairs are
sweepable at `k_i`, gives equality of the objects at every fixed site (§3). This needs further
decomposition. -/
theorem exists_clamp_same (hk : Tendsto (fun i => (E i).k) L atTop)
    (hn : Tendsto n L atTop) (hx : ∀ᶠ i in (L : Filter ℕ), Tuning.Ellipse (E i) (n i) (x i)) :
    ∃ D C : ℝ, 2 * max (SweepEstimates.load D) 50 < C ∧ ∀ j : ℤ × ℤ,
      Tendsto (fun i => ((Tuning.wave (x i) j).D (clampSheet D C (x i) j)).toReal /
        Real.log (E i).k) L (𝓝 0) ∧
      Tendsto (fun i => ((clampSheet D C (x i) j).D (Tuning.wave (x i) j)).toReal /
        Real.log (E i).k) L (𝓝 0) := by
  sorry

end

end SectionConjecture.LogBound.GridInputs.SoundGrids

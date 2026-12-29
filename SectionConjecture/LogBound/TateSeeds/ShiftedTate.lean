import SectionConjecture.LogBound.SeedEstimates.WireVisits
import SectionConjecture.LogBound.TateSeeds.Install

/-!
# Interior frame changes on the issued Tate route

Trcal 207–233. Translate the interior marking back to the analytic
component at each visit. The conjugations of the corresponding
rows cancel along the two directed products by gate_push. The
issued assignment and the arithmetic gate are unchanged.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.SeedEstimates.CuspRoute

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds Schanuel Circuit HodgeBounds ShearCalibration SurfaceMetric Arena
open Transport Transport.PeriodCalibration MarkedCharts Filter
open MumfordTate.Spec VolumeComparison AnnularComparison HodgeBounds.FourierGates
open Adapter Puiseux MovingGates
open scoped Grid Alphabet UpperHalfPlane

variable {b : TensorBand} {w : CuspRoute Unit}
    {x : Fin (w.r.n + 1) → w.M.F.A →+* ℂ}
    {ρ : ∀ l i, w.M.G →* Equiv.Perm (b.area l i)}
    {shear : ∀ l i, Fin (w.r.n + 1) → Equiv.Perm (b.area l i)}
    {k : ℝ} {a : ThermalData k} {t : Therm} {W : GridW a t}
    {B : Pairing b.n} {F₀ : Filtration b.n} {D ε : ℝ} {L : ℕ}
    {s : Equiv.Perm b.X}

/-- Keep the analytic lift through the common cusp frame. Interior
occurrences may carry independent arithmetic frames. At a repeated
interior point their changes need not agree. The same change acts
on the point and its shear at every page and sample count. -/
structure Shifted (w : CuspRoute Unit) (x : Fin (w.r.n + 1) → w.M.F.A →+* ℂ)
    (ρ : ∀ l i, w.M.G →* Equiv.Perm (b.area l i))
    (shear : ∀ l i, Fin (w.r.n + 1) → Equiv.Perm (b.area l i)) (s : Equiv.Perm b.X)
    (W : GridW a t) (B : Pairing b.n) (F₀ : Filtration b.n) (D ε : ℝ) (L : ℕ) where
  U : TopologicalSpace.Opens ℂ
  π : ℍ → U
  m : MarkedLine w.M π b
  trip : m.Trip B W F₀ D ε L
  count : w.C = m.C
  length : trip.n = w.r.n
  main : w.M.G →* Equiv.Perm b.X
  row : Fin (w.r.n + 1) → Token b
  pages (l i g) : ρ l i g = pageBoth l (left b (main g)) i
  copies (l i j) : shear l i j = pageBoth l (row j) i
  action (g) : main g = s⁻¹ * m.action g * s
  g : Fin (w.r.n + 1) → w.M.G
  first : g 0 = 1
  last : g (Fin.last w.r.n) = 1
  rows (j) :
    let r := Fin.cast (congrArg Nat.succ length) j
    let e := left b (main (g r))
    e⁻¹ * row r * e = (left b s)⁻¹ * (trip.shear j)⁻¹ * left b s
  samples (n : ℕ) : ∀ᶠ (i : ℕ) in a.c.pod.b.U, ∀ j,
    let r := Fin.cast (congrArg Nat.succ length) j
    w.M.F.push (g r)⁻¹ (x r) =
      m.β ((trip.v j).sample n i)

local notation "span" => TensorBand.span

/-- Use the same changes on each copy of the original arithmetic
row. Neither the replica count nor the page changes the frame. -/
theorem Shifted.atIssued (v : w.Shifted (b := b) x ρ shear s W B F₀ D ε L)
    {c : ChartCover w.M v.π b.X} (h : v.m.Realizes c) (n : ℕ) :
    ∀ᶠ (i : ℕ) in a.c.pod.b.U, (v.trip.tour h).AtIssued s n i
      (ρ (span n) i) (shear (span n) i) w.C x := by
  filter_upwards [v.samples n] with i hi
  let e := fun j => left b (v.main (v.g j))
  let a' := fun j => pageBoth (span n) ((e j)⁻¹ * v.row j * e j) i
  let d := fun j => w.M.F.push (v.g j)⁻¹ (x j)
  refine ⟨v.g, a', d, v.first, v.last, ?_, ?_, ?_⟩
  · refine ⟨v.length, ?_, ?_, v.count.trans h.cost.symm, ?_⟩
    · ext g : 1
      rw [v.pages, v.action]
      change _ = _ * pageBoth id (c.ρ g) _ * _
      rw [h.rep]
      rfl
    · intro j
      exact congrArg (fun q => pageBoth (span n) q i) (v.rows j).symm
    · intro j
      exact (hi j).trans (h.eval _).symm
  · funext j
    rw [v.copies]
    change _ = (ρ (span n) i) (v.g j) * a' j * ((ρ (span n) i) (v.g j))⁻¹
    rw [v.pages (span n) i (v.g j)]
    change _ = pageBoth (span n) (e j) i * a' j * (pageBoth (span n) (e j) i)⁻¹
    simp only [a', ← pageBoth_inv, ← pageBoth_mul, mul_assoc, mul_inv_cancel, mul_one,
      mul_inv_cancel_left]
  · funext j
    simp only [d, ← MarkedSystems.Torsor.push_mul, mul_inv_cancel, MarkedSystems.Torsor.push_one]

end
end SectionConjecture.LogBound.SeedEstimates.CuspRoute

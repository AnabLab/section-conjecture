import SectionConjecture.LogBound.BoundaryCosts.Plant

/-!
# Binary dimensions and finite thermal rates of the moving samples

Trwindow.tex 209–221, addendum W1 and W5, Proof-NativePanel §4. The grid
uses radix two. The page and every capped mode register therefore have
dyadic dimensions at every index. Their logarithmic dimension bounds
give finite rates on the thermal scale of the sampled templates.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.LeafLinks

noncomputable section

open OAI.AlgebraicGeometry.ZilberPink
open OAI.NumberTheory.Transcendence PeriodBounds Schanuel Presentation Circuit
open HodgeBounds HodgeBounds.DiagramBounds HodgeBounds.FourierGates
open Filter Topology Construction BoundaryCosts BoundaryCosts.Physical Schanuel.ThermalPrice
open SurfaceEnergy.JetCost ProductDisks PriceBounds VolumeComparison
open scoped Grid Alphabet

local instance : InterpolationSystem := recovery.sky

/-- Pass a finite rate to the thermal register of W5. The safe rate uses
`step`, and the thermal rate uses `eps`. Comparability gives an upper bound
in the second scale, enough for convergence along the cloud ultrafilter. -/
theorem post_warm {ι : Type} {m : ValuedScale ι} {X : Safe m} {r : ℝ}
    (hr : X.HasRate r) (hd : X.toReg.Dyadic) : X.post.Warm := by
  let m' : ValuedScale ι :=
    { m with
      step := m.eps
      step_pos := m.eps_pos
      step_le := fun _ => le_rfl
      bounded := ⟨1, fun _ => by simp⟩ }
  refine ⟨hd, ?_⟩
  change (X.toReg.safe m').HasRate (X.toReg.safe m').rate
  obtain ⟨C, hC⟩ := m.bounded
  apply Safe.hasRate_of_bound (C ^ 2 * (r + 1))
  filter_upwards [hr.eventually (ge_mem_nhds (lt_add_one r))] with i hi
  change m.eps i ^ 2 * Real.log (X.dim i) ≤ _
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (m.eps_pos i).le (hC i) 2)
    (Real.log_nonneg (X.one_le_dim' i))).trans ?_
  rw [mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left hi (sq_nonneg _)

variable {k : ℝ}

/-- The capped modes in the physical seed have binary dimensions and
the logarithmic dimension bound of the actual cloud at each replica. -/
theorem melodies_warm (c : GateScale k) (η : ℝ) (m : ℕ) :
    ((melodies k η m).safe c.fuel.C.mood).post.Warm := by
  refine post_warm (Safe.hasRate_of_bound (1 * (signal k m / k) ^ 2) ?_)
    (Stave.holds.choir.powered_modes k η m Nat.succ)
  change Crew c.pod.b.step c.pod.b.U k (signal k m) 1 (melodies k η m)
  rw [c.step]
  exact (Stave.holds.choir.crew_modes c.large η m).narrow c.free

variable [OriginalSpaceLaws]

/-- The register used by `Physical.realize` for the moving preparation is a
binary page followed by the pile of modes. The thermal product law applies
at every join in the pile. -/
theorem table_warm {c : GateScale k} [c.fuel.Policy]
    [Fact (FlagTests.FlagTemplateLaws c.fuel.C)]
    (I : c.fuel.SynchronizedShift c.fuel.A) (η : ℝ) (m : ℕ)
    (X : Type) [PeriodBounds.Alphabet X] (p : Pile) :
    ((fest I (melodies k η)).table m X p).post.Warm := by
  let K := (fest I (melodies k η)).K m
  have hw : (c.fuel.page m X).post.Warm :=
    post_warm (c.fuel.warm_page m X).hasRate (powered_row K X)
  suffices hm : ((K.modes p).safe c.fuel.C.mood).post.Warm from hw.pair hm
  induction p with
  | one => exact melodies_warm c η m
  | join _ _ ih ij => exact ih.pair ij

variable {η ε e : ℝ} {w : Regime} {d : ℕ} {U : Ultrafilter ℕ} {τ : ℕ → ℕ}
    {T : ∀ i, Thermal (VolumeComparison.tick (τ i))}
    {a : ThermalSamples.Sample k U τ T} [a.c.fuel.Policy]
    [Fact (FlagTests.FlagTemplateLaws a.c.fuel.C)]
    {I : a.c.fuel.SynchronizedShift a.c.fuel.A} {s : Seeds I (melodies k η) w ε}
    (p : SamplingData (a := a) s e) (v : WindowCalendar w k e)
    (r : ℕ) (b : (fest I (melodies k η)).Cast) (hb : b.n = r + 3)
    (φ : Phases d) (D : s.Disk b)

/-- The moving register of every issued sample satisfies the thermal
template hypothesis of W5 at the selected replica. -/
theorem sample_warm : ((p.sample v r b hb φ).chart D).X.post.Warm :=
  table_warm (c := a.c) I η b.n (s.Y × s.d.W) s.d.pile

/-- The dimensions of this same moving register are powers of two in
every cloud row, as required for the binary digit charts of W5. -/
theorem sample_dyadic : ((p.sample v r b hb φ).chart D).X.toReg.Dyadic :=
  (sample_warm p v r b hb φ D).dyadic

end
end SectionConjecture.LogBound.LeafLinks

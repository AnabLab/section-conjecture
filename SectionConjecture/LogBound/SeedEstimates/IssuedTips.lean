import SectionConjecture.LogBound.SeedEstimates.WireFrames
import SectionConjecture.LogBound.SeedEstimates.PlacedGrade

/-!
# The horizontal marking in the issued frame

Trmark 187–220 and trcal 193–246. Move the Betti marking by the
inverse of the composite return. Its deck action and main register
are conjugated in opposite directions.
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire.Letters

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds HodgeBounds Transport PeriodCalibration MarkedCharts
open DiagramBounds FourierGates VolumeComparison Puiseux MovingGates
open SurfaceMetric Matrix HodgeState MarkedSystems
open scoped Grid Alphabet UpperHalfPlane

variable {b : TensorBand} {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
    {w : Wire b ℓ σ} {u : w.Letters} {wet : w.Wet}
    {T : Type} [TopologicalSpace T] {P : MarkedLines T}
    {B : MarkedBlock P b.n} {t : T} {x : Circle} {a : u.Program}
    (F : u.Frames wet a x B t) (s : HyperbolicMarking P t) (r : w.M.G)
    (holes : ∀ z : ℂ, z ∈ P.U t ↔ ∀ h ∈ w.S.C.holes, z ≠ foot wet x h)

def Frames.line : MarkedLine w.M s.p b where
  cover := s.fleet
  base := foot wet x
  δ := (MulAut.conj r⁻¹).toMonoidHom.comp (F.turn.comp (s.mon B))
  β z := w.M.F.push r⁻¹ (F.fr (s.loft.mark z))
  act γ z := by
    change w.M.F.push (r⁻¹ * F.turn (s.mon B γ) * (r⁻¹)⁻¹)
      (w.M.F.push r⁻¹ _) = w.M.F.push r⁻¹ _
    rw [← Torsor.push_mul, inv_mul_cancel_right, Torsor.push_mul, s.mon_eq B γ z,
      F.change _ _ _ (s.loft.base z)]
  fixed z := by
    ext f
    rw [RingHom.comp_apply, Torsor.push_apply, Jet.origin, RingHom.comp_apply, AlgEquiv.commutes]
    exact RingHom.congr_fun (F.base _ (s.loft.base z)) f
  coord z := by
    rw [Torsor.push_apply, Jet.coord, AlgEquiv.commutes]
    exact (F.coord _ (s.loft.base z)).trans (s.loft.coord z)
  holes := holes
  cont f := by
    simp only [Torsor.push_apply]
    exact (F.cont _).comp_continuous s.loft.continuous (fun z => s.loft.base z)
  action := (MulAut.conj (u.main r)).toMonoidHom.comp u.main
  C := w.C

theorem Frames.rep :
    (F.line s r holes).action.comp (F.line s r holes).δ =
      (PeriodCalibration.labels b).comp (s.mon B) := by
  ext γ : 1
  change u.main r * u.main (r⁻¹ * F.turn (s.mon B γ) * (r⁻¹)⁻¹) * (u.main r)⁻¹ = _
  rw [inv_inv, map_mul, map_mul, map_inv, mul_assoc (u.main r)⁻¹,
    mul_inv_cancel_left, mul_inv_cancel_right,
    a.main, F.reduce]
  exact DigitWindows.ccontra_map (A := Word b.R) (Int.castRingHom (Word b.R))
    (fun i z => by simp) (s.mon B γ)

theorem Frames.action (g : w.M.G) :
    u.main g = (u.main r)⁻¹ * (F.line s r holes).action g * u.main r := by
  change u.main g = (u.main r)⁻¹ * (u.main r * u.main g * (u.main r)⁻¹) * u.main r
  group

theorem Program.labels (a : u.Program) {shift g : w.M.G} {d A : GL b.n ℤ_[2]}
    (hd : reduceP b.R d = a.down shift) (hg : a.down g = reduceP b.R A)
    {z : Smooth b.n} (hz : GeneralLinearGroup.map (algebraMap ℤ_[2] ℚ_[2]) A = z.m) :
    (HodgeState.labels (placed d z) b.R).toEquiv = u.main (g * shift) := by
  let ρ : GL b.n ℤ_[2] →* Equiv.Perm b.X := (DigitWindows.ccontra _).comp (reduceP b.R)
  change (ρ (placed d z).moveZ⁻¹)⁻¹ = _
  rw [map_inv, inv_inv, placed_move, integral_eq z hz, a.main, map_mul a.down, hg, ← hd]
  exact congrArg (DigitWindows.ccontra _) (map_mul (reduceP b.R) A d)

variable {Z : Type} {c : ShearRoutes B.gen Z}

open ArithmeticLayout

private theorem move_column (a : u.Program) (i : b.n) (v : b.n → ℤ)
    (g r : w.M.G) (col : (a.down g).val *ᵥ a.col i = fun j => (v j : Word b.R)) :
    (left b (u.main (g⁻¹ * r)))⁻¹ * u.row (a.pos i).succ * left b (u.main (g⁻¹ * r)) =
      (left b (u.main r))⁻¹ * (flick b false i v)⁻¹ * left b (u.main r) := by
  have hit : flick b false i v = b.rack.hit false () false i v := by
    apply Equiv.ext
    intro z
    exact (solo_shearAt false () (tip false (pluck false i v)) z).symm
  have slide : left b (u.main g) * (u.row (a.pos i).succ)⁻¹ =
      flick b false i v * left b (u.main g) := by
    rw [a.row, inv_inv, hit, ← b.rack.hit_cast (R := Word b.R) false () false i v, a.main]
    exact b.rack.perm_hit ((fun _ => DigitWindows.ccontra _ (a.down g)), 1)
      false () false i _ _ (a.down g) (ccontra_tip _) col.symm
  have conj := congrArg (fun q => q * (left b (u.main g))⁻¹) slide
  simp only [mul_inv_cancel_right] at conj
  rw [map_mul, map_inv, map_mul, map_inv, ← conj]
  group

private theorem tip_coord (o : ExcursionOrder (fun i => (c.line i).n) w.r.n)
    (i : b.n) (f : Z → ℂ) (q z : ℂ) :
    o.coord q z f (o.pos i).succ = z := by
  rw [ExcursionOrder.coord, o.tip, ExcursionOrder.read_stop, (c.line i).last]
  · rfl
  · intro j
    rw [(c.line j).start]
    rfl

/-- A single lift of the auxiliary point works for all the columns.
The translations to the arithmetic frames are individual, while the
conjugation of the reference word is common to them all. -/
theorem Frames.atTips {y : P.Y} (F : u.Frames wet a x B (P.base y))
    (s : HyperbolicMarking P (P.base y)) (r : w.M.G)
    (holes : ∀ z : ℂ, z ∈ P.U (P.base y) ↔ ∀ h ∈ w.S.C.holes, z ≠ foot wet x h)
    (o : ExcursionOrder (fun i => (c.line i).n) w.r.n) (f : Z → ℂ)
    (pos : o.pos = a.pos)
    (centres : ∀ i, i ≠ 0 → i ≠ Fin.last w.r.n →
      foot wet x (w.r.centre i) = o.coord (P.z y) (P.aux (P.base y)) f i)
    (middle : ∀ i, i ≠ 0 → i ≠ Fin.last w.r.n → w.r.arc i = 0)
    (cols : u.Columns wet F c.name) :
    u.AtTips wet s (F.line s r holes) (u.main r) o x := by
  obtain ⟨z, hz⟩ := s.fleet.surj ⟨_, P.aux_mem_U _⟩
  have h : P.z (s.loft.mark z) = P.aux (P.base y) :=
    (s.loft.coord z).trans (congrArg Subtype.val hz)
  have lands : s.loft.mark z ∈ P.landing := by
    change P.z _ = P.aux _
    exact h.trans (congrArg P.aux (s.loft.base z)).symm
  intro i
  have eq : lift wet x 1 (o.pos i).succ (Jet.coord w.S.C w.M.F) =
      F.fr (s.loft.mark z) (Jet.coord w.S.C w.M.F) := by
    rw [F.coord _ (s.loft.base z), h, lift_centre wet x _ (middle _ (Fin.succ_ne_zero _)
      (o.inside i)), centres _ (Fin.succ_ne_zero _) (o.inside i), tip_coord]
  obtain ⟨g, hg, -⟩ := PadicMatch.existsUnique_push_eq w.M
    (y := lift wet x 1 (o.pos i).succ) (z := F.fr (s.loft.mark z))
    (fun d => RingHom.congr_fun ((lift_base wet x 1 _).trans (F.base _ (s.loft.base z)).symm) d)
    eq
  refine ⟨z, g⁻¹ * r, ?_, ?_⟩
  · change w.M.F.push (g⁻¹ * r) (w.M.F.push r⁻¹ (F.fr (s.loft.mark z))) = _
    rw [← hg, ← Torsor.push_mul, mul_inv_cancel_right, ← Torsor.push_mul, inv_mul_cancel,
      Torsor.push_one]
  · rw [pos] at hg ⊢
    exact move_column a i _ g r (cols i _ (s.loft.base z) lands g hg)

variable {J : Type} {T : J → Type} [∀ j, TopologicalSpace (T j)]
    {P : ∀ j, MarkedLines (T j)} {B : ∀ j, MarkedBlock (P j) b.n}
    {Z : J → Type} {c : ∀ j, ShearRoutes (B j).gen (Z j)}
    {E : ∀ j, ArchChart (B j)} {V : ∀ j, Set (T j)}

/-- Select the fixed lift before the state and the angles. In each
fibre use the geometric return on the actual line, without replacing
its flag by that of any nearby comparison walk. -/
theorem Program.reserved (a : u.Program) (shift : w.M.G) :
    ∃ d : GL b.n ℤ_[2], reduceP b.R d = a.down shift ∧
      ∀ (v : Spin → Smooth b.n) (Ddet : ℕ) (D₀ r : ℝ),
        (∀ j, (P j).Punctured) →
        (∀ i, i ≠ 0 → i ≠ Fin.last w.r.n → w.r.arc i = 0) →
        u.Actual wet (c := c) E v V a shift Ddet D₀ r →
        u.OnReserved wet (c := c) E (placed d ∘ v)
          (fun ψ => (HodgeState.labels (placed d (v ψ)) b.R).toEquiv) V Ddet D₀ r := by
  obtain ⟨d, hd⟩ := lift_level b.R (a.down shift)
  refine ⟨d, hd, ?_⟩
  intro v Ddet D₀ r punctured middle actual x θ
  obtain ⟨j, y, f, o, F, pos, stops, holes, centres, mem, cols, p, g, A, base, hit,
    liftA, down, hB, hF⟩ := actual x θ
  let := Plank.holds
  obtain ⟨s, hs⟩ := (punctured j).stands _ _ base
  dsimp only [Function.comp_apply]
  rw [a.labels hd down liftA]
  refine ⟨j, y, f, o, s, F.line s (g * shift) holes, stops, holes, centres, ?_, rfl,
    F.rep s _ holes, F.action s _ holes, F.atTips s _ holes o f pos centres middle cols,
    rfl, ?_, ?_, ?_, mem⟩
  · rw [pos]
    exact a.skip
  · change w.M.F.push (g * shift)⁻¹ (F.fr s.atMark) = _
    rw [hs, ← hit, ← Torsor.push_mul, ← Torsor.push_mul, mul_assoc, inv_mul_cancel, Torsor.push_one]
  · rw [hs]
    exact hB.symm
  · rw [hs]
    exact hF.symm

end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire.Letters

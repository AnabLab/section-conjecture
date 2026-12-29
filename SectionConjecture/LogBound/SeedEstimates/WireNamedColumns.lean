import SectionConjecture.LogBound.SeedEstimates.WireFrames
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.BlockData
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.TorsorFibers

/-!
# The named auxiliary columns along a common motion

For #2721 and #3672, trmark 164–220 and trcal 193–258. The arithmetic
and Betti frames over a moving auxiliary section have constant relative
position in the finite torsor. The integral section is locally constant
on the marking space. At the final point change to any Betti sheet,
keeping the same generator and the same position in the issued word.
-/

set_option autoImplicit false

noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire.Letters

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds HodgeBounds Transport PeriodCalibration MarkedCharts
open DiagramBounds FourierGates VolumeComparison Puiseux MovingGates
open SurfaceMetric Matrix HodgeState MarkedSystems Filter Topology
open scoped Grid Alphabet UpperHalfPlane

variable {T : Type} [TopologicalSpace T] {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
    {b : TensorBand} {w : Wire b ℓ σ} {u : w.Letters}
    {wet : w.Wet} {a : u.Program} {x : Circle}
    {P : MarkedLines T} {B : MarkedBlock P b.n} {t : T}
    (F : u.Frames wet a x B t) (name : b.n → B.gen.Name)

/-- Two continuous frame lifts of the same path differ by one fixed
torsor element. The direction is from the issued lift to the Betti lift. -/
private theorem push_along (w : Wire b ℓ σ)
    (q r : unitInterval → w.M.F.A →+* ℂ)
    (cq : ∀ f, Continuous (fun z => q z f))
    (cr : ∀ f, Continuous (fun z => r z f))
    (base : ∀ z, (q z).comp (algebraMap w.S.C.B w.M.F.A) =
      (r z).comp (algebraMap w.S.C.B w.M.F.A))
    {g : w.M.G} (eg : w.M.F.push g (q 1) = r 1) :
    w.M.F.push g (q 0) = r 0 := by
  have := CompositeHeights.countable_cage w.S.C
  have unique (z) := w.M.F.unique_push (q z) (r z) (base z)
  choose d hd using fun z => (unique z).exists
  have lc : IsLocallyConstant d := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro z
    have fixed (k : w.M.G) : ∀ᶠ s in 𝓝 z, d s = k → k = d z := by
      by_cases e : k = d z
      · exact Eventually.of_forall fun _ _ => e
      have bad : ¬ ∀ f, q z (w.M.F.act k⁻¹ f) = r z f :=
        fun h => e ((unique z).unique (RingHom.ext h) (hd z))
      obtain ⟨f,hf⟩ := not_forall.mp bad
      have near := ((cq (w.M.F.act k⁻¹ f)).continuousAt.ne_iff_eventually_ne
        (cr f).continuousAt).mp hf
      filter_upwards [near] with s hs he
      subst k
      exact (hs (RingHom.congr_fun (hd s) f)).elim
    filter_upwards [eventually_all.mpr fixed] with s hs
    exact hs (d s) rfl
  rw [(unique 1).unique eg (hd 1), lc.apply_eq_of_preconnectedSpace 1 0]
  exact hd 0

/-- For each column continue the two auxiliary sections over a single
path of points. At the expansion point use the finite vector of the
marked algebraic section. At the final point one Betti sheet suffices. -/
theorem columnsAlong :
  (∀ i, ∃ (p : unitInterval → P.Y) (q r : unitInterval → w.M.F.A →+* ℂ),
    Continuous p ∧ (∀ z, p z ∈ P.landing) ∧ P.base (p 1) = t ∧
    (∀ f, Continuous (fun z => q z f)) ∧ (∀ f, Continuous (fun z => r z f)) ∧
    (∀ z, (q z).comp (algebraMap w.S.C.B w.M.F.A) =
      (r z).comp (algebraMap w.S.C.B w.M.F.A)) ∧
    q 1 = lift wet x 1 (a.pos i).succ ∧ r 1 = F.fr (p 1) ∧
    (∀ g, w.M.F.push g (q 0) = r 0 →
      (a.down g).val *ᵥ a.col i = fun j => (B.gen.note (name i) (p 0) j : Word b.R))) →
  u.Columns wet F name := by
  intro paths i y hy ly g hg
  obtain ⟨p,q,r,cp,lands,last,cq,cr,base,tip,betti,start⟩ := paths i
  have lc : IsLocallyConstant (fun s => B.gen.note (name i) (p s)) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro z
    filter_upwards [(cp.tendsto z).eventually (B.gen.local_note (name i) (p z) (lands z))]
      with s hs
    exact hs (lands s)
  have co : P.co (p 1) = P.co y := by
    have e := last.trans hy.symm
    have c1 : P.z (p 1) = P.aux (P.base (p 1)) := lands 1
    have c2 : P.z y = P.aux (P.base y) := ly
    exact Prod.ext e (c1.trans ((congrArg P.aux e).trans c2.symm))
  let d := F.turn (B.change (p 1) y co)
  have frameChange : w.M.F.push d (F.fr (p 1)) = F.fr y := F.change _ _ co last
  have push : w.M.F.push (d⁻¹ * g) (q 1) = r 1 := by
    rw [Torsor.push_mul, tip, hg, ← frameChange, ← Torsor.push_mul,
      inv_mul_cancel, Torsor.push_one, betti]
  have init := start (d⁻¹ * g) (push_along w q r cq cr base push)
  have same : B.gen.note (name i) (p 0) = B.gen.note (name i) (p 1) :=
    lc.apply_eq_of_preconnectedSpace 0 1
  rw [← mul_inv_cancel_left d g, map_mul, Units.val_mul, ← mulVec_mulVec, init,
    same, B.gen_move (name i) (p 1) y co (lands 1)]
  unfold d
  rw [F.reduce]
  funext j
  exact ((Int.castRingHom (Word b.R)).map_mulVec
    (B.change (p 1) y co).val (B.gen.note (name i) (p 1)) j).symm

end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire.Letters

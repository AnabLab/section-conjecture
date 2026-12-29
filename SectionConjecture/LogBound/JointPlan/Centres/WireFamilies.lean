import SectionConjecture.LogBound.JointPlan.Centres.FrameEnergy
import SectionConjecture.LogBound.JointPlan.Centres.Readings
import SectionConjecture.LogBound.JointPlan.Centres.ReducedGraph
import SectionConjecture.LogBound.MarkedWires.CentralBand

/-!
# The same band and the H order on both central diagrams

Trmark 7–45, trrank 432–440 and Proof-Bands §§5–7. Present the two
restrictions in their own bases. Equal kernel ranks identify the
orders of the reduced sources even with different polynomial frames.
The equality of the two H orders at the original wire label follows
before choosing a good lift.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound

noncomputable section

open OAI.NumberTheory.Transcendence PeriodBounds Groups DigitWindows
open OAI.AlgebraicGeometry.ZilberPink Nonstandard Grid ValuedLattice
open Filter Topology Flags MarkedWires JointPlan.Centres

variable {S : Shape} {K K' : Region} {L L' : FI} {h d R : ℕ}

namespace JointPlan.Centres.IntegralDiagram

variable {D : IntegralDiagram S L h d R} {D' : IntegralDiagram S L' h d R}
    {a : Central S K h d} {a' : Central S K' h d}
    {F : ShortTranslations.Frame h K.len} {F' : ShortTranslations.Frame h K'.len}

/-- The common rank counts the actual reduced graph, including the duplicate
coefficient block. The polynomial frames may differ at the two centres. -/
theorem Presents.card_raw_eq (p : D.Presents a F) (q : D'.Presents a' F')
    (e : L.α ≃ L'.α) (hk : K = K') :
    Nat.card a.raw = Nat.card a'.raw := by
  subst K'
  let j : Source L h d R ≃ Source L' h d R := e.sumCongr (Equiv.refl _)
  let l : Columns (Source L h d R) K ≃ Columns (Source L' h d R) K :=
    j.arrowCongr (Equiv.refl _)
  exact Nat.card_congr ((D.basis p).symm.toEquiv.trans (l.trans (D'.basis q).toEquiv))

/-- In particular all reference chain orders agree, including at the
hyperplane of the zero request. -/
theorem Presents.sameOrders (p : D.Presents a F) (q : D'.Presents a' F')
    (e : L.α ≃ L'.α) (hk : K = K') (s : ℕ) (ν : Request h d) :
    Registers.SameOrders (a.registers s ν) (a'.registers s ν) := by
  have hr := p.card_raw_eq q e hk
  subst K'
  refine DigitBlocks.Coefficients.sameOrders a.coefficients a'.coefficients
    rfl rfl rfl rfl rfl ?_ s ν
  change Nat.card a.project.ker = Nat.card a'.project.ker
  rw [Central.card_ker, Central.card_ker, hr]

end JointPlan.Centres.IntegralDiagram

namespace JointPlan.Frame

variable {w u : ℕ → ℕ} {l : Filter ℕ} (f : Frame S h d)

/-- Equality at level one of the H chain is exactly the order needed
for the arc probe. Both presentations use the same cut count. -/
theorem arcOrders_of_integral (p : f.common.Integral w L R) (q : f.arc.Integral w L' R)
    (e : L.α ≃ L'.α) (hk : ∀ᶠ i in l, f.common.band (w i) = f.arc.band (w i))
    (width ε : ℝ) : f.ArcOrders w width ε l := by
  filter_upwards [hk] with i hi
  have h₁ := (q.presents i).sameOrders (p.presents i) e.symm hi.symm
    ((S.format width).levels ε) (DigitBlocks.origin h d)
  exact h₁.card_reference .H 1

/-- The two wire fits, both margins, the common endpoint and the arc
order in the display conditions. Only the arithmetic sizes and the
fixed integral diagrams enter these estimates. -/
theorem wire_bounds (b : CentralBand) (p : f.common.Integral w L R)
    (q : f.arc.Integral w L' R) (e : L.α ≃ L'.α)
    (hc : f.common.band = b.band) (ha : f.arc.band = b.band)
    (hu : Tendsto u l atTop) (hs : ∀ᶠ i in l, u i = w i ^ 2) (ε : ℝ) :
    (f.wires w b.width ε).Fits u l ∧
      f.common.Room w u b.radius l ∧ f.arc.Room w u b.radius l ∧
      (∀ᶠ i in l, (f.common.band (w i)).hi = (f.arc.band (w i)).hi) ∧
      f.ArcOrders w b.width ε l := by
  have hK (i : ℕ) : f.common.band (w i) = f.arc.band (w i) := by rw [hc, ha]
  refine ⟨f.common.fits w ε f.arc ?_ ?_, b.room hc hu hs, b.room ha hu hs,
    Eventually.of_forall (fun i => congrArg Region.hi (hK i)),
    f.arcOrders_of_integral p q e (Eventually.of_forall hK) b.width ε⟩
  · rw [hc]
    exact b.fits hu hs
  · rw [ha]
    exact b.fits hu hs

end JointPlan.Frame

namespace JointPlan.Centres.Restriction

variable {W : FI} {m n : Restriction W h d R}
    (c : m.Basis) (a : n.Basis) (I X O : FI)
    (b : CentralBand) (F A : ∀ j, ShortTranslations.Frame h (b.band j).len)
    {w u : ℕ → ℕ} {l : Filter ℕ}

/-- Instantiate the wire estimates on the actual families of the two
saturated restrictions. Read the kernel rank once over the integers.
The measurements at infinity can use arbitrary lifts and points. -/
theorem Basis.wire_bounds (f : Frame (systems W h d R I X O).shape h d)
    (hc : f.common = c.family I X O b.band F)
    (ha : f.arc = a.family I X O b.band A)
    (hr : Module.finrank ℤ m.read.ker = Module.finrank ℤ n.read.ker)
    (hu : Tendsto u l atTop) (hs : ∀ᶠ i in l, u i = w i ^ 2) (ε : ℝ) :
    (f.wires w b.width ε).Fits u l ∧
      f.common.Room w u b.radius l ∧ f.arc.Room w u b.radius l ∧
      (∀ᶠ i in l, (f.common.band (w i)).hi = (f.arc.band (w i)).hi) ∧
      f.ArcOrders w b.width ε l := by
  have p : f.common.Integral w m.forgotten R := hc.symm ▸ c.integral I X O b.band F w
  have q : f.arc.Integral w n.forgotten R := ha.symm ▸ a.integral I X O b.band A w
  exact f.wire_bounds b p q (finCongr hr) (congrArg Family.band hc) (congrArg Family.band ha)
    hu hs ε

end JointPlan.Centres.Restriction
end
end SectionConjecture.LogBound

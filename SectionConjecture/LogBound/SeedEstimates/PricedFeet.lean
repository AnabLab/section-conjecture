import SectionConjecture.LogBound.SeedEstimates.ReferenceFeet

/-!
# Price the return at the foot that supplies the columns

Trmark 155–220, trcal 87–102 and 238–258. Fix the foot, its
ordered visits and the whole column table before reading the second
angle. This permits the representative of the paid state to use the
actual marked endpoint in the selected chart.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire.ReferenceFeet

open OAI.AlgebraicGeometry.ZilberPink OAI.NumberTheory.Transcendence
open PeriodBounds HodgeBounds ShearCalibration Transport MarkedCharts
open DiagramBounds FourierGates VolumeComparison Puiseux MovingGates
open TorusCharts TraceCharts SAV AV Vertical Filter Topology
open scoped Grid Alphabet UpperHalfPlane

variable {J : Type} {T : J → Type} [∀ j, TopologicalSpace (T j)]
    {P : ∀ j, MarkedLines (T j)} {Z : J → Type} {X : Type}
    (V : ∀ j, Set (T j)) (t : ∀ j, X × ℂ → T j) (N : J → Set (X × ℂ))

/-- The frame used for the price belongs to the same chart that
realizes the column identification. The shift precedes both choices. -/
theorem priced {b : TensorBand} {ℓ : PrescribedBranch ℂ} {σ : qbar →+* ℂ}
    {w : Wire b ℓ σ} {u : w.Letters} (wet : w.Wet) (prog : u.Program)
    {B : ∀ j, MarkedBlock (P j) b.n} (c : ∀ j, ShearRoutes (B j).gen (Z j))
    (o : ∀ j, ExcursionOrder (fun i => ((c j).line i).n) w.r.n)
    (a : ∀ j, T j → w.S.A →+* ℂ) (f₀ : ∀ j, Z j → w.S.A)
    (Ddet : ℕ) (D₀ r : ℝ) (q : Circle → X × ℂ) (shift : w.M.G)
    (E : ∀ j, ArchChart (B j)) (price : Spin → Smooth b.n → Prop)
    (fr : ∀ j, (P j).Y → w.M.F.A →+* ℂ)
    (feet : ∀ x, AtFoot c o a V t N w.r.centre prog.pos f₀ Ddet D₀ r (q x) (foot wet x))
    (columns : ∀ x j, q x ∈ N j → a j (t j (q x)) = foot wet x → t j (q x) ∈ V j →
      ∃ F : u.Frames wet prog x (B j) (t j (q x)), F.fr = fr j ∧ u.Columns wet F (c j).name)
    (returns : ∀ x j, q x ∈ N j → a j (t j (q x)) = foot wet x → t j (q x) ∈ V j →
      ∀ θ, ∃ v, price (pair x θ) v ∧
        ∀ F : u.Frames wet prog x (B j) (t j (q x)), F.fr = fr j →
          u.Return wet shift F (E j) θ v) :
    ∃ v : Spin → Smooth b.n, (∀ z, price z (v z)) ∧
      u.Actual wet (c := c) E v V prog shift Ddet D₀ r := by
  unfold AtFoot at feet
  choose j y f order near base atBase _names _order pos stops holes centres mem using feet
  have foot_eq (x) : a (j x) (t (j x) (q x)) = foot wet x := (base x) ▸ atBase x
  have belongs (x) : t (j x) (q x) ∈ V (j x) := (base x) ▸ mem x
  choose v hv read using fun x => returns x (j x) (near x) (foot_eq x) (belongs x)
  refine ⟨fun z => v (z true) (z false), ?_, ?_⟩
  · intro z
    have eq : pair (z true) (z false) = z := funext fun i => by cases i <;> rfl
    exact eq ▸ hv (z true) (z false)
  · intro x θ
    obtain ⟨F, table, cols⟩ := columns x (j x) (near x) (foot_eq x) (belongs x)
    refine ⟨j x, y x, f x, order x, ?_⟩
    have hz := holes x
    have hc := centres x
    rw [base x] at hz hc ⊢
    exact ⟨F, pos x, stops x, hz, hc, belongs x, cols, read x θ F table⟩

end SectionConjecture.LogBound.SeedEstimates.ArchSlice.Wire.ReferenceFeet

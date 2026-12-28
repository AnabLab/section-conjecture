import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Marking.Systems
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Polarizations.BettiTransport
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.VerticalMonodromy
import OAI.NumberTheory.Transcendence.IteratedPeriods.Etale.Comparison

/-!
# Loop matrices of a marked family pulled back along a cartesian square

Let `Y` over `J` be the base change of a family `X` over `H` along a pass `f : J → H`, and let
`k` be any marking of `Y` with arithmetic system `S`. If the Betti cohomology of `X` is stiff,
then `k` is pulled back from a marking of `X`, and `S` is the pullback of the arithmetic system
`R` of that marking (`exists_universal_system`). The loop matrices of `S` are then loop matrices
of `R` along the image loops (`loopMatrix_pull`), and conjugating a loop by a path conjugates its
matrix (`loopMatrix_conj`).

In Prefix piece III (part of #2920, C2 steps 6 and 10 on #2721) `X` is the universal smooth plane
curve and `Y` the actual smooth curve on the plane chart. The vertical loop matrices on the chart
are thereby read off from loops of the universal family at the Fermat point, which need not lie
in the chart. This is the `transport` hypothesis of `Routes.rotation_witnesses_of_detect`.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.MarkedPull

open AlgebraicGeometry CategoryTheory Module
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies
open OAI.NumberTheory.Transcendence.IteratedPeriods
open OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

variable {H J : Hall} {n : Type} [DecidableEq n] [Fintype n]
  {X : Cell (SchFT H.A)} {Y : Cell (SchFT J.A)} {i : ℤ}

/-- The arithmetic system of a pulled-back marking is the pulled-back arithmetic system. -/
theorem rod_pull_eq [MetricVelocity.Rules] {p : ℕ} [Fact p.Prime]
    {m : Marking H n X i} {k : Marking J n Y i}
    {f : Pass J H} {u : Cell.Along Y X (Sp.map f.ψ)} (hu : u.IsCart) (h : m.PullsTo k f u)
    {R : ArithmeticSystem p H n} (hR : m.DefinesArithmeticTransport R)
    {S : ArithmeticSystem p J n} (hS : k.DefinesArithmeticTransport S) : S = R.pull f := by
  apply Score.rod_ext
  funext s t q
  rw [ArithmeticSystem.pull_tr, ← hR.stroke_tr, ← hS.stroke_tr]
  exact MetricVelocity.Rules.pull _ _ p i hu _ _ (h s) (h t) q

omit [DecidableEq n] in
/-- On a stiff family every marking of a base change is pulled back from a marking. -/
theorem exists_marking_pullsTo [BettiMarkingLaws] (hX : Etale.BettiStiff X)
    {f : Pass J H} {u : Cell.Along Y X (Sp.map f.ψ)} (hu : u.IsCart) (k : Marking J n Y i) :
    ∃ m : Marking H n X i, m.PullsTo k f u := by
  classical
  let s₀ := J.zero
  obtain ⟨d, m₀, -⟩ := BettiMarkingLaws.lattice H hX i
  obtain ⟨l₀, hl₀⟩ := BettiMarkingLaws.pull m₀ f u hu
  let P := u.pullB ℚ i (f.seatOfEq (f.loc_lift s₀).symm)
  -- Vectors of `X` over the image mark whose pullbacks form the basis of `k`.
  let v : n → X.HB (H.seat (H.loc (f.lift s₀))) ℚ i := fun j =>
    ∑ a, (l₀.b s₀).repr (k.b s₀ j) a • m₀.b (f.lift s₀) a
  have hv : ∀ j, P (v j) = k.b s₀ j := by
    intro j
    simp only [v, map_sum, map_smul]
    conv_rhs => rw [← (l₀.b s₀).sum_repr (k.b s₀ j)]
    exact Finset.sum_congr rfl fun a _ => by rw [← hl₀ s₀ a]
  have li : LinearIndependent ℚ v := by
    refine LinearIndependent.of_comp P ?_
    have : ⇑P ∘ v = ⇑(k.b s₀) := funext hv
    rw [this]
    exact (k.b s₀).linearIndependent
  have card : Fintype.card n = finrank ℚ (X.HB (H.seat (H.loc (f.lift s₀))) ℚ i) := by
    rw [Module.finrank_eq_card_basis (m₀.b (f.lift s₀)), ← Module.finrank_eq_card_basis (k.b s₀),
      Module.finrank_eq_card_basis (l₀.b s₀)]
  have : FiniteDimensional ℚ (X.HB (H.seat (H.loc (f.lift s₀))) ℚ i) :=
    Module.Finite.of_basis (m₀.b (f.lift s₀))
  let b' := basisOfLinearIndependentOfCardEqFinrank' v li card
  obtain ⟨m, hm, -⟩ := BettiMarkingLaws.marking hX (f.lift s₀) b'
  obtain ⟨l, hl⟩ := BettiMarkingLaws.pull m f u hu
  have hlk : l = k := by
    obtain ⟨w, -, uniq⟩ := BettiMarkingLaws.marking (hX.pull hu) s₀ (k.b s₀)
    have hl0 : l.b s₀ = k.b s₀ := by
      ext j
      rw [← hl s₀ j, hm, coe_basisOfLinearIndependentOfCardEqFinrank', hv]
    exact (uniq l hl0).trans (uniq k rfl).symm
  exact ⟨m, hlk ▸ hl⟩

/-- A marking of a base change of a stiff family has the pullback of an arithmetic system of the
original family as its arithmetic system. -/
theorem exists_universal_system [BettiMarkingLaws] [MetricVelocity.Rules] {p : ℕ} [Fact p.Prime]
    (hX : Etale.BettiStiff X) {f : Pass J H} {u : Cell.Along Y X (Sp.map f.ψ)} (hu : u.IsCart)
    {k : Marking J n Y i} {S : ArithmeticSystem p J n} (hS : k.DefinesArithmeticTransport S) :
    ∃ (m : Marking H n X i) (R : ArithmeticSystem p H n),
      m.DefinesArithmeticTransport R ∧ S = R.pull f := by
  obtain ⟨m, hm⟩ := exists_marking_pullsTo hX hu k
  obtain ⟨R, hR, -⟩ := BettiMarkingLaws.rod p hX m
  exact ⟨m, R, hR, rod_pull_eq hu hm hR hS⟩

private theorem heq_mk_cast {Z : Type} [TopologicalSpace Z] {a b a' b' : Z} (γ : Path a b)
    (e : a' = a) (e' : b' = b) :
    HEq (Path.Homotopic.Quotient.mk γ) (Path.Homotopic.Quotient.mk (γ.cast e e')) := by
  subst e
  subst e'
  rfl

/-- The loop matrix of a pulled-back system is the loop matrix along the image loop. -/
theorem loopMatrix_pull (V : ArithmeticSystem 2 H n) (f : Pass J H) (x : J.Mark)
    (q : Path (J.loc x) (J.loc x)) :
    loopMatrix (V.pull f) x q =
      loopMatrix V (f.lift x) ((q.map f.pt.continuous).cast (f.loc_lift x) (f.loc_lift x)) := by
  unfold loopMatrix
  rw [V.pull_betti f x x (.mk q)
    (.mk ((q.map f.pt.continuous).cast (f.loc_lift x) (f.loc_lift x))) (by
      rw [← Path.Homotopic.Quotient.mk_map]
      exact heq_mk_cast _ _ _)]

/-- Conjugating a loop by a path conjugates its matrix by the Betti transport along the path. -/
theorem loopMatrix_conj (V : ArithmeticSystem 2 H n) (x y : H.Mark)
    (a : Path (H.loc x) (H.loc y)) (q : Path (H.loc y) (H.loc y)) :
    loopMatrix V x ((a.trans q).trans a.symm) =
      ((V.betti x y (.mk a))⁻¹ : GL n ℚ).val.map (algebraMap ℚ ℂ) * loopMatrix V y q *
        (V.betti x y (.mk a)).val.map (algebraMap ℚ ℂ) := by
  unfold loopMatrix
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans, V.betti_trans x y x,
    V.betti_trans x y y, Path.Homotopic.Quotient.mk_symm, V.betti_symm, Units.val_mul,
    Units.val_mul, Matrix.map_mul, Matrix.map_mul, Matrix.mul_assoc]

/-- Homotopic loops have the same matrix. -/
theorem loopMatrix_homotopic (V : ArithmeticSystem 2 H n) (x : H.Mark)
    {q q' : Path (H.loc x) (H.loc x)} (h : q.Homotopic q') :
    loopMatrix V x q = loopMatrix V x q' := by
  unfold loopMatrix
  rw [Path.Homotopic.Quotient.eq.mpr h]

end SectionConjecture.LogBound.PlaneAnchor.MarkedPull

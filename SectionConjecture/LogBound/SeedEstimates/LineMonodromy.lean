import SectionConjecture.LogBound.LegendreBlock.Orbit
import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.TensorMonodromy
import OAI.AlgebraicGeometry.ZilberPink.Transport.PolarizedVariation
import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.ShortBasis

/-!
Finite loops to be prescribed on the generating line of the paired detector.
The paths are chosen before the varying base, marks, passes and sectors.
They are read in the actual fibre of the marked chart.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.GeneratingLine

open OAI.AlgebraicGeometry.ZilberPink Transport FlagGeneration.CurveDetection
open OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds MarkedSystems Matrix
open SectionConjecture.LogBound.LegendreBlock

variable {n : Type} [DecidableEq n] [Fintype n]
    {T : Type} [TopologicalSpace T] {P : MarkedLines T}
    {H U : Hall}

/-- Response of a loop list at any marking of the same auxiliary point. -/
def Spanning {J : Type} (V : ArithmeticSystem 2 U n) {p : U.Pt} (γ : J → Path p p) : Prop :=
  ∀ (z : U.Mark) (hz : U.loc z = p),
    Submodule.span ℂ (Set.range fun i => loopMatrix V z ((γ i).cast hz hz)) = ⊤

private theorem spanning_of_at (V : ArithmeticSystem 2 U n) (x : U.Mark)
    {J : Type} (γ : J → Path (U.loc x) (U.loc x))
    (h : Submodule.span ℂ (Set.range fun i => loopMatrix V x (γ i)) = ⊤) :
    Spanning V γ := by
  intro z hz
  let g := GeneralLinearGroup.map (algebraMap ℚ ℂ) (V.shift x z hz.symm)
  let S := Submodule.span ℂ (Set.range fun i => loopMatrix V z ((γ i).cast hz hz))
  let C : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ :=
    { toFun := fun A => g.val * A * (g⁻¹).val
      map_add' := by intros; rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := by intros; rw [Matrix.mul_smul, Matrix.smul_mul]; rfl }
  have t : ⊤ ≤ S.comap C := by
    rw [← h, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    change C (loopMatrix V x (γ i)) ∈ S
    refine Submodule.subset_span ⟨i, ?_⟩
    let ι := GeneralLinearGroup.map (n := n) (algebraMap ℚ ℂ)
    have eq : V.betti z z (.mk ((γ i).cast hz hz)) =
        V.shift x z hz.symm * V.betti x x (.mk (γ i)) * (V.shift x z hz.symm)⁻¹ := by
      rw [Path.Homotopic.Quotient.mk_cast, V.betti_shift x x z z hz.symm hz.symm (.mk (γ i)) _
        (Path.Homotopic.Quotient.cast_heq hz hz).symm, mul_inv_cancel_right]
    change (ι (V.betti z z (.mk ((γ i).cast hz hz)))).val =
      g.val * (ι (V.betti x x (.mk (γ i)))).val * (g⁻¹).val
    rw [eq, map_mul, map_mul, map_inv]
    rfl
  refine top_unique fun A _ => ?_
  have r : g.val * ((g⁻¹).val * A * g.val) * (g⁻¹).val ∈ S :=
    t (Submodule.mem_top (x := (g⁻¹).val * A * g.val))
  rwa [← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul, mul_assoc, Units.mul_inv, mul_one] at r

private theorem spanning_dual (V : ArithmeticSystem 2 U n) (x : U.Mark)
    {J : Type} (γ : J → Path (U.loc x) (U.loc x))
    (h : Submodule.span ℂ (Set.range fun i => loopMatrix V x (γ i)) = ⊤) :
    Spanning V.dual (fun i => (γ i).symm) := by
  apply spanning_of_at V.dual x
  let S := Submodule.span ℂ (Set.range fun i => loopMatrix V.dual x (γ i).symm)
  have t : ⊤ ≤ S.comap (transposeLinearEquiv _ _ ℂ _).toLinearMap := by
    rw [← h, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    change _ ∈ S
    refine Submodule.subset_span ⟨i, ?_⟩
    unfold loopMatrix
    dsimp only
    rw [V.dual_betti, Groups.glDual_val,
      show Path.Homotopic.Quotient.mk (γ i).symm =
        (Path.Homotopic.Quotient.mk (γ i)).symm from rfl, V.betti_symm, inv_inv]
    rfl
  refine top_unique fun M _ => ?_
  exact t (Submodule.mem_top (x := Mᵀ))

/-- Use one basis of words in the generating loops. For the dual reverse
each loop, so the new matrices are the transposes at the same mark. -/
theorem spanning_loops {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {ι : Type} [Finite ι] {B : BoundaryPair E ι}
    (V : ArithmeticSystem 2 B.U n) (G : VariationBase B) (h : G.Generates V) :
    ∃ γ : n × n → Path (B.U.loc G.cp) (B.U.loc G.cp),
      Spanning V γ ∧ Spanning V.dual (fun j => (γ j).symm) := by
  let β : ↥G.loops → Matrix n n ℂ :=
    fun i => (V.betti G.cp G.cp i.val).val.map (algebraMap ℚ ℂ)
  have gen : Algebra.adjoin ℂ (Set.range β) = ⊤ := by
    refine top_unique (h.ge.trans (Algebra.adjoin_mono ?_))
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨⟨p, hp⟩, rfl⟩
  obtain ⟨b, hb⟩ := HodgeMetric.basis_short (stdBasis ℂ n n) β gen
  have words (w : List ↥G.loops) :
      ∃ q : Path (B.U.loc G.cp) (B.U.loc G.cp), loopMatrix V G.cp q = (w.map β).prod := by
    induction w with
    | nil =>
      refine ⟨.refl _, ?_⟩
      change (GeneralLinearGroup.map (algebraMap ℚ ℂ)
        (V.betti G.cp G.cp (.refl _))).val = 1
      rw [V.betti_refl, map_one]
      rfl
    | cons i w ih =>
      obtain ⟨q, hq⟩ := ih
      obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective i.val
      refine ⟨q.trans p, ?_⟩
      rw [List.map_cons, List.prod_cons, ← hq]
      let ι := GeneralLinearGroup.map (n := n) (algebraMap ℚ ℂ)
      change (ι (V.betti G.cp G.cp ((Path.Homotopic.Quotient.mk q).trans
        (.mk p)))).val =
        (ι (V.betti G.cp G.cp i.val)).val * (ι (V.betti G.cp G.cp (.mk q))).val
      rw [V.betti_trans, map_mul, hp]
      rfl
  have basis (j : n × n) : ∃ q : Path (B.U.loc G.cp) (B.U.loc G.cp),
      loopMatrix V G.cp q = b j := by
    obtain ⟨w, _, hw⟩ := hb j
    rw [← hw]
    exact words w
  choose γ hγ using basis
  have span : Submodule.span ℂ (Set.range fun i => loopMatrix V G.cp (γ i)) = ⊤ := by
    rw [show (fun i => loopMatrix V G.cp (γ i)) = b from funext hγ]
    exact b.span_eq
  exact ⟨γ, spanning_of_at V G.cp γ span, spanning_dual V G.cp γ span⟩

private theorem response_cast (V : ArithmeticSystem 2 U n) (f : Pass H U) (x : H.Mark)
    (q : Path (H.loc x) (H.loc x)) {p : U.Pt} (e : f.pt (H.loc x) = p)
    (γ : Path p p) (ht : (q.map f.pt.continuous).Homotopic (γ.cast e e)) :
    loopMatrix (V.pull f) x q =
      loopMatrix V (f.lift x) (γ.cast ((f.loc_lift x).trans e) ((f.loc_lift x).trans e)) := by
  change _ = loopMatrix V (f.lift x) ((γ.cast e e).cast (f.loc_lift x) (f.loc_lift x))
  unfold loopMatrix
  congr 2
  apply V.pull_betti
  rw [← Path.Homotopic.Quotient.mk_map, Path.Homotopic.Quotient.eq.mpr ht,
    Path.Homotopic.Quotient.mk_cast]
  exact (Path.Homotopic.Quotient.cast_heq ..).symm

/-- Supply the finite prescribed loops from the rational line, with
their two based homotopies, for this auxiliary mark. -/
theorem full_of_pairs (a : Marking P H) (x : P.Y) (V : ArithmeticSystem 2 U n)
    (f g : Pass H U) {p : U.Pt}
    (ef : f.pt (H.loc (a.mark x)) = p) (eg : g.pt (H.loc (a.mark x)) = p)
    {J : Type} (γ : J → Path p p)
    (h : Spanning V γ) (d : Spanning V.dual (fun j => (γ j).symm))
    (pairs : ∀ i j, ∃ q : Path (P.loc x) (P.loc x), Marking.Vertical x q ∧
      ((a.path q).map f.pt.continuous).Homotopic ((γ i).cast ef ef) ∧
      ((a.path q).map g.pt.continuous).Homotopic ((γ j).symm.cast eg eg)) :
    a.Full ((V.pull f).tensor (V.dual.pull g)) x := by
  let y := a.mark x
  have yf : U.loc (f.lift y) = p := (f.loc_lift y).trans ef
  have yg : U.loc (g.lift y) = p := (g.loc_lift y).trans eg
  apply kron_full (h _ yf) (d _ yg)
  intro i j
  obtain ⟨q, hq, hi, hj⟩ := pairs i j
  refine Submodule.subset_span ⟨q, hq, ?_⟩
  rw [loopMatrix_tensor, response_cast V f _ _ ef _ hi, response_cast V.dual g _ _ eg _ hj]

/-- Both Bell spans used by MarkedBlock, with the same actual landing. -/
theorem both_spans (a : Marking P H) (V : ArithmeticSystem 2 H n)
    (full : ∀ x ∈ P.landing, a.Full V x)
    {B D : Bell P n} (i : B.Name) (j : D.Name)
    (move : a.Moves V B i) (back : a.Moves V.dual D j)
    (nz : ∀ x ∈ P.landing, B.note i x ≠ 0) (nd : ∀ x ∈ P.landing, D.note j x ≠ 0) :
    B.Spans ∧ D.Spans :=
  ⟨fun x hx => a.spansAt _ hx (full x hx) i move (nz x hx),
   fun x hx => a.spansAt _ hx (full x hx).dual j back (nd x hx)⟩

end SectionConjecture.LogBound.SeedEstimates.GeneratingLine

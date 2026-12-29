import SectionConjecture.LogBound.PlaneAnchor.FormMinor
import SectionConjecture.LogBound.PlaneAnchor.PlaneSmoothing
import SectionConjecture.LogBound.PlaneAnchor.SquareRealization
import SectionConjecture.LogBound.PlaneAnchor.SmallFibre
import SectionConjecture.LogBound.PlaneAnchor.TwistOpen

/-!
# Fixed classes of a single turn in the smooth plane family

Prefix III of the logarithm bound. A class on the Fermat fibre is fixed
by this loop if and only if it vanishes on the indicated alternating
square. The coefficient open contains the entire prescribed access path.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.PlaneAnchor.FermatTwist

open AlgebraicGeometry
open OAI.NumberTheory.Transcendence Betti PeriodBounds MarkedSystems IteratedPeriods.Etale
open OAI.AlgebraicGeometry.ZilberPink Jacobi Tangent
open PlaneEquation Fermat Filter Topology
open scoped unitInterval

variable [Current] {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {ι : Type} [Finite ι] {d : ℕ} {S : AffineChart E} {z : ι → S.A}
    {F : MvPolynomial (Option (Terms d)) S.A} {n : Type} [Fintype n] [DecidableEq n]
    {P : PlaneChart S z F} {Y : Panel 2 S.H n}

/-- Homogeneous coordinates of the affine point `(x, y)` on the chart `z = 1`, in the
coordinate order of `PlaneEquation` (the Fermat form there is `X 2 ^ d + X 0 ^ d - X 1 ^ d`). -/
def chartVec (q : ℂ × ℂ) : Fin 3 → ℂ := ![q.2, 1, q.1]

omit [Current] in
private theorem form_injective : Function.Injective (form (d := d) (R := ℂ)) := by
  classical
  have value (a : Terms d → ℂ) (m : Terms d) : (form a).coeff m.val = a m := by
    refine (MvPolynomial.coeff_sum Finset.univ
      (fun j : Terms d => MvPolynomial.monomial j.val (a j)) m.val).trans ?_
    rw [Finset.sum_eq_single m]
    · exact (MvPolynomial.coeff_monomial ..).trans (ite_eq_left rfl)
    · intro j _ hne
      exact (MvPolynomial.coeff_monomial ..).trans (ite_eq_right (fun h => hne (Subtype.ext h)))
    · simp
  intro f g h
  funext i
  exact (value f i).symm.trans ((congrArg (MvPolynomial.coeff i.val) h).trans (value g i))

omit [Finite ι] in
/-- Follow the deformation from the Fermat point, turn once around the
unique node, and return. The vanishing test is on the original fibre. -/
theorem single_twist [NeZero d] {B : PlaneSection P Y} {A : Plain E (Terms d)}
    (M : PlaneSmoothing B A) (ht : A.poly = PlaneEquation.test d E)
    (j : C(FermatGraph.Curve d, (universal A).pt (A.H.seat M.fermat)))
    (hj : ∀ q, PSpace.Rep ((model A.X).j.pt (j q).val) (chartVec q.val)) :
    ∃ γ : Path M.fermat M.fermat, ∀ w,
      M.stiff.tr ℚ 1 ((Path.Homotopic.Quotient.mk γ).map A.H.seat) w = w ↔
        loopValue ((FermatGraph.square d 0 0).map j.continuous)
          (Cell.singleB _ ℚ 1 (universal A) w) = 0 := by
  have hd := M.degree
  have ha := rot_pow hd
  obtain ⟨Q⟩ := traced_square hd ha
  obtain ⟨hseg, hline, ε, hε, hturn⟩ := twist_good A ht hd ha
  have lim : Tendsto (fun b : ℝ => b ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have hp : ContinuousAt (fun b : ℝ => b ^ 2) 0 := by fun_prop
    simpa using (hp.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
  obtain ⟨b, good, hb, hsmall⟩ := ((Q.small_fibre hd ha).and
    ((show ∀ᶠ b : ℝ in 𝓝[>] 0, 0 < b from self_mem_nhdsWithin).and
      (lim.eventually (gt_mem_nhds hε)))).exists
  change b ^ 2 < ε at hsmall
  obtain ⟨L⟩ := access hb
  have hp (t : I) : twist d (rot d * L.height t) ((L.scale t ^ 2 : ℝ) : ℂ) ∈ A.good := by
    obtain ⟨h, k, hl | hl⟩ := L.good t
    · simpa [hl] using hseg _ h
    · simpa [hl] using hline _ (sq_pos_of_pos k)
  obtain ⟨f, hf⟩ := twist_path A hd
    (a := fun t => rot d * L.height t) (t := fun t => ((L.scale t ^ 2 : ℝ) : ℂ))
    (by fun_prop) (by fun_prop) hp
  have f₀ : f 0 = M.fermat := by
    apply A.injective_coord
    apply form_injective
    rw [M.equation, hf, L.src.1, L.src.2]
    simp [deformation, zero_pow (by omega : d - 1 ≠ 0), zero_pow (by omega : d ≠ 0),
      sub_eq_add_neg]
  let y := f 1
  let path : Path M.fermat y := ⟨f, f₀, rfl⟩
  have hy : form (A.coord y) = deformation d (rot d) ((b ^ 2 : ℝ) : ℂ) := by
    simp only [y, hf, L.dst.1, L.dst.2, Complex.ofReal_one, mul_one]
  obtain ⟨c, hc⟩ := twist_path A hd (a := fun _ => rot d) (t := around (b ^ 2))
    continuous_const (around _).continuous
    (fun i => hturn _ (sq_pos_of_pos hb) hsmall.le _ (norm_around (sq_pos_of_pos hb) i))
  have end_eq (i : I) (hi : around (b ^ 2) i = ((b ^ 2 : ℝ) : ℂ)) : c i = y := by
    apply A.injective_coord
    apply form_injective
    rw [hc, hi, hy]
  let turn : Path y y := ⟨c, end_eq _ (around_zero _), end_eq _ (around_one _)⟩
  obtain ⟨incl, proj, emb, time_eq, full⟩ := at_pencil A hy
  obtain ⟨F, w, p, hF, F₀, F₁, closed, along⟩ :=
    square_access A hd Q L path hf j hj incl proj time_eq
  obtain ⟨H, T, hH, H₀, H₁, fixed⟩ := good incl emb time_eq full p along
  obtain ⟨G, hG, G₀, G₁⟩ := square_turn A (b := b) turn hc incl proj H T hH H₀ H₁
  exact ⟨(path.trans turn).trans path.symm, Smoothing.return_test (universal A) M.stiff
    A.H.seat path turn ((FermatGraph.square d 0 0).map j.continuous) p
    F hF F₀ F₁ closed G T hG G₀ G₁ fixed⟩

end SectionConjecture.LogBound.PlaneAnchor.FermatTwist

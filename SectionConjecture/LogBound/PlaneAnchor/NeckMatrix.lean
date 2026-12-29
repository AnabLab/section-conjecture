import SectionConjecture.LogBound.PlaneAnchor.GraphReturns
import SectionConjecture.LogBound.PlaneAnchor.IntersectionInputs
import SectionConjecture.LogBound.PlaneAnchor.ComponentColumns
import SectionConjecture.LogBound.PlaneAnchor.WaistExtension

/-!
# Intersection matrix of the chosen loops

Base the physical loops using arbitrary paths. Use the integral extension
of the waist readings, the pullbacks of classes on the normalization and
a transverse character in each non-tree collar. This constructs the matrix
on exactly the loops made from these waists, component arcs and graph returns.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing.Necks

open OAI.NumberTheory.Transcendence Betti
open scoped unitInterval

variable {O Y G B : Type} [TopologicalSpace O] [TopologicalSpace Y]
    [TopologicalSpace (Option G)] {near : C(O, Y)} {neck : C(Option G × I × Circle, Y)}

/-- The waist in a single cylinder. -/
def latitude (neck : C(Option G × I × Circle, Y)) (e : Option G) (t : I)
    {z : Circle} (u : Path z z) : Path (collar neck e (t, z)) (collar neck e (t, z)) :=
  ((Path.refl t).prod u).map (collar neck e).continuous

/-- Read the oriented loop using the same inclusion as in the pinch square. -/
theorem latitude_read (t : I) (j : C(Option G × Circle, Y))
    (hj : ∀ e z, j (e, z) = neck (e, t, z))
    (e : Option G) {z : Circle} (u : Path z z) {A : Type} [AddCommGroup A]
    (y : cohom A Y 1) :
    loopValue (latitude neck e t u) y =
      loopValue ((u.map (waistIn e).continuous).map j.continuous) y :=
  DFunLike.congr_fun (loopValue_congr (p := latitude neck e t u)
    (q := (u.map (waistIn e).continuous).map j.continuous) fun r => (hj e (u r)).symm) y

/-- The block conditions for the primitive loop criterion. Use
`prescribe_waists` for `prescribe`, `component_columns` for `zero` and
`middle`, and `ReturnLegs.back_spec` for `hb`. Each transverse test
uses the exterior of its own neck, constructed by `collar_data`. -/
theorem intersections [DecidableEq G] [Fintype B] [DecidableEq B]
    (x : Y) (t : I) (j : C(Option G × Circle, Y))
    (hj : ∀ e z, j (e, z) = neck (e, t, z))
    {z : Option G → Circle} (u : ∀ e, Path (z e) (z e))
    (aw : ∀ i : G, Path x (collar neck (some i) (t, z (some i))))
    {y : B → Y} (p : ∀ b, Path (y b) (y b)) (hp : ∀ b s, p b s ∈ Set.range near)
    (ac : ∀ b, Path x (y b))
    {l r : G → Circle} (cross : ∀ i, Path ((0 : I), l i) ((1 : I), r i))
    (back : ∀ i, Path (collar neck (some i) (1, r i)) (collar neck (some i) (0, l i)))
    (hb : ∀ i s, back i s ∈ returnSet near neck)
    (al : ∀ i, Path x (collar neck (some i) (0, l i)))
    (prescribe : ∀ v : G → ℤ, ∃ d : cohom ℤ Y 1, ∀ i,
      loopValue (((u (some i)).map (waistIn (some i)).continuous).map j.continuous) d = v i)
    (d : B → cohom ℤ Y 1) (J : Matrix B B ℤ) (hJ : IsUnit J)
    (zero : ∀ i b, character x (d b) (loopClass
      (((aw i).trans (latitude neck (some i) t (u (some i)))).trans (aw i).symm)) = 0)
    (middle : ∀ b k, J b k = character x (d k) (loopClass
      (((ac b).trans (p b)).trans (ac b).symm)))
    (T : ∀ i : G, Test near neck (some i)) :
    let w := fun i => ((aw i).trans (latitude neck (some i) t (u (some i)))).trans (aw i).symm
    let c := fun b => ((ac b).trans (p b)).trans (ac b).symm
    let g := fun i => ((al i).trans
      (((cross i).map (collar neck (some i)).continuous).trans (back i))).trans (al i).symm
    let loops := Sum.elim w (Sum.elim c g)
    ∃ (χ : (G ⊕ B ⊕ G) → (Additive (FundamentalGroup Y x) →+ ℤ))
      (M : Matrix (G ⊕ B ⊕ G) (G ⊕ B ⊕ G) ℤ),
      (∀ i k, M i k = χ k (loopClass (loops i))) ∧
      M.toBlocks₁₁ = 1 ∧ M.toBlocks₁₂ = 0 ∧
      IsUnit M.toBlocks₂₂.toBlocks₁₁ ∧ M.toBlocks₂₂.toBlocks₁₂ = 0 ∧
      M.toBlocks₂₂.toBlocks₂₂ = 1 := by
  intro w c g loops
  choose a ha using fun k => prescribe fun i => if i = k then 1 else 0
  let χw := fun k => character x (a k)
  let χc := fun k => character x (d k)
  let χg := fun k => (T k).χ x
  let χ := Sum.elim χw (Sum.elim χc χg)
  refine ⟨χ, Matrix.of fun i k => χ k (loopClass (loops i)),
    Integral.intersection_inputs w c g χw χc χg J hJ ?_ zero ?_ middle ?_ ?_⟩
  · intro i k
    unfold χw w
    rw [character_class, loopValue_conj, latitude_read t j hj]
    exact ha k i
  · exact fun i k => (T k).waist (some i) t (u (some i)) (aw i)
  · exact fun b k => (T k).component (ac b) (p b) (hp b)
  · exact fun i k => (T k).graph (cross i) (back i) (hb i) (al i)

end SectionConjecture.LogBound.PlaneAnchor.Smoothing.Necks

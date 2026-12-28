import SectionConjecture.LogBound.PlaneAnchor.LabelledLoops
import SectionConjecture.LogBound.PlaneAnchor.WordSquare

/-!
# Period rows of the punctured affine curve

For a path of tests use the cover in the original coordinates over the
whole interval. The starting sheet is the entry with the same label
throughout. No choice of a moving ordering over the rest of the curve
enters this comparison.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Comb.Label

open OAI.NumberTheory.Transcendence.Betti
open scoped unitInterval

variable {X n : Type} {m d : ℕ} {c : ℝ} {Δ : X × ℂ → ℂ} {F : X × ℂ × ℂ → ℂ}

variable (q : Label m d c Δ F)

/-- The curve over the punctured line, in the rotated base coordinate. -/
abbrev Curve := {z : q.Base × ℂ // F (q.val.1, q.abscissa z.1, z.2) = 0}

/-- The rotated projection to the punctured line. -/
def project (z : q.Curve) : q.Base := z.val.1

/-- The labelled point over the start of the comb. -/
def initial (i : Fin d) : {z : q.Curve // q.project z = q.bottom} :=
  ⟨⟨(q.bottom, q.val.2.2.2.2.2 i), by
    exact ((q.property.2.2.2.2.2.2.2.2.2.2.2.2) _).mpr ⟨i, rfl⟩⟩, rfl⟩

/-- The list from the test enumerates the fibre at the start. -/
def fibre : Fin d ≃ {z : q.Curve // q.project z = q.bottom} :=
  Equiv.ofBijective q.initial (by
    constructor
    · intro i j h
      exact q.property.2.2.2.2.2.2.2.2.2.2.2.1
        (congrArg (fun z => z.val.val.2) h)
    · rintro ⟨⟨⟨x, y⟩, h⟩, e⟩
      change x = q.bottom at e
      subst x
      obtain ⟨i, rfl⟩ := (q.property.2.2.2.2.2.2.2.2.2.2.2.2 y).mp h
      exact ⟨i, rfl⟩)

variable [TopologicalSpace X]

/-- Mark the cover with the actual ordered generators and starting sheets. -/
def Loops.marked (L : Loops m d c Δ F)
    (cover : ∀ q : Label m d c Δ F, IsCoveringMap q.project)
    (v : ∀ q : Label m d c Δ F, n → cohom ℂ q.Curve 1)
    (ind : ∀ q, LinearIndependent ℂ (v q)) (q : Label m d c Δ F) : WordCover m d n where
  B := q.Base
  E := q.Curve
  path := q.connected
  p := q.project
  cover := cover q
  b := q.bottom
  sheets := q.fibre
  γ := L.γ q
  gen := L.gen q
  c := v q
  ind := ind q

variable (s : C(I, Label m d c Δ F))

/-- The family of punctured lines along a path of labels. -/
abbrev Lines := {z : I × ℂ // Δ ((s z.1).val.1, z.2) ≠ 0}

/-- The relative plane curve over the punctured lines. -/
abbrev Surface := {z : Lines s × ℂ // F ((s z.1.val.1).val.1, z.1.val.2, z.2) = 0}

/-- The projection in the original coordinate, with the path parameter retained. -/
def projection (z : Surface s) : Lines s := z.val.1

/-- Include one rotated line in the family in the original coordinate. -/
def atTime (t : I) (x : (s t).Base) : Lines s :=
  ⟨(t, (s t).abscissa x), (s t).regular x⟩

/-- The inclusion of the punctured affine curve over time t. -/
def includeAt (t : I) : C((s t).Curve, Surface s) where
  toFun z := ⟨(atTime s t z.val.1, z.val.2), z.property⟩
  continuous_toFun := by unfold atTime abscissa; fun_prop

/-- On each fibre the change of coordinates is injective. -/
theorem includeAt_injective (t : I) : Function.Injective (includeAt s t) := by
  intro x y h
  apply Subtype.ext
  refine Prod.ext (Subtype.ext ?_) (congrArg (fun z => z.val.2) h)
  have hu : (s t).val.2.2.1 ≠ 0 := norm_ne_zero_iff.mp (by rw [(s t).property.2.2.1]; simp)
  apply mul_left_cancel₀ (star_ne_zero.mpr hu)
  exact congrArg (fun z : Surface s => z.val.1.val.2) h

/-- The two endpoint period rows agree when the marked classes are
restrictions of the same classes along this path of tests. -/
theorem Loops.same (L : Loops m d c Δ F)
    (cover : ∀ q : Label m d c Δ F, IsCoveringMap q.project)
    (v : ∀ q : Label m d c Δ F, n → cohom ℂ q.Curve 1)
    (ind : ∀ q, LinearIndependent ℂ (v q))
    (s : C(I, Label m d c Δ F)) (hp : IsCoveringMap (projection s))
    (a : n → cohom ℂ (Surface s) 1)
    (read : ∀ t k, v (s t) k = (pull ℂ (includeAt s t)).H 1 (a k)) :
    (L.marked cover v ind (s 0)).rows = (L.marked cover v ind (s 1)).rows := by
  funext w
  let A : C(I × I, Lines s) :=
    ⟨fun p => atTime s p.2 (routeWord (L.letter (s p.2)) w.2.val p.1), by
      have h := (L.word w.2.val).comp (show Continuous (fun p : I × I =>
        (p.1, s p.2)) by fun_prop)
      exact (continuous_snd.prodMk h).subtype_mk _⟩
  let b : C(I, Surface s) :=
    ⟨fun t => includeAt s t ((s t).initial w.1).val, by
      simp only [includeAt, atTime, initial, ContinuousMap.coe_mk, at_bottom, start, extent]
      fun_prop⟩
  have slice (t : I) : (L.marked cover v ind (s t)).Slice w (projection s) a
      (b t) (fun r => A (r, t)) :=
    ⟨includeAt s t, includeAt_injective s t, atTime s t, fun _ => rfl,
      rfl, fun _ => rfl, read t⟩
  refine WordCover.row_square hp A b ?_ ?_ (slice 0) (slice 1)
  · intro t
    exact congrArg (atTime s t) (routeWord (L.letter (s t)) w.2.val).source
  · intro t
    exact congrArg (atTime s t) (routeWord (L.letter (s t)) w.2.val).target

end SectionConjecture.LogBound.PlaneAnchor.Comb.Label

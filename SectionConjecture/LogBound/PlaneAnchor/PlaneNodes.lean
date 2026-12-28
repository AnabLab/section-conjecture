import SectionConjecture.LogBound.PlaneAnchor.CollisionFinite
import SectionConjecture.LogBound.PlaneAnchor.Pencil
import SectionConjecture.LogBound.PlaneAnchor.ProjectionFibres
import OAI.NumberTheory.Transcendence.Geo.Point.LocalFamily
import OAI.NumberTheory.Transcendence.Geo.Proj.RelMat

/-! # The two branches of the joined plane curve

The source on complex points is the disjoint union of the original curve and
the joining line. At an intersection, order the line first and the curve second.
At a self-intersection, choose the order once per image point. Both points are
on the original curve. The fibre tests use the ambient plane, with membership
in the image explicit for the test away from the nodes.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.JoiningSection.Nodes

open AlgebraicGeometry RowSelection

abbrev Plane := (PSpace.rel (Fin 3) (Sp ℂ)).ratPt
abbrev Line := (PSpace.rel (Fin 2) (Sp ℂ)).ratPt

/-- The line of equation `s₀ = 0`, with its two remaining homogeneous coordinates. -/
def line : Line → Plane := (PSpace.relEmb (Sp ℂ) (Fin.succEmb 2)).pt

theorem line_injective : Function.Injective line := by
  have := PSpace.isClosedImmersion_relEmb (Sp ℂ) (Fin.succEmb 2)
  exact SFT.Hom.injective_pt _

variable {C : SchFT ℂ} {P Q : C.ratPt} {n : ℕ}
  {J : JoiningSection C P Q n} [Fintype J.ι]
  {c d : (Fin n → J.ι) → ℂ}
  (h : (J.L ^ n).Generates (J.planeTriple c d))

/-- The map on complex points before contracting the joining line. -/
def image : C.ratPt ⊕ Line → Plane := Sum.elim (planeMap h).pt line

theorem on_line_iff (x : C.ratPt) :
    (planeMap h).pt x ∈ Set.range line ↔ x.val.eval J.coord = 0 := by
  rw [line, PSpace.relEmb_pt_range (Fin.succEmb 2) (planeMap_values h x)]
  simp [Fin.coe_succEmb, Fin.range_succ]

/-- The labels coming from the transverse hyperplane section. -/
abbrev Join (J : JoiningSection C P Q n) :=
  {x : C.ratPt // x.val.eval J.coord = 0}

/-- A label for a self-intersection records its image only. -/
abbrev Double :=
  {z : Plane // ∃ x y : C.ratPt, x ≠ y ∧ (planeMap h).pt x = z ∧ (planeMap h).pt y = z}

/-- Unlike ordered collision pairs, this type counts each node just once. -/
abbrev Label := Join J ⊕ Double h

def node : Label h → Plane := Sum.elim (fun x => (planeMap h).pt x.val) Subtype.val

def linePoint (x : Join J) : Line := ((on_line_iff h x.val).mpr x.property).choose

theorem linePoint_spec (x : Join J) : line (linePoint h x) = (planeMap h).pt x.val :=
  ((on_line_iff h x.val).mpr x.property).choose_spec

def first (z : Double h) : C.ratPt := z.property.choose
def second (z : Double h) : C.ratPt := z.property.choose_spec.choose

theorem double_spec (z : Double h) :
    first h z ≠ second h z ∧ (planeMap h).pt (first h z) = z.val ∧
      (planeMap h).pt (second h z) = z.val :=
  z.property.choose_spec.choose_spec

/-- At a joining node the false branch is on the line and the true branch
on the curve. At a self-node we use both lifts on the curve. -/
def branch : Bool → Label h → C.ratPt ⊕ Line
  | false, .inl x => .inr (linePoint h x)
  | true, .inl x => .inl x.val
  | false, .inr z => .inl (first h z)
  | true, .inr z => .inl (second h z)

theorem image_branch (b : Bool) (e : Label h) : image h (branch h b e) = node h e := by
  cases e with
  | inl x => cases b; exact linePoint_spec h x; rfl
  | inr z => cases b; exact (double_spec h z).2.1; exact (double_spec h z).2.2

theorem branch_ne (e : Label h) : branch h false e ≠ branch h true e := by
  cases e with
  | inl x => exact Sum.inr_ne_inl
  | inr z => exact fun q => (double_spec h z).1 (Sum.inl.inj q)

variable (T : Tests J c d)

include T

theorem double_off_line (z : Double h) : z.val ∉ Set.range line := by
  obtain ⟨hne, h₁, h₂⟩ := double_spec h z
  intro hz
  have h₀ := (on_line_iff h (first h z)).mp (h₁.symm ▸ hz)
  exact hne (eq_of_joining h T h₀ (h₁.trans h₂.symm))

theorem node_injective : Function.Injective (node h) := by
  rintro (x | z) (y | w) e
  · exact congrArg Sum.inl (Subtype.ext (eq_of_joining h T x.property e))
  · exact (double_off_line h T w ⟨linePoint h x, (linePoint_spec h x).trans e⟩).elim
  · exact (double_off_line h T z ⟨linePoint h y, (linePoint_spec h y).trans e.symm⟩).elim
  · exact congrArg Sum.inr (Subtype.ext e)

/-- The closed-fibre test for the ordered branches. -/
theorem over (e : Label h) (y : C.ratPt ⊕ Line) (hy : image h y = node h e) :
    ∃! b : Bool, branch h b e = y := by
  have disj : branch h false e = y ∨ branch h true e = y := by
    rcases e with x | z <;> rcases y with a | b
    · exact .inr (congrArg Sum.inl (eq_of_joining h T x.property hy.symm))
    · exact .inl (congrArg Sum.inr
        (line_injective ((linePoint_spec h x).trans hy.symm)))
    · obtain ⟨hne, h₁, h₂⟩ := double_spec h z
      rcases no_triples h T (x := first h z) (y := second h z) (z := a)
          (h₁.trans h₂.symm) (h₁.trans hy.symm) with bad | he | he
      · exact (hne bad).elim
      · exact .inl (congrArg Sum.inl he)
      · exact .inr (congrArg Sum.inl he)
    · exact (double_off_line h T z ⟨b, hy⟩).elim
  have ne := branch_ne h e
  rcases disj with rfl | rfl
  · exact ⟨false, rfl, fun b hb => by cases b; rfl; exact (ne hb.symm).elim⟩
  · exact ⟨true, rfl, fun b hb => by cases b; exact (ne hb).elim; rfl⟩

omit T in
/-- Away from the finite set of labelled values the map onto its image
is one-to-one. The image condition keeps points outside the curve out. -/
theorem off (z : Plane) (hz : z ∈ Set.range (image h)) (ho : z ∉ Set.range (node h)) :
    ∃! y, image h y = z := by
  obtain ⟨y, rfl⟩ := hz
  refine ⟨y, rfl, ?_⟩
  rintro (a | b) e <;> rcases y with x | t
  · by_cases he : a = x
    · exact congrArg Sum.inl he
    exact (ho ⟨.inr ⟨(planeMap h).pt x, a, x, he, e, rfl⟩, rfl⟩).elim
  · have h₀ := (on_line_iff h a).mp ⟨t, e.symm⟩
    exact (ho ⟨.inl ⟨a, h₀⟩, e⟩).elim
  · have h₀ := (on_line_iff h x).mp ⟨b, e⟩
    exact (ho ⟨.inl ⟨x, h₀⟩, rfl⟩).elim
  · exact congrArg Sum.inr (line_injective e)

/-- Finiteness uses the actual two-point transversality test on the curve. -/
theorem finite_label [Smooth C.π] [IsProjective C.π] (hd : ∀ x, C.π.rdim x = 1) :
    Finite (Label h) := by
  have hj : Finite (Join J) := finite_zero J hd
  have hdbl : Finite (Double h) := by
    have hc := finite_collisions h T (Projection.collision_finite C hd)
    apply Set.finite_coe_iff.mpr
    refine (hc.image (fun p => (planeMap h).pt p.1)).subset ?_
    rintro z ⟨x, y, ne, e, e'⟩
    exact ⟨(x, y), ⟨ne, e.trans e'.symm⟩, e⟩
  exact inferInstanceAs (Finite (Join J ⊕ Double h))

/-- The two prescribed points give distinct nodes, both on the joining line. -/
theorem distinct_marks (hne : P ≠ Q) :
    ∃ x y : Join J, x.val = P ∧ y.val = Q ∧ node h (.inl x) ≠ node h (.inl y) := by
  refine ⟨⟨P, (J.mem_support_iff _).mp J.left⟩, ⟨Q, (J.mem_support_iff _).mp J.right⟩,
    rfl, rfl, fun e => hne ?_⟩
  exact congrArg Subtype.val (Sum.inl.inj (node_injective h T e))

/-- Every labelled point has at least one preimage on the original curve. -/
def curvePoint : Label h → C.ratPt := Sum.elim Subtype.val (second h)

omit T in
theorem curvePoint_spec (e : Label h) : (planeMap h).pt (curvePoint h e) = node h e := by
  cases e with
  | inl x => rfl
  | inr z => exact (double_spec h z).2.2

variable (V : Vertical J c d)

include V

/-- Separation of the poles rules out double fibres at infinity. -/
theorem finite_coord (e : Label h) (x : C.ratPt) (hx : (planeMap h).pt x = node h e) :
    x.val.eval (J.planeSection c) ≠ 0 := by
  rcases e with j | z
  · have eq := eq_of_joining h T j.property hx.symm
    exact eq ▸ V.denominator.1 _ j.property
  · obtain ⟨hne, h₁, h₂⟩ := double_spec h z
    obtain ⟨y, hxy, hy⟩ : ∃ y : C.ratPt, x ≠ y ∧ (planeMap h).pt y = node h (.inr z) := by
      by_cases eq : x = first h z
      · exact ⟨_, eq.symm ▸ hne, h₂⟩
      · exact ⟨_, eq, h₁⟩
    have eq := hx.trans hy.symm
    have nx : x.val.eval J.coord ≠ 0 := fun hz => hxy (eq_of_joining h T hz eq)
    have ny : y.val.eval J.coord ≠ 0 := fun hz => hxy (eq_of_joining h T hz eq.symm).symm
    have a := planeMap_rep h x
    rw [eq] at a
    have b := planeMap_rep h y
    intro xc
    have p : x.val.eval J.coord * y.val.eval (J.planeSection c) =
        x.val.eval (J.planeSection c) * y.val.eval J.coord := a.cross b 0 1
    rw [xc, zero_mul] at p
    have yc := (mul_eq_zero.mp p).resolve_left nx
    exact V.poles x y xc yc hxy ((div_eq_div_iff nx ny).mpr
      ((a.cross b 2 0).trans (mul_comm _ _)))

/-- Coordinates on the affine chart of the vertical projection, ordered as
abscissa and ordinate. The equation of the joining line is `y = 0`. -/
def coords (e : Label h) : Fin 2 → ℂ :=
  let f := (curvePoint h e).val.eval
  ![f (J.planeSection d) / f (J.planeSection c), f J.coord / f (J.planeSection c)]

theorem coords_rep (e : Label h) :
    PSpace.Rep (PSpace.relPt (node h e)) ![coords h e 1, 1, coords h e 0] := by
  let x := curvePoint h e
  have hn := finite_coord h T V e x (curvePoint_spec h e)
  let u : ℂˣ := Units.mk0 _ hn
  have eq : u⁻¹ • ![x.val.eval J.coord, x.val.eval (J.planeSection c),
        x.val.eval (J.planeSection d)] = ![coords h e 1, 1, coords h e 0] := by
    funext i
    change (↑(u⁻¹) : ℂ) * _ = _
    rw [Units.val_inv_eq_inv_val]
    fin_cases i <;> simp [u, coords, ← show x = curvePoint h e from rfl, hn,
      div_eq_mul_inv, mul_comm]
  rw [← eq, ← curvePoint_spec h e]
  exact (planeMap_rep h x).unit_smul _

theorem coords_injective : Function.Injective (coords h) := by
  intro e f eq
  have a := coords_rep h T V e
  rw [eq] at a
  exact node_injective h T (PSpace.relPt_injective (a.unique (coords_rep h T V f)))

theorem ordinate_zero_iff (e : Label h) :
    coords h e 1 = 0 ↔ ∃ j : Join J, e = Sum.inl j := by
  have hn := finite_coord h T V e _ (curvePoint_spec h e)
  change (curvePoint h e).val.eval J.coord / _ = 0 ↔ _
  rw [div_eq_zero_iff, or_iff_left hn]
  cases e with
  | inl j => exact iff_of_true j.property ⟨j, rfl⟩
  | inr z =>
    refine iff_of_false (fun hz => double_off_line h T z ?_) ?_
    · have m := (on_line_iff h (curvePoint h (.inr z))).mpr hz
      rwa [← (double_spec h z).2.2]
    · rintro ⟨j, he⟩
      cases he

end SectionConjecture.LogBound.PlaneAnchor.JoiningSection.Nodes

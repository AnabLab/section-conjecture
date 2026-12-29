import Mathlib.Topology.Homotopy.Contractible

/-!
# Filling a continuous family of squares in a contractible space

This file proves C2.16 of the plan on issue #2721 (point 4 of the finite comparison on the radial
probe): four families of paths in a contractible space, parametrized by `z` and with matching
corners, are the four edges of a family of squares that is jointly continuous in the square and
in `z`.

The four edges glue to a map `SquareFamily.boundary` on the boundary of the square times `Z`.
A contraction of the space extends it over the square: at distance `m` from the centre `(1/2, 1/2)`
(in the maximum norm, so `m = 1/2` on the boundary) the filling is the contraction at time `2 - 4m`
of the boundary value in the same direction. For `m ≤ 1/4` it is constant, so the direction only
matters where `1/4 ≤ m`, and there the radial projection to the boundary is continuous. No
compactness of the parameter space is needed for this.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing

open scoped unitInterval

namespace SquareFamily

/-- The boundary of the unit square, times the parameter space `Z`. -/
def sides (Z : Type) : Set (I × I × Z) :=
  {x | ((x.1 = 0 ∨ x.1 = 1) ∨ x.2.1 = 0) ∨ x.2.1 = 1}

/-- The distance to the centre of the square in the maximum norm. -/
def radius {Z : Type} (x : I × I × Z) : ℝ :=
  max |(x.1 : ℝ) - 1 / 2| |(x.2.1 : ℝ) - 1 / 2|

/-- One coordinate of the radial projection to the boundary, for a point at distance `m` from the
centre. The denominator is cut off at `m = 1/4`, so that the formula is continuous everywhere. -/
def push (m : ℝ) (t : I) : I :=
  Set.projIcc 0 1 zero_le_one (1 / 2 + ((t : ℝ) - 1 / 2) / (2 * max m (1 / 4)))

/-- The radial projection to the boundary of the square, with the parameter `z` retained. -/
def project {Z : Type} (x : I × I × Z) : I × I × Z :=
  (push (radius x) x.1, push (radius x) x.2.1, x.2.2)

/-- The distance to the centre is continuous. -/
theorem continuous_radius {Z : Type} [TopologicalSpace Z] :
    Continuous (radius : I × I × Z → ℝ) := by
  unfold radius
  fun_prop

/-- The cut-off radial projection is continuous. -/
theorem continuous_project {Z : Type} [TopologicalSpace Z] :
    Continuous (project : I × I × Z → I × I × Z) := by
  have key (f : I × I × Z → I) (hf : Continuous f) :
      Continuous fun x ↦ push (radius x) (f x) := by
    refine continuous_projIcc.comp (continuous_const.add (Continuous.div (by fun_prop)
      (continuous_const.mul (continuous_radius.max continuous_const)) fun x ↦ ?_))
    have := le_max_right (radius x) (1 / 4)
    positivity
  exact (key _ continuous_fst).prodMk
    ((key _ (by fun_prop)).prodMk (by fun_prop))

/-- Every coordinate is at distance at most `1/2` from the centre. -/
theorem abs_sub_half_le (t : I) : |(t : ℝ) - 1 / 2| ≤ 1 / 2 := by
  rw [abs_le]
  constructor <;> linarith [t.2.1, t.2.2]

/-- The boundary of the square is at distance `1/2` from the centre. -/
theorem radius_eq_of_mem_sides {Z : Type} {x : I × I × Z} (hx : x ∈ sides Z) :
    radius x = 1 / 2 := by
  apply le_antisymm (max_le (abs_sub_half_le _) (abs_sub_half_le _))
  rcases hx with ((h | h) | h) | h
  · exact le_max_of_le_left (by rw [h]; norm_num)
  · exact le_max_of_le_left (by rw [h]; norm_num [abs_of_pos])
  · exact le_max_of_le_right (by rw [h]; norm_num)
  · exact le_max_of_le_right (by rw [h]; norm_num [abs_of_pos])

/-- The radial projection fixes the boundary of the square. -/
theorem project_eq_self {Z : Type} {x : I × I × Z} (hx : x ∈ sides Z) : project x = x := by
  have key (t : I) : push (1 / 2) t = t := by
    have h : (1 / 2 + ((t : ℝ) - 1 / 2) / (2 * max (1 / 2) (1 / 4)) : ℝ) = t := by
      rw [max_eq_left (by norm_num)]
      ring
    rw [push, h, Set.projIcc_val]
  simp only [project, radius_eq_of_mem_sides hx, key]

/-- A coordinate that realizes the distance to the centre is pushed to an end of the interval. -/
theorem push_eq_zero_or_one {m : ℝ} (hm : 1 / 4 ≤ m) {t : I} (ht : m = |(t : ℝ) - 1 / 2|) :
    push m t = 0 ∨ push m t = 1 := by
  have hm0 : m ≠ 0 := by linarith
  rw [push, max_eq_left hm]
  rcases abs_choice ((t : ℝ) - 1 / 2) with h | h
  · right
    have : (1 / 2 + ((t : ℝ) - 1 / 2) / (2 * m) : ℝ) = 1 := by
      rw [← h, ← ht]
      field_simp
      norm_num
    rw [this]
    exact Set.projIcc_right _
  · left
    have h' : (t : ℝ) - 1 / 2 = -m := by linarith
    have : (1 / 2 + ((t : ℝ) - 1 / 2) / (2 * m) : ℝ) = 0 := by
      rw [h']
      field_simp
      norm_num
    rw [this]
    exact Set.projIcc_left _

/-- Away from the centre the radial projection lands in the boundary of the square. -/
theorem project_mem_sides {Z : Type} {x : I × I × Z} (hx : 1 / 4 ≤ radius x) :
    project x ∈ sides Z := by
  rcases max_choice |(x.1 : ℝ) - 1 / 2| |(x.2.1 : ℝ) - 1 / 2| with h | h
  · exact Or.inl (Or.inl (push_eq_zero_or_one hx h))
  · rcases push_eq_zero_or_one hx h with h | h
    · exact Or.inl (Or.inr h)
    · exact Or.inr h

/-- A map on the boundary of the square, with a parameter, into a contractible space extends to
the whole square. The parameter space is arbitrary. -/
theorem exists_extension {Z X : Type} [TopologicalSpace Z] [TopologicalSpace X]
    [ContractibleSpace X] {b : I × I × Z → X} (hb : ContinuousOn b (sides Z)) :
    ∃ H : C(I × I × Z, X), ∀ x ∈ sides Z, H x = b x := by
  obtain ⟨c, ⟨K⟩⟩ := id_nullhomotopic X
  let τ (x : I × I × Z) : I := Set.projIcc 0 1 zero_le_one (2 - 4 * radius x)
  have hτ : Continuous τ :=
    continuous_projIcc.comp (continuous_const.sub (continuous_const.mul continuous_radius))
  let F (x : I × I × Z) : X := K (τ x, b (project x))
  have hin : ContinuousOn F {x | radius x ≤ 1 / 4} := by
    refine (continuousOn_const (c := c)).congr fun x (hx : radius x ≤ 1 / 4) ↦ ?_
    have h : τ x = 1 := Set.projIcc_of_right_le _ (by linarith)
    simp [F, h]
  have hout : ContinuousOn F {x | 1 / 4 ≤ radius x} :=
    K.continuous.comp_continuousOn (hτ.continuousOn.prodMk
      (hb.comp continuous_project.continuousOn fun _ hx ↦ project_mem_sides hx))
  have hF : Continuous F := by
    rw [← continuousOn_univ]
    refine (hin.union_of_isClosed hout (isClosed_le continuous_radius continuous_const)
      (isClosed_le continuous_const continuous_radius)).mono
      fun x _ ↦ le_total (radius x) (1 / 4)
  refine ⟨⟨F, hF⟩, fun x hx ↦ ?_⟩
  have h : τ x = 0 :=
    Set.projIcc_of_le_left _ (by rw [radius_eq_of_mem_sides hx]; norm_num)
  simp [F, h, project_eq_self hx]

/-- The four edges, glued to a map on the boundary of the square (with junk values inside). -/
def boundary {Z X : Type} (p q l r : I × Z → X) (x : I × I × Z) : X :=
  open Classical in
  if x.1 = 0 then p x.2 else if x.1 = 1 then q x.2 else
    if x.2.1 = 0 then l (x.1, x.2.2) else r (x.1, x.2.2)

end SquareFamily

/-- A family of squares in a contractible space with all four edges
prescribed. The parameter z is retained throughout the filling. -/
theorem fill_square_family {Z X : Type} [TopologicalSpace Z] [CompactSpace Z] [T2Space Z]
    [TopologicalSpace X] [ContractibleSpace X]
    (p q l r : C(I × Z, X))
    (pl : ∀ z, p (0, z) = l (0, z)) (pr : ∀ z, p (1, z) = r (0, z))
    (ql : ∀ z, q (0, z) = l (1, z)) (qr : ∀ z, q (1, z) = r (1, z)) :
    ∃ H : C(I × I × Z, X),
      (∀ s z, H (0, s, z) = p (s, z)) ∧ (∀ s z, H (1, s, z) = q (s, z)) ∧
      (∀ t z, H (t, 0, z) = l (t, z)) ∧ ∀ t z, H (t, 1, z) = r (t, z) := by
  let b := SquareFamily.boundary p q l r
  have hp (s : I) (z : Z) : b (0, s, z) = p (s, z) := by simp [b, SquareFamily.boundary]
  have hq (s : I) (z : Z) : b (1, s, z) = q (s, z) := by simp [b, SquareFamily.boundary]
  have hl (t : I) (z : Z) : b (t, 0, z) = l (t, z) := by
    by_cases h0 : t = 0
    · rw [h0, hp, pl]
    by_cases h1 : t = 1
    · rw [h1, hq, ql]
    simp [b, SquareFamily.boundary, h0, h1]
  have hr (t : I) (z : Z) : b (t, 1, z) = r (t, z) := by
    by_cases h0 : t = 0
    · rw [h0, hp, pr]
    by_cases h1 : t = 1
    · rw [h1, hq, qr]
    simp [b, SquareFamily.boundary, h0, h1]
  have c0 : IsClosed {x : I × I × Z | x.1 = 0} := isClosed_eq (by fun_prop) (by fun_prop)
  have c1 : IsClosed {x : I × I × Z | x.1 = 1} := isClosed_eq (by fun_prop) (by fun_prop)
  have c2 : IsClosed {x : I × I × Z | x.2.1 = 0} := isClosed_eq (by fun_prop) (by fun_prop)
  have c3 : IsClosed {x : I × I × Z | x.2.1 = 1} := isClosed_eq (by fun_prop) (by fun_prop)
  have b0 : ContinuousOn b {x | x.1 = 0} := by
    refine (p.continuous.comp continuous_snd).continuousOn.congr ?_
    rintro ⟨_, s, z⟩ rfl
    exact hp s z
  have b1 : ContinuousOn b {x | x.1 = 1} := by
    refine (q.continuous.comp continuous_snd).continuousOn.congr ?_
    rintro ⟨_, s, z⟩ rfl
    exact hq s z
  have b2 : ContinuousOn b {x | x.2.1 = 0} := by
    refine (l.continuous.comp (f := fun x : I × I × Z ↦ (x.1, x.2.2))
      (by fun_prop)).continuousOn.congr ?_
    rintro ⟨t, _, z⟩ rfl
    exact hl t z
  have b3 : ContinuousOn b {x | x.2.1 = 1} := by
    refine (r.continuous.comp (f := fun x : I × I × Z ↦ (x.1, x.2.2))
      (by fun_prop)).continuousOn.congr ?_
    rintro ⟨t, _, z⟩ rfl
    exact hr t z
  have hb : ContinuousOn b (SquareFamily.sides Z) :=
    ((b0.union_of_isClosed b1 c0 c1).union_of_isClosed b2 (c0.union c1) c2).union_of_isClosed b3
      ((c0.union c1).union c2) c3
  obtain ⟨H, hH⟩ := SquareFamily.exists_extension hb
  exact ⟨H, fun s z ↦ (hH _ (.inl (.inl (.inl rfl)))).trans (hp s z),
    fun s z ↦ (hH _ (.inl (.inl (.inr rfl)))).trans (hq s z),
    fun t z ↦ (hH _ (.inl (.inr rfl))).trans (hl t z),
    fun t z ↦ (hH _ (.inr rfl)).trans (hr t z)⟩

end SectionConjecture.LogBound.PlaneAnchor.Smoothing

import SectionConjecture.LogBound.PlaneAnchor.RegularTotal
import SectionConjecture.LogBound.PlaneAnchor.SeamExterior
import SectionConjecture.LogBound.PlaneAnchor.VerticalDegree

/-!
# The prescribed exterior of the completed projective family

Take both charts on the same family, including the line at infinity.
The closed exterior is parametrized over an open neighbourhood of the
central parameter, with both labels on every neck retained.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneEquation

open AlgebraicGeometry MvPolynomial Set Topology Smoothing.Exterior Node

variable {S G E : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {U : Set (S × G × ℂ)} {F : Pencil S G} {d : ℕ}
    {c : S × G × ℂ → Terms d → ℂ} {p : S} {g : G}

/-- A point [y,1,1] on the central curve belongs to both coordinate charts. -/
theorem completion (ho : IsOpen U) (hb : (p, g, (0 : ℂ)) ∈ U)
    (hd : 0 < d) (monic : eval ![1,0,0] (form (c (p,g,0))) ≠ 0)
    (eq : ∀ t, F.equation t = eval (triple false t.2) (form (c t.1))) :
    Nonempty (Completion F U c) := by
  let f (i : Bool) (t : (S × G × ℂ) × ℂ × ℂ) :=
    bif i then eval (triple true t.2) (form (c t.1)) else F.equation t
  have hf (i t) : f i t = eval (triple i t.2) (form (c t.1)) := by
    cases i
    · exact eq t
    · rfl
  obtain ⟨-, -, -, y, line⟩ :=
    vertical_degree hd _ (homogeneous _) monic 1
  have ne (i) : ∃ b ∈ U, ∃ z, f i (b,z) = 0 := by
    refine ⟨_, hb, (1,y), ?_⟩
    rw [hf]
    cases i <;> exact line
  obtain ⟨P, he, tag⟩ := cover_total ho f hf ne
  exact ⟨⟨P, by rw [he]; rfl, by rw [he]; exact hf,
    fun i => (tag i).1, fun i => (tag i).2.1, fun i => (tag i).2.2⟩⟩

variable [NormedSpace ℝ S] [IsScalarTower ℝ ℂ S] [FiniteDimensional ℂ S]
    [NormedSpace ℝ G] [IsScalarTower ℝ ℂ G] [FiniteDimensional ℂ G]
    [Finite E] [Nonempty E]
    {A : E → Node.Chart S G} {K : Set (S × G × ℂ)} {a : E → S → ℂ × ℂ}
    {u v : E → ℂ}

/-- Cuts on the same projective family as the central incidence maps.
The resulting product keeps the identity over the central parameter. -/
theorem Completion.product (W : Node.Chart.SeamWindow F A p g)
    (H : Node.Chart.Cuts F A W.U K W.radius u v)
    (hK : K ∈ 𝓝 (p, g, (0 : ℂ))) (D : Completion F W.U c)
    (ha : ∀ e, (A e).At F p (a e) g)
    (hn : NodalForm (c (p, g, 0)) (fun e => triple false (a e p)))
    (hc : ∀ m, AnalyticAt ℂ (fun b => c b m) (p,g,0))
    (cont : ∀ m, ContinuousOn (fun b => c b m) K) :
    let π := fun x : total W.U c => x.val.1
    let b := (p, g, (0 : ℂ))
    let Z := H.exterior π D.j
    IsCompact Z ∧ ∃ V : Set (S × G × ℂ), IsOpen V ∧ b ∈ V ∧
      ∃ R : H.Product π D.j V (fibreAt π Z b),
        (∀ s o, s.val = b → R.map (s, o) = o.val) ∧ ∀ i z, (R.label i z).val = H.rim D.j i b z := by
  refine W.exterior H hK D.j D.embed D.base continuous_subtype_val.fst
    (compact_total H.compact H.sub cont) D.P false D.affine D.at_affine ?_
  intro x hx hb
  change x.val.1 = (p,g,0) at hb
  refine D.regular ?_ ?_ (D.misses H ha hx hb)
  · rw [hb]; exact hc
  · rw [hb]; exact hn

end SectionConjecture.LogBound.PlaneAnchor.PlaneEquation

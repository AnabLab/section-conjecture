import SectionConjecture.LogBound.PlaneAnchor.PencilAnnulus

/-!
# Reading the twist of the projective pencil on one test loop

Both the exterior path and the loop used to test fixed classes are
specified in the nodal product chart.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.PlaneAnchor.Fermat.InFibre

open Metric Smoothing OAI.NumberTheory.Transcendence Betti
open scoped unitInterval

variable {d : ℕ} {a : ℂ} {r s : ℝ} {Y : Type} [TopologicalSpace Y]
    {e : OpenPartialHomeomorph (Pencil d a) (ℂ × ℂ)}
    {j : C(Y, Pencil d a)} (h : InFibre e r s j)

include h

/-- On the fibre, the change of the first coordinate determines the whole
test loop. Absorb the starting phase into the basepoint of the loop. -/
theorem test_path (b : C(I, ℝ)) (f : C(I × Circle, Y))
    (ran : Set.range f = j ⁻¹' filled e r)
    (hfst : ∀ i z, (e (j (f (i, z)))).1 = (b i : ℂ) * (z : ℂ))
    {x : Y} (p : Path x x) (hp : ∀ t, j (p t) ∈ filled e r)
    (α : C(I, ℝ)) (hα₀ : α 0 = 0) (hα₁ : α 1 = 1)
    (ang : ∀ t, (e (j (p t))).1 =
      (e (j x)).1 * (Circle.exp (2 * Real.pi * α t) : ℂ)) :
    ∃ (w : I × Circle) (q : Path w w), (∀ t, f (q t) = p t) ∧
      ∀ t, (q t).2 = w.2 * Circle.exp (2 * Real.pi * α t) := by
  have hx : x ∈ Set.range f := by
    rw [ran]
    exact p.source ▸ hp 0
  obtain ⟨⟨i, z⟩, hi⟩ := hx
  let u : C(I, I × Circle) := ⟨fun t => (i, z * Circle.exp (2 * Real.pi * α t)), by fun_prop⟩
  let q : Path (i,z) (i,z) := ⟨u, by simp [u, hα₀], by simp [u, hα₁]⟩
  refine ⟨_, q, fun t => h.first_inj ?_ (hp t) ?_, fun _ => rfl⟩
  · exact (show f (q t) ∈ j ⁻¹' filled e r by rw [← ran]; exact Set.mem_range_self _)
  · rw [ang, ← hi]
    change (e (j (f (i, z * Circle.exp (2 * Real.pi * α t))))).1 = _
    rw [hfst, hfst, Circle.coe_mul, mul_assoc (b i : ℂ)]

/-- Test fixed classes in the given presentation of the projective fibre. -/
theorem reads {A : Type} [AddCommGroup A] (M : Sweep e r s j)
    (T : C(Y, Y)) (final : ∀ y, j (T y) = M.F (1, y))
    (u v : ℂ) (hu : ‖u‖ = r) (hv : ‖v‖ = r)
    (γ : C(I, Pencil d a)) (hγ : ∀ t, time (γ t) = (s : ℂ) ∧ γ t ∉ filled e (r / 2))
    (h₀ : γ 0 = e.symm ((s : ℂ) / v, v)) (h₁ : γ 1 = e.symm (u, (s : ℂ) / u))
    {x : Y} (p : Path x x) (hp : ∀ t, j (p t) ∈ filled e r)
    (α : C(I, ℝ)) (hα₀ : α 0 = 0) (hα₁ : α 1 = 1)
    (ang : ∀ t, (e (j (p t))).1 =
      (e (j x)).1 * (Circle.exp (2 * Real.pi * α t) : ℂ))
    (w : cohom A Y 1) : (pull A T).H 1 w = w ↔ loopValue p w = 0 := by
  let _ := h.emb.t2Space
  obtain ⟨b, F, hb₀, hb₁, hb, fst, inj, range, ends⟩ := waist_chart h.radius h.pos h.small
  obtain ⟨f, hf, he, ran⟩ := h.put F range
  have mem (z) : j (f z) ∈ filled e r :=
    show f z ∈ j ⁻¹' filled e r by rw [← ran]; exact Set.mem_range_self _
  have hf₁ (i : I) (z : Circle) : (e (j (f (i,z)))).1 = (b i : ℂ) * (z : ℂ) := by
    rw [he, fst]
  have emb : Topology.IsEmbedding f :=
    (f.continuous.isClosedEmbedding (fun x y eq => inj
      ((he x).symm.trans ((congrArg (fun t => e (j t)) eq).trans (he y))))).isEmbedding
  obtain ⟨z, z₀, z₁⟩ := ends u v hu hv
  obtain ⟨g, hg⟩ := factor_map j h.emb γ fun t => h.full _ (hγ t).1
  let back : Path (f (1, z 1)) (f (0, z 0)) :=
    ⟨g, h.emb.injective (show j (g 0) = j (f (1, z 1)) by rw [hg, h₀, hf, z₁]),
      h.emb.injective (show j (g 1) = j (f (0, z 0)) by rw [hg, h₁, hf, z₀])⟩
  have hc : closedBall 0 (r / 2) ⊆ e.target :=
    (closedBall_subset_closedBall (half_le_self h.radius.le)).trans h.into
  have outside (y : Y) (hy : j y ∉ filled e (r / 2)) : T y = y := by
    apply h.emb.injective
    rw [final, M.fixed y]
    exact (mem_exterior e).mpr fun hx =>
      le_of_not_ge fun hle => hy ((mem_filled e hc).mpr ⟨hx, hle⟩)
  have fix (t) : T (back t) = back t :=
    outside (g t) (by rw [hg]; exact (hγ t).2)
  let U := j ⁻¹' (e.source ∩ e ⁻¹' ball 0 r)
  let V := j ⁻¹' (filled e (r / 2))ᶜ
  have cover (y) : y ∈ U ∨ y ∈ V := by
    by_cases hy : j y ∈ filled e (r / 2)
    · obtain ⟨hy', hn⟩ := (mem_filled e hc).mp hy
      exact Or.inl ⟨hy', by simpa using hn.trans_lt (half_lt_self h.radius)⟩
    exact Or.inr hy
  have sub : U ⊆ Set.range f := by
    rw [ran]
    intro y hy
    exact (mem_filled e h.into).mpr ⟨hy.1, by simpa using ball_subset_closedBall hy.2⟩
  obtain ⟨_, q, hq, hangle⟩ := h.test_path b f ran hf₁ p hp α hα₀ hα₁ ang
  have eq : loopValue (A := A) (q.map f.continuous) = loopValue p := loopValue_congr hq
  rw [← eq]
  exact collar_fixed T f emb (M.ρ.comp b)
    (by change M.ρ (b 0) = _; rw [hb₀, M.large])
    (by change M.ρ (b 1) = _; rw [hb₁, M.small])
    (h.on_cylinder M T final b hb f mem hf₁) z back fix U V
    ((e.isOpen_inter_preimage isOpen_ball).preimage j.continuous)
    ((closed_filled e hc).isOpen_compl.preimage j.continuous) cover sub outside
    q α hα₀ hα₁ hangle w

end SectionConjecture.LogBound.PlaneAnchor.Fermat.InFibre

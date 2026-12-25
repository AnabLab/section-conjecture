import OAI.NumberTheory.Transcendence.Curves.Paths.TopRealize

/-!
# Finite quotients of a fundamental group and connected Galois coverings

Let `p : P → M` be a connected covering of a path connected space on which a group `G` acts on the
right, over `M` and simply transitively on the fibre over `x`. The monodromy defines a surjection
`π₁(M, x) → G` (`exists_hom_of_torsor`), whose kernel acts trivially on the fibre of every
connected covering of `M` dominated by `P`. Conversely, every finite quotient of `π₁(M, x)` is the
monodromy of a connected finite covering (`exists_covering_of_hom`).
-/

noncomputable section

open Function OAI.NumberTheory.Transcendence.Curves

namespace SectionConjecture.Standard.GeometricPi1

variable {M P : Type} [TopologicalSpace M] [TopologicalSpace P]

/-- The monodromy surjection of a connected Galois covering. The elements of its kernel act
trivially on the fibres of the connected coverings between `P` and `M`. -/
theorem exists_hom_of_torsor {p : P → M} (hp : IsCoveringMap p) [PathConnectedSpace P]
    (x : M) (e₀ : Pfiber p x) {G : Type} [Group G] (a : G → P → P) (hac : ∀ g, Continuous (a g))
    (hap : ∀ g e, p (a g e) = p e) (ham : ∀ g h e, a (g * h) e = a h (a g e))
    (hinj : ∀ g h, ∀ e, a g e = a h e → g = h)
    (htrans : ∀ e e' : P, p e = p e' → ∃ g, a g e = e') :
    ∃ φ : FundamentalGroup M x →* G, Surjective φ ∧
      ∀ (E : Type) [TopologicalSpace E] (q : E → M) (hq : IsCoveringMap q) (f : P → E),
        Continuous f → (∀ e, q (f e) = p e) → PathConnectedSpace E →
          ∀ γ : FundamentalGroup M x, φ γ = 1 → ∀ u : Pfiber q x, hq.monodromy γ u = u := by
  let b (g : G) (y : M) (e : Pfiber p y) : Pfiber p y := Covering.fiberOver (hap g) y e
  have hb (g : G) {y z : M} (γ : Path.Homotopic.Quotient y z) (e : Pfiber p y) :
      hp.monodromy γ (b g y e) = b g z (hp.monodromy γ e) :=
    Covering.map_fiberOver hp hp (hac g) (hap g) γ e
  have ht (e : Pfiber p x) : ∃ g, b g x e₀ = e := by
    obtain ⟨g, hg⟩ := htrans e₀ e (e₀.2.trans e.2.symm)
    exact ⟨g, Subtype.ext hg⟩
  have hi {g h : G} (e : Pfiber p x) (h' : b g x e = b h x e) : g = h :=
    hinj g h e (congrArg Subtype.val h')
  have hbm (g h : G) (e : Pfiber p x) : b (g * h) x e = b h x (b g x e) :=
    Subtype.ext (ham g h e)
  choose φ hφ using fun γ : FundamentalGroup M x ↦ ht (hp.monodromy γ e₀)
  have hmul (γ δ : FundamentalGroup M x) : φ (γ * δ) = φ γ * φ δ := by
    refine hi e₀ ?_
    rw [hφ, hbm, hφ, ← hb, hφ]
    exact (Covering.action hp).act_trans δ γ e₀
  refine ⟨MonoidHom.mk' φ hmul, fun g ↦ ?_, fun E _ q hq f hf hqf hE γ hγ u ↦ ?_⟩
  · obtain ⟨γ, hγ⟩ := (Covering.exists_monodromy_eq hp e₀ (b g x e₀)).mpr
      (PathConnectedSpace.joined _ _)
    exact ⟨γ, hi e₀ ((hφ γ).trans hγ)⟩
  · let F (y : M) : Pfiber p y → Pfiber q y := Covering.fiberOver hqf y
    have hF {y z : M} (γ : Path.Homotopic.Quotient y z) (e : Pfiber p y) :
        hq.monodromy γ (F y e) = F z (hp.monodromy γ e) :=
      Covering.map_fiberOver hp hq hf hqf γ e
    obtain ⟨δ, rfl⟩ := (Covering.exists_monodromy_eq hq (F x e₀) u).mpr
      (PathConnectedSpace.joined _ _)
    rw [hF, hF, ← hφ δ, hb, ← hφ γ, show φ γ = 1 from hγ]
    congr 2
    refine Subtype.ext ?_
    have h1 : a 1 (a 1 e₀) = a 1 e₀ := by rw [← ham, mul_one]
    obtain ⟨g, hg⟩ := htrans (a 1 e₀) e₀ (hap 1 e₀)
    have : a 1 (e₀ : P) = e₀ := by
      have h2 : a g (a 1 e₀) = a g e₀ := by rw [← ham, one_mul]
      have h3 : a (1 * g) (e₀ : P) = a 1 (a 1 e₀) := by
        rw [ham, hg, h1]
        exact (by rw [← hg, ← ham, ← ham, one_mul, mul_one] :
          (e₀ : P) = a 1 e₀)
      rw [ham, hg, h1] at h3
      exact h3.symm
    exact this

/-- Every finite quotient of the fundamental group is seen by a connected finite covering. -/
theorem exists_covering_of_hom [PathConnectedSpace M] [StronglyLocallyContractibleSpace M]
    (x : M) {Q : Type} [Group Q] [Finite Q] (f : FundamentalGroup M x →* Q) (hf : Surjective f) :
    ∃ (E : Type) (_ : TopologicalSpace E) (q : E → M) (hq : FinCovering q), ConnectedSpace E ∧
      ∀ γ : FundamentalGroup M x, (∀ u : Pfiber q x, hq.covering.monodromy γ u = u) → f γ = 1 := by
  let ρ : FundamentalGroup M x →* Equiv.Perm Q := (MulAction.toPermHom Q Q).comp f
  let T := PathAction.ofLoops ρ
  obtain ⟨E, _, q, hq, ⟨i⟩⟩ := T.exists_finCovering
  refine ⟨E, inferInstance, q, hq, ?_, fun γ hγ ↦ ?_⟩
  · refine (Covering.connected_iff hq.covering).mpr
      ⟨⟨x, ⟨i.e x 1⟩⟩, fun y z b c ↦ ?_⟩
    have key (y : M) (b : Pfiber q y) :
        ∃ γ, hq.covering.monodromy γ (i.e x 1) = b := by
      let r : Path.Homotopic.Quotient x y := ProPath.route (PathConnectedSpace.joined x y)
      obtain ⟨δ, hδ⟩ := hf (T.act r.symm ((i.e y).symm b))
      refine ⟨Path.Homotopic.Quotient.trans δ r, ?_⟩
      refine ((i.commutes _ _).trans ?_)
      rw [T.act_trans, show T.act δ 1 = T.act r.symm ((i.e y).symm b) from by
        rw [PathAction.ofLoops_loop, ← hδ]; exact mul_one _]
      simp
    obtain ⟨γ, rfl⟩ := key y b
    obtain ⟨δ, rfl⟩ := key z c
    refine ⟨γ.symm.trans δ, ?_⟩
    change (Covering.action hq.covering).act _ ((Covering.action hq.covering).act _ _) =
      (Covering.action hq.covering).act _ _
    rw [PathAction.act_trans, PathAction.act_symm]
    exact congrArg _ (Equiv.symm_apply_apply ((Covering.action hq.covering).act γ) _)
  · have h1 := (i.commutes γ 1).symm.trans (hγ (i.e x 1))
    have h2 : T.act γ 1 = 1 := (i.e x).injective h1
    rw [PathAction.ofLoops_loop] at h2
    exact (mul_one _).symm.trans h2

end SectionConjecture.Standard.GeometricPi1

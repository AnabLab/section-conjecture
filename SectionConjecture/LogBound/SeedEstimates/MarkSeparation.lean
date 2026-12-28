import SectionConjecture.LogBound.SeedEstimates.OccupiedReturns

/-!
# Occupied marks from the observed desk coordinates

Agreement on the presentation determines the projection of a mark.
For a fixed pair of paths we can also recover the mark from a common
start. When issuing the grid, choose the measured mark itself over
the observed point and keep each slot's source and embedding.
-/

set_option autoImplicit false
noncomputable section
namespace SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

open OAI.AlgebraicGeometry.ZilberPink Availability
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open MarkedWires Filter

variable {H : Hall} {ι : Type} {π : MvPolynomial ι ℚ →+* H.A}

/-- The desk observations determine the evaluation homomorphism. -/
theorem eval_eq_of_observations (onto : Function.Surjective π) {x y : H.Mark}
    (obs : ∀ j, H.eval x (π (MvPolynomial.X j)) = H.eval y (π (MvPolynomial.X j))) :
    H.eval x = H.eval y := by
  have eq : (H.eval x).comp π = (H.eval y).comp π := by
    apply MvPolynomial.ringHom_ext' (Subsingleton.elim _ _)
    exact obs
  refine RingHom.ext fun a => ?_
  obtain ⟨q, rfl⟩ := onto a
  exact DFunLike.congr_fun eq q

/-- Choose a neighbourhood before issuing the slots. For two short
continuations from the same mark it suffices to compare observations
at the two selected times. Their projected paths may differ. -/
theorem mark_separation_near (onto : Function.Surjective π) (o : H.Mark) :
    ∃ V : Set H.Pt, IsOpen V ∧ H.loc o ∈ V ∧
      ∀ {T : Type} [TopologicalSpace T] [PreconnectedSpace T] (m n : C(T, H.Mark))
        (a b : T), m a = o → n b = o →
        (∀ u, H.loc (m u) ∈ V) → (∀ u, H.loc (n u) ∈ V) →
        ∀ s t, (∀ j, H.eval (m s) (π (MvPolynomial.X j)) =
          H.eval (n t) (π (MvPolynomial.X j))) → m s = n t := by
  obtain ⟨e, ho, he⟩ := H.covering.isLocalHomeomorph o
  refine ⟨e.target, e.open_target, by rw [he]; exact e.map_source ho, ?_⟩
  intro T _ _ m n a b hm hn im inn s t obs
  have lift (g : C(T, H.Mark)) (u : T) (start : g u = o)
      (inside : ∀ z, H.loc (g z) ∈ e.target) (z : T) : e.symm (H.loc (g z)) = g z := by
    have cs : Continuous (fun v => e.symm (H.loc (g v))) :=
      e.symm.continuousOn.comp_continuous (H.loc.continuous.comp g.continuous) inside
    have back (p : H.Pt) (hp : p ∈ e.target) : H.loc (e.symm p) = p := by
      rw [he]
      exact e.right_inv hp
    have base : e.symm (H.loc (g u)) = g u := by rw [start, he]; exact e.left_inv ho
    exact congrFun (H.covering.eq_of_comp_eq cs g.continuous
      (funext fun v => back _ (inside v)) u base) z
  have eq : H.loc (m s) = H.loc (n t) :=
    Sol.ext fun r => DFunLike.congr_fun (eval_eq_of_observations (H := H) onto obs) r
  exact (lift m a hm im s).symm.trans ((congrArg e.symm eq).trans (lift n b hn inn t))

variable {Λ : ℕ → Type} {B : Type} {A : Bool → ∀ i, Λ i → Type} {R : Bool → B → ℕ → Type}

set_option maxHeartbeats 400000 in
/-- Install both measured midpoints on the occupied slots of a single
grid. The hypotheses only compare the observed generators. The new
grid has the same sources, embeddings and evaluations at the selected
slots, and agrees with the old grid at all other slots. -/
theorem occupied_grid_of_observations (onto : Function.Surjective π)
    {U : Filter ℕ} (retained : Set ℕ) (good : ∀ i, Set (Λ i)) (band : ℕ → Region)
    (pick : ∀ e a i, Λ i → R e a (band i).len)
    (other : ∀ e i l, A e i l → ∀ a (K : Region), R e a K.len → EmbeddingReturn H)
    (read : Bool → ∀ i, Λ i → H.A → ℂ)
    (measured : ∀ i, Λ i → (Bool → EmbeddingReturn H) → Prop)
    (available : ∀ᶠ i in U, i ∈ retained → ∀ l ∈ good i,
      ∃ ρ, measured i l ρ ∧ ∀ e z, H.eval (ρ e).y z = read e i l z)
    (observed : ∀ᶠ i in U, i ∈ retained → ∀ l ∈ good i, ∀ e ν a j,
      H.eval (other e i l ν a (band i) (pick e a i l)).y (π (MvPolynomial.X j)) =
        read e i l (π (MvPolynomial.X j))) :
    ∃ w : ∀ e i l, A e i l → ∀ a (K : Region), R e a K.len → EmbeddingReturn H,
      (∀ e i l ν a,
        let p := w e i l ν a (band i) (pick e a i l)
        let q := other e i l ν a (band i) (pick e a i l)
        p.x = q.x ∧ p.φ = q.φ ∧ H.eval p.y = H.eval q.y ∧
        (∀ K, K ≠ band i → w e i l ν a K = other e i l ν a K) ∧
        ∀ j, j ≠ pick e a i l → w e i l ν a (band i) j = other e i l ν a (band i) j) ∧
      ∀ᶠ i in U, i ∈ retained → ∀ l ∈ good i,
        ∃ ρ, measured i l ρ ∧ ∀ e ν a, (w e i l ν a (band i) (pick e a i l)).y = (ρ e).y := by
  classical
  let old := fun e i l ν a => other e i l ν a (band i) (pick e a i l)
  let fits := fun i l (ρ : Bool → EmbeddingReturn H) =>
    measured i l ρ ∧ ∀ e ν a, H.eval (old e i l ν a).y = H.eval (ρ e).y
  have select (i : ℕ) (l : Λ i) : ∃ ρ, (∃ r, fits i l r) → fits i l ρ := by
    by_cases h : ∃ r, fits i l r
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨fun _ => ⟨H.zero, H.zero, RingHom.id _, rfl⟩, fun h' => (h h').elim⟩
  choose ρ chosen using select
  have install (e : Bool) (i : ℕ) (l : Λ i) :
      ∃ v : A e i l → ∀ a (K : Region), R e a K.len → EmbeddingReturn H,
        (∀ ν a,
          let p := v ν a (band i) (pick e a i l)
          let q := old e i l ν a
          p.x = q.x ∧ p.φ = q.φ ∧ H.eval p.y = H.eval q.y ∧
          (∀ K, K ≠ band i → v ν a K = other e i l ν a K) ∧
          ∀ j, j ≠ pick e a i l → v ν a (band i) j = other e i l ν a (band i) j) ∧
        ((∃ r, fits i l r) → ∀ ν a, (v ν a (band i) (pick e a i l)).y = (ρ i l e).y) := by
    by_cases h : ∃ r, fits i l r
    · have eq := (chosen i l h).2 e
      obtain ⟨v, hit, keep, away, rest⟩ := occupied_returns (ρ i l e) (band i)
        (fun a => pick e a i l) (other e i l) (fun ν a => (old e i l ν a).x)
        (fun ν a => (old e i l ν a).φ) (fun ν a => (old e i l ν a).via.trans (eq ν a))
      refine ⟨v, ?_, fun _ => hit⟩
      intro ν a p q
      exact ⟨(keep ν a).1, (keep ν a).2.1, (congrArg H.eval (hit ν a)).trans (eq ν a).symm,
        away ν a, rest ν a⟩
    · exact ⟨other e i l, fun _ _ => ⟨rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩,
        fun h' => (h h').elim⟩
  choose w hw using install
  refine ⟨w, fun e i l => (hw e i l).1, ?_⟩
  filter_upwards [available, observed] with i row obs hi l hl
  obtain ⟨r, hr, readings⟩ := row hi l hl
  have h : ∃ r, fits i l r := by
    refine ⟨r, hr, fun e ν a => eval_eq_of_observations (H := H) onto ?_⟩
    exact fun j => (obs hi l hl e ν a j).trans (readings e _).symm
  exact ⟨ρ i l, (chosen i l h).1, fun e => (hw e i l).2 h⟩

end SectionConjecture.LogBound.SeedEstimates.CircleSeed.GeometricTree.Ordinary

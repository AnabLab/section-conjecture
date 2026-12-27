import SectionConjecture.LogBound.TraceCharts.SheetContinuation

/-!
# Selecting the sheet locally

Part (I4b) of #2120 (comments 8093571961 and 8093799415), following oai-miner's sketch: "in a
small connected chart the same branch works by continuity and separation; on overlaps the
continuations agree by uniqueness". Two facts about the sheets `S : DiskSheets A c ρ p`:
* `eventually_eq_b` (**separation**): a family of points `q t` above `p (π t)`, continuous at
  `t₀` and equal to the sheet `S.b i` at `π t₀`, stays on that sheet near `t₀`. Finitely many
  elements of `A` separate the sheets at `π t₀`, and these separations persist nearby.
* `eqOn_of_subset` (**restriction**): over a smaller polydisk inside `ball c ρ`, the sheet
  through a point of `S.b i` is `S.b i`. So continued sheets over moving polydisks agree on
  overlaps.
* `eqOn_slice`: the same along a continuous map into the polydisk, for instance the inclusion
  of a slice: the sheets of a polydisk in `(z, w)` restricted to `z = z₁` are the sheets of
  that slice.
* `eventually_eqOn_through`: separation and restriction together. Continued sheets over
  moving polydisks, through a continuous family of central points, are near each parameter one
  sheet of a fixed polydisk; in particular they are holomorphic in the parameter as well.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.TraceCharts

noncomputable section

open Metric Filter Topology

variable {σ : Type} [Fintype σ] {R : Type} [CommRing R] {A : Type} [CommRing A] [Algebra R A]
  {c : σ → ℂ} {ρ : ℝ} {p : (σ → ℂ) → R →+* ℂ}

namespace DiskSheets

variable (S : DiskSheets A c ρ p)

/-- The sheets are continuous on the polydisk. -/
theorem continuousAt_b (i : Fin (Module.finrank R A)) {z : σ → ℂ} (hz : z ∈ ball c ρ) (a : A) :
    ContinuousAt (fun y => S.b i y a) z :=
  (S.holo i a z hz).continuousAt

/-- **Separation.** A family of points above the base point, continuous at `t₀` and on the sheet
`S.b i` at `t₀`, stays on that sheet near `t₀`. -/
theorem eventually_eq_b {T : Type} [TopologicalSpace T] {t₀ : T} {π : T → σ → ℂ}
    (hπ : ContinuousAt π t₀) (hπ₀ : π t₀ ∈ ball c ρ) {q : T → A →+* ℂ}
    (hq : ∀ a, ContinuousAt (fun t => q t a) t₀)
    (habove : ∀ᶠ t in 𝓝 t₀, ∀ x, q t (algebraMap R A x) = p (π t) x)
    {i : Fin (Module.finrank R A)} (hi : q t₀ = S.b i (π t₀)) :
    ∀ᶠ t in 𝓝 t₀, q t = S.b i (π t) := by
  -- an element separating the sheet `i` from the sheet `j` at `π t₀`
  have hsep (j : Fin (Module.finrank R A)) (hj : j ≠ i) :
      ∃ a, S.b j (π t₀) a ≠ S.b i (π t₀) a := by
    by_contra h
    exact hj ((S.list _ hπ₀).injOn (Set.mem_univ _) (Set.mem_univ _)
      (RingHom.ext fun a => not_not.mp fun hne => h ⟨a, hne⟩))
  choose a ha using hsep
  have hin : ∀ᶠ t in 𝓝 t₀, π t ∈ ball c ρ := hπ.eventually (isOpen_ball.mem_nhds hπ₀)
  have hne (j : Fin (Module.finrank R A)) (hj : j ≠ i) :
      ∀ᶠ t in 𝓝 t₀, q t (a j hj) ≠ S.b j (π t) (a j hj) := by
    have h₁ : ContinuousAt (fun t => q t (a j hj) - S.b j (π t) (a j hj)) t₀ :=
      (hq _).sub ((S.continuousAt_b j hπ₀ _).comp hπ)
    have h₀ : q t₀ (a j hj) - S.b j (π t₀) (a j hj) ≠ 0 := by
      rw [hi, sub_ne_zero]
      exact (ha j hj).symm
    filter_upwards [h₁.eventually_ne h₀] with t ht
    exact sub_ne_zero.mp ht
  have hall : ∀ᶠ t in 𝓝 t₀, ∀ j (hj : j ≠ i), q t (a j hj) ≠ S.b j (π t) (a j hj) := by
    refine eventually_all.mpr fun j => ?_
    by_cases hj : j = i
    · exact Eventually.of_forall fun t h => absurd hj h
    · exact (hne j hj).mono fun t ht _ => ht
  filter_upwards [hin, habove, hall] with t ht hab hj
  obtain ⟨k, -, hk⟩ := (S.list _ ht).surjOn hab
  by_cases hki : k = i
  · subst hki
    exact hk.symm
  · exact absurd (congrArg (fun f : A →+* ℂ => f (a k hki)) hk).symm (hj k hki)

/-- **Restriction.** Over a polydisk inside `ball c ρ`, the sheet through a point of `S.b i`
is `S.b i`. -/
theorem eqOn_of_subset {c' : σ → ℂ} {ρ' : ℝ} (S' : DiskSheets A c' ρ' p) (hρ' : 0 < ρ')
    (hsub : ball c' ρ' ⊆ ball c ρ) (i : Fin (Module.finrank R A)) :
    Set.EqOn (S'.b (S'.through hρ' (S.b i c') fun x => S.above i (hsub (mem_ball_self hρ')) x))
      (S.b i) (ball c' ρ') := by
  have h := S'.eqOn_of_centre hρ' (S.b i)
    (fun a => ((S.holo i a).continuousOn).mono hsub) (fun z hz x => S.above i (hsub hz) x)
    (S'.b_through hρ' (S.b i c') fun x => S.above i (hsub (mem_ball_self hρ')) x).symm
  exact fun z hz => (h hz).symm

/-- **Restriction to a slice.** Let `S'` be sheets over a polydisk `ball c' ρ'` in other
coordinates, mapped into `ball c ρ` by a continuous `emb` along which the base points agree.
Then the sheet of `S'` through a point of `S.b i` is `S.b i ∘ emb`. For example `emb` puts a
fixed value in some of the coordinates: the sheets of a polydisk in `(z, w)`, restricted to the
slice `z = z₁`, are the sheets of that slice. -/
theorem eqOn_slice {κ : Type} [Fintype κ] {c' : κ → ℂ} {ρ' : ℝ} {p' : (κ → ℂ) → R →+* ℂ}
    (S' : DiskSheets A c' ρ' p') (hρ' : 0 < ρ') {emb : (κ → ℂ) → σ → ℂ}
    (hemb : ContinuousOn emb (ball c' ρ')) (hmaps : Set.MapsTo emb (ball c' ρ') (ball c ρ))
    (hp : ∀ w ∈ ball c' ρ', p (emb w) = p' w) (i : Fin (Module.finrank R A))
    (hδ : ∀ x, S.b i (emb c') (algebraMap R A x) = p' c' x) :
    Set.EqOn (S'.b (S'.through hρ' (S.b i (emb c')) hδ)) (fun w => S.b i (emb w))
      (ball c' ρ') := by
  have h := S'.eqOn_of_centre hρ' (fun w => S.b i (emb w))
    (fun a => ((S.holo i a).continuousOn).comp hemb hmaps)
    (fun w hw x => by rw [S.above i (hmaps hw), hp w hw])
    (S'.b_through hρ' _ hδ).symm
  exact fun w hw => (h hw).symm

/-- **Continued sheets over moving polydisks are locally one sheet.** Let `S' t` be sheets
over polydisks `ball (π t) ρ'` that lie in `ball c ρ` near `t₀`, and let `q t` be central points
above `p (π t)`, continuous at `t₀`, on the sheet `S.b i` at `t₀`. Then near `t₀` the sheet of
`S' t` through `q t` is `S.b i` on the whole of `ball (π t) ρ'`. -/
theorem eventually_eqOn_through {T : Type} [TopologicalSpace T] {t₀ : T} {π : T → σ → ℂ}
    (hπ : ContinuousAt π t₀) (hπ₀ : π t₀ ∈ ball c ρ) {ρ' : ℝ} (hρ' : 0 < ρ')
    (S' : ∀ t, DiskSheets A (π t) ρ' p) (hsub : ∀ᶠ t in 𝓝 t₀, ball (π t) ρ' ⊆ ball c ρ)
    {q : T → A →+* ℂ} (hq : ∀ a, ContinuousAt (fun t => q t a) t₀)
    (habove : ∀ t, ∀ x, q t (algebraMap R A x) = p (π t) x)
    {i : Fin (Module.finrank R A)} (hi : q t₀ = S.b i (π t₀)) :
    ∀ᶠ t in 𝓝 t₀, Set.EqOn ((S' t).b ((S' t).through hρ' (q t) (habove t))) (S.b i)
      (ball (π t) ρ') := by
  filter_upwards [S.eventually_eq_b hπ hπ₀ hq (Eventually.of_forall habove) hi, hsub]
    with t ht hs
  have h := (S' t).eqOn_of_centre hρ' (S.b i)
    (fun a => ((S.holo i a).continuousOn).mono hs) (fun z hz x => S.above i (hs hz) x)
    (ht.symm.trans ((S' t).b_through hρ' (q t) (habove t)).symm)
  exact fun z hz => (h hz).symm

end DiskSheets

end

end SectionConjecture.LogBound.TraceCharts

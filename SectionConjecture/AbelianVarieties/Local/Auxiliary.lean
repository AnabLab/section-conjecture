import SectionConjecture.AbelianVarieties.Points
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Affine coordinates at a limit of geometric points

We adapt the auxiliary affine space in
OAI.NumberTheory.Transcendence.Geo.An.Proper to a proper normed field.
The source treats the complex analytic topology. Here we need only
evaluation in one affine patch. The auxiliary parameters encode all
functions converging to zero along the given ultrafilter.
-/

open Filter Topology SAV AlgebraicGeometry CategoryTheory PrimeSpectrum

namespace SectionConjecture.AV.Local

noncomputable section

variable {k : Type} [Field k] {L : Type} [NormedField L] [Algebra k L]
  {R : Type} [CommRing R] [Algebra k R] {I : Type} {u : Ultrafilter I}

def support (x : R →ₐ[k] L) : PrimeSpectrum R :=
  ⟨RingHom.ker x, RingHom.ker_isPrime x⟩

theorem spec_support (x : R →ₐ[k] L) :
    (specMap x).left (default : PrimeSpectrum L) = support x := by
  change PrimeSpectrum.comap x.toRingHom (default : PrimeSpectrum L) = _
  have hb : (default : PrimeSpectrum L) = ⟨⊥, inferInstance⟩ := Subsingleton.elim _ _
  rw [hb]
  rfl

/-- Coordinate convergence implies Zariski convergence of supports. -/
theorem support_limit {x : I → R →ₐ[k] L} {a : R →ₐ[k] L}
    (h : ∀ r : R, Tendsto (fun i => x i r) u (𝓝 (a r))) :
    Tendsto (fun i => support (x i)) u (𝓝 (support a)) := by
  apply tendsto_nhds.mpr
  intro s hs ha
  obtain ⟨_, ⟨r, rfl⟩, hr, ht⟩ :=
    isTopologicalBasis_basic_opens.mem_nhds_iff.mp (hs.mem_nhds ha)
  have hn : a r ≠ 0 := (mem_basicOpen _ _).mp hr
  filter_upwards [(h r).eventually (eventually_ne_nhds hn)] with i hi
  exact ht ((mem_basicOpen r (support (x i))).mpr hi)

/-- An affine test family over k. No finiteness of the auxiliary ring
is required. -/
theorem test (k : Type) [Field k] (L : Type) [NormedField L] [Algebra k L]
    (u : Ultrafilter I) :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra k R) (e : I → R →ₐ[k] L) (a : R →ₐ[k] L),
      Tendsto (fun i => support (e i)) u (𝓝 (support a)) ∧
      ∀ v : I → L, Tendsto v u (𝓝 0) → ∃ r : R, a r = 0 ∧ ∀ i, e i r = v i := by
  let J := {v : I → L // Tendsto v u (𝓝 0)}
  let e (i : I) : MvPolynomial J k →ₐ[k] L := MvPolynomial.aeval (fun j => j.val i)
  let a : MvPolynomial J k →ₐ[k] L := MvPolynomial.aeval (fun _ => 0)
  refine ⟨MvPolynomial J k, inferInstance, inferInstance, e, a, support_limit ?_, ?_⟩
  · intro r
    induction r using MvPolynomial.induction_on with
    | C => simp only [e, a, MvPolynomial.aeval_C]; exact tendsto_const_nhds
    | add p q hp hq => simp only [map_add]; exact hp.add hq
    | mul_X p j hp =>
      simp only [map_mul, e, a, MvPolynomial.aeval_X]
      exact hp.mul j.property
  · intro v hv
    exact ⟨MvPolynomial.X ⟨v, hv⟩, by simp [a], fun i => by simp [e]⟩

/-- A function without a limit must leave every compact subset. -/
lemma escapes {v : I → L} (h : ¬∃ b, Tendsto v u (𝓝 b)) :
    Tendsto v u (cocompact L) := by
  change (u.map v : Filter L) ≤ _
  refine hasBasis_cocompact.ge_iff.mpr fun K hK =>
    Ultrafilter.compl_mem_iff_notMem.mpr fun he => ?_
  obtain ⟨b, _, hb⟩ := hK.ultrafilter_le_nhds (u.map v) (le_principal_iff.mpr he)
  exact h ⟨b, hb⟩

variable [ProperSpace L]

/-- If every function tending to zero can be read as an element of
the limiting prime, all affine coordinates converge. Otherwise one
coordinate times its reciprocal would specialize to both 0 and 1. -/
theorem affine_limit (x : I → R →ₐ[k] L) (q : PrimeSpectrum R)
    (hq : Tendsto (fun i => support (x i)) u (𝓝 q))
    (ht : ∀ v : I → L, Tendsto v u (𝓝 0) →
      ∃ r ∈ q.asIdeal, ∀ᶠ i in u, x i r = v i) :
    ∃ a : R →ₐ[k] L, ∀ r, Tendsto (fun i => x i r) u (𝓝 (a r)) := by
  have he (r : R) : ∃ b, Tendsto (fun i => x i r) u (𝓝 b) := by
    by_contra h
    have hv := escapes h
    have hn : ∀ᶠ i in u, x i r ≠ 0 :=
      hv (hasBasis_cocompact.mem_of_mem (isCompact_singleton (x := 0)))
    rw [← Metric.cobounded_eq_cocompact] at hv
    obtain ⟨t, hq', he⟩ := ht _ (tendsto_inv₀_cobounded.comp hv)
    have hp : q ∈ basicOpen (1 - r * t) := by
      apply (mem_basicOpen _ _).mpr
      intro hr
      have hh := q.asIdeal.add_mem hr (q.asIdeal.mul_mem_left r hq')
      rw [sub_add_cancel] at hh
      exact q.asIdeal.one_notMem hh
    obtain ⟨i, hi, hi', hi''⟩ :=
      ((hq.eventually ((basicOpen _).isOpen.mem_nhds hp)).and (hn.and he)).exists
    have hne : x i (1 - r * t) ≠ 0 := (mem_basicOpen _ _).mp hi
    apply hne
    rw [map_sub, map_one, map_mul, hi'']
    exact sub_eq_zero.mpr (mul_inv_cancel₀ hi').symm
  choose a ha using he
  exact ⟨{
    toFun := a
    map_zero' := tendsto_nhds_unique (ha 0) (by simp)
    map_one' := tendsto_nhds_unique (ha 1) (by simp)
    map_add' := fun r s => tendsto_nhds_unique (ha (r + s)) (by
      simp only [map_add]; exact (ha r).add (ha s))
    map_mul' := fun r s => tendsto_nhds_unique (ha (r * s)) (by
      simp only [map_mul]; exact (ha r).mul (ha s))
    commutes' := fun r => tendsto_nhds_unique (ha (algebraMap k R r)) (by simp)
  }, ha⟩

end
end SectionConjecture.AV.Local

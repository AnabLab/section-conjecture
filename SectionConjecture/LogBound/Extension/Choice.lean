import SectionConjecture.LogBound.Extension.Geometric
import SectionConjecture.LogBound.Extension.Multiples

/-!
# Choice of the local data of §§11–12

The universal extension and logarithm on the original group are
chosen before the approximations. Only then do we learn the projector.
On its target we can impose any neighborhood of the origin after
fixing the charts. This includes simultaneous conditions on finitely
many coordinates or on any continuous functions of them.
-/

open SAV Filter Topology

namespace SectionConjecture.LogBound.Counterexample

open AV Vertical Projection.Geometry Coordinates

noncomputable section

variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [Algebra k (PadicAlgCl p)]
  {G : AbVar k} {U : Set G.sch.left} {m : ℕ} {y : G.Point (PadicAlgCl p)}
  {x : Counterexample G U m y}

/-- All choices on the initial variety, prior to §11 approximation. -/
structure Original (x : Counterexample G U m y) where
  V : Universal G (model G).dim
  I : x.Lift V.family

theorem original_exists [CharZero k] [Algebra.IsAlgebraic ℚ k]
    (x : Counterexample G U m y) : Nonempty x.Original := by
  obtain ⟨V⟩ := Universal.exists_for G
  obtain ⟨I⟩ := lift_exists x V.family
  exact ⟨⟨V, I⟩⟩

namespace Original

variable (o : x.Original) (P : Projector G p)

/-- Data determined by the fixed projector, before the large multiple
or the orders of the tests. -/
structure Charts (o : x.Original) (P : Projector G p) where
  φ : Lifted P o.V
  T : OriginChart (target P)
  sectionAtZero : φ.W.family.Normalized T

theorem charts_exist [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k] :
    Nonempty (o.Charts P) := by
  obtain ⟨φ⟩ := SectionConjecture.LogBound.Projection.Geometry.lift_exists P o.V
  obtain ⟨T⟩ := originChart_nonempty (target P)
  obtain ⟨t⟩ := φ.W.family.normalized T
  exact ⟨⟨φ, T, t⟩⟩

namespace Charts

variable {o P} (l : o.Charts P)

/-- A fixed M and its point in (12.1), with logarithm on the fixed
universal extension and the two field inclusions for Lemma 12.2. -/
structure Multiple (l : o.Charts P) where
  M : ℕ
  pos : 0 < M
  q : l.T.R →ₐ[k] PadicAlgCl p
  eq : l.T.toChart.point q = M • l.φ.hom.base _ y
  J : o.I.Projected l.sectionAtZero q

/-- Ambient topological product in which to impose smallness. -/
abbrev Space := (l.T.R → PadicAlgCl p) × (l.T.R → PadicAlgCl p) × (Fin P.a → PadicAlgCl p)

def zero : l.Space := (l.T.atZero (PadicAlgCl p), 0, 0)

def Multiple.tuple {l : o.Charts P} (s : l.Multiple) : l.Space := (s.q, s.J.z, s.J.v)

/-- Fix M after all required local radii, with any fixed divisibility
condition. No uniform convergence on a variable family of charts is
required for this choice. -/
theorem choose (ha : m ≤ P.a) {N : ℕ} (hN : 0 < N) {S : Set l.Space}
    (hS : S ∈ 𝓝 l.zero) : ∃ s : l.Multiple, N ∣ s.M ∧ s.tuple ∈ S := by
  obtain ⟨q, z, v, hq, hz, hv, he⟩ := o.I.multiples l.φ.hom l.sectionAtZero ha
  have ht : Tendsto (fun j => ((q j : l.T.R → PadicAlgCl p), z j, v j)) atTop (𝓝 l.zero) :=
    (tendsto_pi_nhds.mpr hq).prodMk_nhds (hz.prodMk_nhds hv)
  obtain ⟨j, ⟨hj, J, hjz, hjv⟩, hmem, hn⟩ :=
    (he.and ((ht.eventually hS).and (eventually_ge_atTop N))).exists
  refine ⟨⟨j.factorial, Nat.factorial_pos j, q j, hj, J⟩, Nat.dvd_factorial hN hn, ?_⟩
  change ((q j : l.T.R → PadicAlgCl p), J.z, J.v) ∈ S
  rw [hjz, hjv]
  exact hmem

namespace Multiple

variable {l} (s : l.Multiple)

attribute [local instance] completedAlgebra

theorem completed_point :
    down P ((target P).map (completion k p) (l.T.toChart.point s.q)) =
      s.M • P.point (G.map (completion k p) y) := by
  rw [s.eq, map_nsmul, map_nsmul, l.φ.complete]

/-- The local evaluations in (12.5) (`eq:relift`) for any division
inside the chart. In particular the two terms in the correction use
the same section as in (12.1). -/
theorem division {D : ℕ} (hd : 0 < D) (q : l.T.R →ₐ[k] PadicAlgCl p)
    (hq : D • l.T.toChart.point q = l.T.toChart.point s.q) :
    let W := l.φ.W.family
    let t := l.sectionAtZero
    t.Logged (W.map q t.val) (fun r => s.J.z r / D)
      (fun i => (s.J.v i + t.values (D • W.map q t.val - W.map s.q t.val) i) / D) := by
  apply s.J.log.relift hd
  rwa [l.sectionAtZero.at_point, l.sectionAtZero.at_point]

end Multiple

end Charts
end Original
end
end SectionConjecture.LogBound.Counterexample

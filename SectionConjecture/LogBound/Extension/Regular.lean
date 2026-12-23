import SectionConjecture.LogBound.Extension.Sections

/-!
# The vertical cocycle is a rational function

For a normalized section σ, compute σ(x)+σ(y)−σ(x+y) over a
localization of the tensor square of the origin chart. Exactness
over that ring gives regular functions at once. This is why
exactness on field-valued points alone would not suffice.
-/

open SAV AlgebraicGeometry CategoryTheory PrimeSpectrum Topology
open scoped TensorProduct
open Algebra.TensorProduct

namespace SectionConjecture.LogBound.Vertical.Family

open AV AV.Local

noncomputable section

variable {k : Type} [Field k] {G : AbVar k} {n : ℕ} {V : Family G n}
  {O : OriginChart G} {L : Type} [NormedField L] [Algebra k L]

/-- Generic point of the chart, considered as a point over its ring.
The chart need not be shrunk for the individual arguments. -/
def chartPoint (O : OriginChart G) : G.Point O.R := Additive.ofMul O.inclusion

/-- A map taking one prescribed point to the identity factors over
the origin chart on a principal neighborhood of this point. -/
theorem factor {R : Type} [CommRing R] [Algebra k R] (O : OriginChart G)
    (X : G.Point R) (a : R →ₐ[k] L) (ha : G.map a X = 0) :
    ∃ d : R, a d ≠ 0 ∧ ∃ g : O.R →ₐ[k] Localization.Away d,
      G.map g (chartPoint O) = G.map (IsScalarTower.toAlgHom k R (Localization.Away d)) X := by
  let F := Additive.toMul X
  let j := O.inclusion
  have he : specMap a ≫ F = specMap (O.atZero L) ≫ j :=
    congrArg Additive.toMul (ha.trans (O.point_atZero (L := L)).symm)
  have hm : F.left (support a) ∈ Set.range j.left := by
    rw [← spec_support]
    exact ⟨_, congrArg (fun f : spec k L ⟶ G.sch => f.left (default : PrimeSpectrum L)) he.symm⟩
  have ho : F.left ⁻¹' Set.range j.left ∈ 𝓝 (support a) :=
    ((IsOpenImmersion.isOpen_range j.left).preimage F.left.continuous).mem_nhds hm
  obtain ⟨_, ⟨d, rfl⟩, hd, hsub⟩ := isTopologicalBasis_basic_opens.mem_nhds_iff.mp ho
  let i := IsScalarTower.toAlgHom k R (Localization.Away d)
  obtain ⟨g, hg⟩ := SAV.lift_spec_patch j (specMap i ≫ F) (by
    rintro _ ⟨z, rfl⟩
    apply hsub
    change PrimeSpectrum.comap (algebraMap R (Localization.Away d)) z ∈
      (basicOpen d : Set (PrimeSpectrum R))
    rw [← localization_away_comap_range (Localization.Away d) d]
    exact Set.mem_range_self _)
  exact ⟨d, (mem_basicOpen _ _).mp hd, g, congrArg Additive.ofMul hg⟩

/-- Addition of the two arguments factors through the chart on a
principal open containing (0,0). This is the ring-level version
of `Local.addition_exists`, prior to evaluating in a field. -/
theorem principal (O : OriginChart G) (L : Type) [NormedField L] [Algebra k L] :
    ∃ d : O.R ⊗[k] O.R, pair (O.atZero L) (O.atZero L) d ≠ 0 ∧
      ∃ g : O.R →ₐ[k] Localization.Away d,
        let i := IsScalarTower.toAlgHom k (O.R ⊗[k] O.R) (Localization.Away d)
        G.map g (chartPoint O) =
          G.map (i.comp includeLeft) (chartPoint O) + G.map (i.comp includeRight) (chartPoint O) := by
  let R := O.R ⊗[k] O.R
  let a := pair (O.atZero L) (O.atZero L)
  let X : G.Point R := Additive.ofMul (addition O)
  have hx : G.map a X = 0 := by
    change Additive.ofMul (specMap a ≫ addition O) = _
    unfold a
    rw [addition_at, O.point_atZero, zero_add]
    rfl
  obtain ⟨d, hd, g, hg⟩ := factor O X a hx
  let i := IsScalarTower.toAlgHom k R (Localization.Away d)
  refine ⟨d, hd, g, ?_⟩
  change G.map g (chartPoint O) = G.map (i.comp includeLeft) (chartPoint O) +
    G.map (i.comp includeRight) (chartPoint O)
  rw [G.map_comp, G.map_comp, ← map_add]
  exact hg

variable (s : V.Normalized O)

/-- The cocycle, as a tuple of functions on a single open. -/
structure Law (s : V.Normalized O) (L : Type) [NormedField L] [Algebra k L] where
  den : O.R ⊗[k] O.R
  nonzero : pair (O.atZero L) (O.atZero L) den ≠ 0
  sum : O.R →ₐ[k] Localization.Away den
  values : Fin n → Localization.Away den
  equation :
    let i := IsScalarTower.toAlgHom k (O.R ⊗[k] O.R) (Localization.Away den)
    V.ι _ values =
      V.map (i.comp includeLeft) s.val + V.map (i.comp includeRight) s.val - V.map sum s.val

theorem law (L : Type) [NormedField L] [Algebra k L] : Nonempty (Law s L) := by
  obtain ⟨d, hd, g, hg⟩ := principal O L
  let i := IsScalarTower.toAlgHom k (O.R ⊗[k] O.R) (Localization.Away d)
  let X := V.map (i.comp includeLeft) s.val + V.map (i.comp includeRight) s.val - V.map g s.val
  have he : V.π _ X = 0 := by
    unfold X
    rw [map_sub, map_add, V.project, V.project, V.project, s.proj]
    exact sub_eq_zero.mpr hg.symm
  obtain ⟨v, hv⟩ := (V.kernel X).mp he
  exact ⟨⟨d, hd, g, v, hv⟩⟩

namespace Law

variable {s}

variable (q : Law s L)

theorem evaluate (x y : O.R →ₐ[k] L) (h : pair x y q.den ≠ 0) :
    let e := away (pair x y) q.den h
    V.ι L (e ∘ q.values) =
      V.map x s.val + V.map y s.val - V.map (e.comp q.sum) s.val := by
  let e := away (pair x y) q.den h
  let i := IsScalarTower.toAlgHom k (O.R ⊗[k] O.R) (Localization.Away q.den)
  have hi : e.comp i = pair x y := AlgHom.ext fun t => away_apply _ _ h t
  have he := congrArg (V.map e) q.equation
  change V.map e (V.ι _ q.values) = V.map e (V.map (i.comp includeLeft) s.val +
    V.map (i.comp includeRight) s.val - V.map q.sum s.val) at he
  rw [V.vector, map_sub, map_add, V.comp, V.comp, V.comp,
    ← AlgHom.comp_assoc, ← AlgHom.comp_assoc e i, hi, pair_left, pair_right] at he
  exact he

/-- The value of the universal cocycle is the actual additive defect
of the coordinates on *every* pair of lifts. -/
theorem defect (P Q : V.B L) (x y : O.R →ₐ[k] L)
    (hx : O.toChart.point x = V.π L P) (hy : O.toChart.point y = V.π L Q)
    (h : pair x y q.den ≠ 0) :
    away (pair x y) q.den h ∘ q.values = s.values (P + Q) - s.values P - s.values Q := by
  let e := away (pair x y) q.den h
  have he : V.ι L (e ∘ q.values) =
      V.map x s.val + V.map y s.val - V.map (e.comp q.sum) s.val := q.evaluate x y h
  have hz : O.toChart.point (e.comp q.sum) = V.π L (P + Q) := by
    have hp := congrArg (V.π L) he
    rw [V.project_vector, map_sub, map_add, s.at_point, s.at_point, s.at_point, hx, hy] at hp
    rw [map_add]
    exact (sub_eq_zero.mp hp.symm).symm
  have hv (Z : V.B L) (z : O.R →ₐ[k] L) (hZ : O.toChart.point z = V.π L Z) :
      V.ι L (s.values Z) = Z - V.map z s.val :=
    eq_sub_iff_add_eq.mpr ((add_comm _ _).trans (s.decompose Z z hZ))
  apply V.injective L
  change V.ι L (e ∘ q.values) = _
  rw [he, map_sub, map_sub, hv _ _ hz, hv _ _ hx, hv _ _ hy]
  abel

/-- Each of the n vertical coordinates meets the hypotheses of the
logarithm construction. Keep a factor of the original denominator
even for a regular function with denominator exponent zero. -/
theorem regular (q : Law s L) (i : Fin n) :
    Nonempty (Coordinate O (V.π L) (fun P => s.values P i)) := by
  obtain ⟨a, b, hb⟩ := IsLocalization.Away.surj q.den (q.values i)
  refine ⟨⟨congrFun (s.values_zero L) i, b * q.den, q.den ^ (a + 1),
    by rw [map_pow]; exact pow_ne_zero _ q.nonzero, ?_⟩⟩
  intro P Q x y hx hy hn
  have hd : pair x y q.den ≠ 0 := by
    intro h
    apply hn
    rw [map_pow, h, zero_pow (Nat.succ_ne_zero a)]
  have hval := congrArg (away (pair x y) q.den hd) hb
  rw [map_mul, map_pow, away_apply, away_apply] at hval
  have he := congrFun (q.defect P Q x y hx hy hd) i
  simp only [Function.comp_apply, Pi.sub_apply] at he
  rw [map_mul, map_pow, ← he, ← hval, pow_succ]
  ring

end Law
end
end SectionConjecture.LogBound.Vertical.Family

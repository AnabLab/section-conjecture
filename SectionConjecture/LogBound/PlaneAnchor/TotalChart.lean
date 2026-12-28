import OAI.NumberTheory.Transcendence.Geo.An.CP
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-!
# The affine charts of a projective pencil

Part of #2920, Prefix II. The consumer builds both charts of `Smoothing.Exterior.PlaneCover` on
the actual projective pencil, with `(i, j) = (1, 2)` or `(2, 1)`.

* `total_chart`: on a family `D` of projective plane loci over `B`, the affine chart where the
  coordinate `i` does not vanish, read as `(b, x_j / x_i, x_0 / x_i)`, is an open partial
  homeomorphism onto the affine equation `F = 0` over `U`. Its inverse is `CP.proj` of the
  coordinate vector `a`, whose `i`-coordinate is one.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.PlaneEquation

open AlgebraicGeometry PSpace Set
open OAI.NumberTheory.Transcendence.Analytic

/-- Read a chosen affine chart on a family of projective plane loci.
The base coordinate comes first, the ordinate is always index zero. -/
theorem total_chart {B : Type} [TopologicalSpace B] (U : Set B) (ho : IsOpen U)
    (D : Set (B × CP (Fin 3))) (F : B × ℂ × ℂ → ℂ)
    (i j : Fin 3) (hi : i ≠ 0) (hj : j ≠ 0) (hn : i ≠ j)
    (a : ℂ × ℂ → Fin 3 → ℂ) (ha : ∀ z, a z i = 1 ∧ a z j = z.1 ∧ a z 0 = z.2)
    (eq : ∀ b z, (b, CP.proj (a z)) ∈ D ↔ b ∈ U ∧ F (b, z) = 0)
    (ne : ∃ b ∈ U, ∃ z, F (b, z) = 0) :
    ∃ e : OpenPartialHomeomorph (↥D) {z // F z = 0},
      e.source = {x | InChart x.val.2 i} ∧
      e.target = {z | z.val.1 ∈ U} ∧
      ∀ x ∈ e.source, (e x).val =
        (x.val.1, normVec i x.val.2 j, normVec i x.val.2 0) := by
  classical
  -- The indices `i`, `j` and `0` exhaust `Fin 3`.
  have cover : ∀ k : Fin 3, k = i ∨ k = j ∨ k = 0 := by
    have key : ∀ i j k : Fin 3, i ≠ 0 → j ≠ 0 → i ≠ j → k = i ∨ k = j ∨ k = 0 := by decide
    exact fun k => key i j k hi hj hn
  -- `a w` represents its projection, which lies in the chart `i` with ratios `a w`.
  have hne (w : ℂ × ℂ) : a w ≠ 0 := fun h => by
    have h₁ := (ha w).1
    rw [h, Pi.zero_apply] at h₁
    exact zero_ne_one h₁
  have rep (w : ℂ × ℂ) : Rep (CP.proj (a w)) (a w) := CP.rep_proj (hne w)
  have chart (w : ℂ × ℂ) : InChart (CP.proj (a w)) i :=
    (rep w).inChart_iff.mpr (by rw [(ha w).1]; exact isUnit_one)
  have norm_proj (w : ℂ × ℂ) (k : Fin 3) : normVec i (CP.proj (a w)) k = a w k := by
    have h := (rep w).mul_normVec (chart w) k
    rwa [(ha w).1, one_mul] at h
  -- On the chart, the normalized vector is `a` of its two ratios.
  have proj_norm (p : CP (Fin 3)) (hp : InChart p i) :
      CP.proj (a (normVec i p j, normVec i p 0)) = p := by
    have h : a (normVec i p j, normVec i p 0) = normVec i p := by
      funext k
      obtain ⟨h₁, h₂, h₃⟩ := ha (normVec i p j, normVec i p 0)
      rcases cover k with hk | hk | hk <;> rw [hk]
      · rw [h₁, hp.normVec_self]
      · exact h₂
      · exact h₃
    rw [h]
    exact CP.proj_of_rep hp.rep
  -- The point criterion `eq`, in both directions.
  have fwd (x : ↥D) (hx : InChart x.val.2 i) :
      x.val.1 ∈ U ∧ F (x.val.1, normVec i x.val.2 j, normVec i x.val.2 0) = 0 :=
    (eq _ _).mp (by rw [proj_norm _ hx]; exact x.2)
  have bwd (z : {z : B × ℂ × ℂ // F z = 0}) (hz : z.val.1 ∈ U) :
      (z.val.1, CP.proj (a z.val.2)) ∈ D :=
    (eq _ _).mpr ⟨hz, z.2⟩
  -- The two maps, with default values from `ne` off the source and the target.
  obtain ⟨b₀, hb₀, z₀, hz₀⟩ := ne
  obtain ⟨f, hf⟩ : ∃ f : ↥D → {z : B × ℂ × ℂ // F z = 0},
      ∀ (x : ↥D) (hx : InChart x.val.2 i),
      f x = ⟨(x.val.1, normVec i x.val.2 j, normVec i x.val.2 0), (fwd x hx).2⟩ :=
    ⟨fun x => if hx : InChart x.val.2 i then
      ⟨(x.val.1, normVec i x.val.2 j, normVec i x.val.2 0), (fwd x hx).2⟩ else ⟨(b₀, z₀), hz₀⟩,
      fun _ hx => dite_eq_left hx⟩
  obtain ⟨g, hg⟩ : ∃ g : {z : B × ℂ × ℂ // F z = 0} → ↥D,
      ∀ (z : {z : B × ℂ × ℂ // F z = 0}) (hz : z.val.1 ∈ U),
      g z = ⟨(z.val.1, CP.proj (a z.val.2)), bwd z hz⟩ :=
    ⟨fun z => if hz : z.val.1 ∈ U then ⟨(z.val.1, CP.proj (a z.val.2)), bwd z hz⟩
      else ⟨(b₀, CP.proj (a z₀)), (eq _ _).mpr ⟨hb₀, hz₀⟩⟩, fun _ hz => dite_eq_left hz⟩
  -- Continuity of the two formulas.
  have src : Continuous fun x : ↥D => x.val.2 := continuous_snd.comp continuous_subtype_val
  have a_cont : Continuous a := by
    refine continuous_pi fun k => ?_
    rcases cover k with hk | hk | hk <;> rw [hk]
    · exact continuous_const.congr fun w => (ha w).1.symm
    · exact continuous_fst.congr fun w => (ha w).2.1.symm
    · exact continuous_snd.congr fun w => (ha w).2.2.symm
  have f_cont : ContinuousOn
      (fun x : ↥D => (x.val.1, normVec i x.val.2 j, normVec i x.val.2 0))
      {x | InChart x.val.2 i} := fun x hx => by
    have h : ContinuousAt (fun x : ↥D => normVec i x.val.2) x :=
      ContinuousAt.comp (f := fun x : ↥D => x.val.2)
        (CP.regAt_normVec (k := .hol) hx).continuousAt src.continuousAt
    exact ((continuous_fst.comp continuous_subtype_val).continuousAt.prodMk
      (((continuous_apply j).continuousAt.comp h).prodMk
        ((continuous_apply 0).continuousAt.comp h))).continuousWithinAt
  have g_cont : ContinuousOn
      (fun z : {z : B × ℂ × ℂ // F z = 0} => (z.val.1, CP.proj (a z.val.2)))
      {z | z.val.1 ∈ U} := fun z _ => by
    have h : ContinuousAt (fun z : {z : B × ℂ × ℂ // F z = 0} => CP.proj (a z.val.2)) z :=
      ContinuousAt.comp (f := fun z : {z : B × ℂ × ℂ // F z = 0} => a z.val.2)
        (CP.regAt_proj (k := .hol) (hne z.val.2)).continuousAt
        (a_cont.comp (continuous_snd.comp continuous_subtype_val)).continuousAt
    exact ((continuous_fst.comp continuous_subtype_val).continuousAt.prodMk h).continuousWithinAt
  refine ⟨{
    toFun := f
    invFun := g
    source := {x | InChart x.val.2 i}
    target := {z | z.val.1 ∈ U}
    map_source' := fun x hx => by
      show (f x).val.1 ∈ U
      rw [hf x hx]
      exact (fwd x hx).1
    map_target' := fun z hz => by
      show InChart (g z).val.2 i
      rw [hg z hz]
      exact chart z.val.2
    left_inv' := fun x hx => by
      show g (f x) = x
      rw [hf x hx,
        hg ⟨(x.val.1, normVec i x.val.2 j, normVec i x.val.2 0), (fwd x hx).2⟩ (fwd x hx).1]
      exact Subtype.ext (Prod.ext rfl (proj_norm _ hx))
    right_inv' := fun z hz => by
      show f (g z) = z
      rw [hg z hz, hf ⟨(z.val.1, CP.proj (a z.val.2)), bwd z hz⟩ (chart z.val.2)]
      exact Subtype.ext (Prod.ext rfl (Prod.ext ((norm_proj z.val.2 j).trans (ha z.val.2).2.1)
        ((norm_proj z.val.2 0).trans (ha z.val.2).2.2)))
    continuousOn_toFun := Topology.IsEmbedding.subtypeVal.continuousOn_iff.mpr
      (f_cont.congr fun x hx => congrArg Subtype.val (hf x hx))
    continuousOn_invFun := Topology.IsEmbedding.subtypeVal.continuousOn_iff.mpr
      (g_cont.congr fun z hz => congrArg Subtype.val (hg z hz))
    open_source := (CP.isOpen_inChart i).preimage src
    open_target := ho.preimage (continuous_fst.comp continuous_subtype_val) },
    rfl, rfl, fun x hx => congrArg Subtype.val (hf x hx)⟩

end SectionConjecture.LogBound.PlaneAnchor.PlaneEquation

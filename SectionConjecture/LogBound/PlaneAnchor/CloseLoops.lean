import OAI.NumberTheory.Transcendence.Geo.Betti.Path
import OAI.NumberTheory.Transcendence.Geo.Betti.SupportAPI

/-!
# Reading rational classes in tubes around parametrized loops

For trperiod, Lemma `lem:gen`, C2.14–16 of #2721, extend a class from the
central curve once. The two projections pull the extension back to equal
classes near the diagonal. Thus loops in a sufficiently small tube have
the same reading even when their base points differ.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing

open Topology
open OAI.NumberTheory.Transcendence Betti
open scoped unitInterval

variable [Tautness] {Y : Type} [TopologicalSpace Y]

private theorem diagonal_agreement (hy : BettiRegular Y) (w : cohom ℚ Y 1) :
    ∃ W : Set (Y × Y), IsOpen W ∧ (∀ y, (y, y) ∈ W) ∧
      pullH ℚ (ContinuousMap.fst.comp (subVal W)) 1 w =
        pullH ℚ (ContinuousMap.snd.comp (subVal W)) 1 w := by
  let b : C(Y, Y × Y) := ⟨fun y => (y, y), continuous_id.prodMk continuous_id⟩
  have hb : IsEmbedding b := isEmbedding_graph continuous_id
  let d : cohom ℚ (Y × Y) 1 := pullH ℚ .fst 1 w - pullH ℚ .snd 1 w
  have hd : pullH ℚ b 1 d = 0 := by
    unfold d
    rw [map_sub, ← pullH_comp_apply, ← pullH_comp_apply]
    exact sub_eq_zero.mpr rfl
  obtain ⟨x, hx⟩ := (exact_πH_pullH ℚ b 1 d).mp hd
  obtain ⟨W, hW, g, a, ha⟩ := lift_fromSub b (hy.prod hy) hy hb x
  have zero : pullH ℚ (subVal W) 1 d = 0 := by
    rw [← hx, ← ha, πH_fromSub, pullH_πH]
  refine ⟨W, hW, fun y => g ⟨y, rfl⟩, ?_⟩
  unfold d at zero
  rw [map_sub, ← pullH_comp_apply, ← pullH_comp_apply] at zero
  exact sub_eq_zero.mp zero

/-- A tube around a loop on which the given class has constant reading. -/
theorem loop_tube (hy : BettiRegular Y) {x : Y} (γ : Path x x) (w : cohom ℚ Y 1) :
    ∃ O : Set (I × Y), IsOpen O ∧ (∀ j, (j, γ j) ∈ O) ∧
      ∀ {y : Y} (δ : Path y y), (∀ j, (j, δ j) ∈ O) → loopValue δ w = loopValue γ w := by
  obtain ⟨W, hW, diag, same⟩ := diagonal_agreement hy w
  let f : I × Y → Y × Y := fun p => (p.2, γ p.1)
  have hf : Continuous f := continuous_snd.prodMk (γ.continuous.comp continuous_fst)
  refine ⟨f ⁻¹' W, hW.preimage hf, fun j => diag (γ j), ?_⟩
  intro y δ hδ
  let pair := δ.prod γ
  have inside : ∀ j, pair j ∈ W := hδ
  have start := inside 0
  rw [pair.source] at start
  let z : W := ⟨(y, x), start⟩
  let q : Path z z :=
    ⟨⟨fun j => ⟨pair j, inside j⟩, pair.continuous.subtype_mk _⟩,
      Subtype.ext pair.source, Subtype.ext pair.target⟩
  have eq := congrArg (loopValue q) same
  rw [pullH_apply, pullH_apply, loopValue_pull, loopValue_pull] at eq
  exact eq

/-- A single extension from an embedded central fibre works for every loop.
The tube may depend on the loop and is open in the full ambient product. -/
theorem extend_loop_tube {Z : Type} [TopologicalSpace Z]
    (hy : BettiRegular Y) (hz : BettiRegular Z) (e : C(Z, Y)) (he : IsEmbedding e)
    (w : cohom ℚ Z 1) :
    ∃ U : Set Y, IsOpen U ∧ ∃ g : Set.range e ⊆ U, ∃ a : cohom ℚ U 1,
      pullH ℚ (toSub e g) 1 a = w ∧
      ∀ {x : Z} (γ : Path x x), ∃ O : Set (I × Y), IsOpen O ∧
        (∀ j, (j, e (γ j)) ∈ O) ∧ (∀ j y, (j, y) ∈ O → y ∈ U) ∧
        ∀ {y : U} (δ : Path y y), (∀ j, (j, (δ j).val) ∈ O) → loopValue δ a = loopValue γ w := by
  obtain ⟨u, hu⟩ := (pullH_bijective ℚ (subRep e _ rfl)
    (isHomeomorph_subRep e _ he rfl) 1).surjective w
  obtain ⟨U, hU, g, a, ha⟩ := Tautness.extend hy (hz.homeomorph he.toHomeomorph) u
  have ext : pullH ℚ (toSub e g) 1 a = w := by
    change pullH ℚ ((subIncl g).comp (subRep e _ rfl)) 1 a = w
    rw [pullH_comp_apply, ha, hu]
  refine ⟨U, hU, g, a, ext, ?_⟩
  intro x γ
  obtain ⟨O, hO, graph, read⟩ := loop_tube (hy.isOpen hU) (γ.map (toSub e g).continuous) a
  let f : I × U → I × Y := Prod.map id Subtype.val
  have hf : IsOpenMap f := IsOpenMap.prodMap .id hU.isOpenMap_subtype_val
  refine ⟨f '' O, hf O hO, fun j => ⟨(j, toSub e g (γ j)), graph j, rfl⟩, ?_, ?_⟩
  · rintro j y ⟨p, _, hp⟩
    have h : p.2.val = y := congrArg Prod.snd hp
    exact h ▸ p.2.property
  · intro y δ hδ
    rw [← ext, pullH_apply, loopValue_pull]
    apply read δ
    intro j
    obtain ⟨p, hp, eq⟩ := hδ j
    have h : p = (j, δ j) :=
      Prod.ext (congrArg (Prod.fst : I × Y → I) eq)
        (Subtype.ext (congrArg (Prod.snd : I × Y → Y) eq))
    exact h ▸ hp

end SectionConjecture.LogBound.PlaneAnchor.Smoothing

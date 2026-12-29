import SectionConjecture.LogBound.PlaneAnchor.SweptFinite

/-!
# Transport of rational classes under a sweep

The two rotations and the single twist in the family of plane curves
have continuous sweeps of loops. The sweep of an entire fibre need
only start at its inclusion. No homeomorphism assumption is needed.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing

open AlgebraicGeometry
open OAI.NumberTheory.Transcendence Betti IteratedPeriods.Etale
open scoped unitInterval

variable {S : Scheme.{0}} (A : SFT S) (h : BettiStiff (Cell.single A))

/-- Read a class before and after transport on the same moving loop. -/
theorem swept_stiff {x y : S.pt ℂ} (γ : Path x y) (w : (Cell.single A).HB x ℚ 1)
    {u : A.pt x} {v : A.pt y} (p : Path u u) (q : Path v v)
    (F : C(I × I, A.X.pt ℂ)) (hf : ∀ t a, A.π.pt (F (t, a)) = γ t)
    (hp : ∀ a, F (0, a) = (p a).val) (hq : ∀ a, F (1, a) = (q a).val)
    (closed : ∀ t, F (t, 1) = F (t, 0)) :
    loopValue p (Cell.singleB x ℚ 1 A w) =
      loopValue q (Cell.singleB y ℚ 1 A (h.tr ℚ 1 (.mk γ) w)) := by
  rw [h.tr_mk]
  obtain ⟨z, rfl, hz⟩ := h.trPath_exists ℚ 1 γ w
  rw [← hz]
  let e : C(I, S.pt ℂ) := (ContinuousMap.id _).comp γ.toContinuousMap
  let G : C(I × I, PeriodRelations.Tame.Total A e) :=
    ⟨fun t => ⟨(F t, t.1), hf t.1 t.2⟩, (F.continuous.prodMk continuous_fst).subtype_mk _⟩
  have hG (t : I) : G (t, 1) = G (t, 0) := Subtype.ext (Prod.ext (closed t) rfl)
  let p' : Path (G (0, 0)) (G (0, 0)) := ⟨⟨fun a => G (0, a), by fun_prop⟩, rfl, hG 0⟩
  let q' : Path (G (1, 0)) (G (1, 0)) := ⟨⟨fun a => G (1, a), by fun_prop⟩, rfl, hG 1⟩
  exact (loopValue_evB A e 0 _ ℚ z p p' fun a => Prod.ext (hp a) rfl).trans
    ((loopValue_swept p' q' G (fun _ => rfl) (fun _ => rfl) hG _).trans
      (loopValue_evB A e 1 _ ℚ z q q' fun a => Prod.ext (hq a) rfl).symm)

/-- The positive transport and pullback by the final map have the
same fixed space, even though the maps go in opposite directions. -/
theorem swept_fixed_iff {x : S.pt ℂ} (γ : Path x x) (T : C(A.pt x, A.pt x))
    (F : C(I × A.pt x, A.X.pt ℂ)) (hf : ∀ t a, A.π.pt (F (t, a)) = γ t)
    (hp : ∀ a, F (0, a) = a.val) (hq : ∀ a, F (1, a) = (T a).val)
    (w : (Cell.single A).HB x ℚ 1) :
    h.tr ℚ 1 (.mk γ) w = w ↔
      (pull ℚ T).H 1 (Cell.singleB x ℚ 1 A w) = Cell.singleB x ℚ 1 A w := by
  have key (v : (Cell.single A).HB x ℚ 1) : Cell.singleB x ℚ 1 A v =
      (pull ℚ T).H 1 (Cell.singleB x ℚ 1 A (h.tr ℚ 1 (.mk γ) v)) := by
    refine loopValue_ext fun a p => ?_
    rw [loopValue_pull T p]
    let G : C(I × I, A.X.pt ℂ) :=
      ⟨fun s => F (s.1, p s.2), F.continuous.comp (continuous_fst.prodMk
        (p.continuous.comp continuous_snd))⟩
    refine swept_stiff A h γ v p (p.map T.continuous) G (fun t s => hf t (p s))
      (fun s => hp (p s)) (fun s => hq (p s)) fun t => ?_
    change F (t, p 1) = F (t, p 0)
    rw [p.source, p.target]
  constructor
  · intro hw
    have hk := key w
    rw [hw] at hk
    exact hk.symm
  · intro hT
    obtain ⟨v, hv⟩ := (h.tr ℚ 1 (.mk γ)).surjective w
    have hvw : v = w := (Cell.singleB x ℚ 1 A).injective (by rw [key v, hv, hT])
    subst hvw
    exact hv

end SectionConjecture.LogBound.PlaneAnchor.Smoothing

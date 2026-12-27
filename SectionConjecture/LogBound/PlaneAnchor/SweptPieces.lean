import SectionConjecture.LogBound.PlaneAnchor.SweptMark

/-!
# Sweeping concatenated paths

C2 step 5. Read the two end paths in the original fibre. To join an
exterior square to a neck square only their common endpoint track
has to agree. All vertices may move.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing

open scoped unitInterval

variable {B X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- A path in the fibre `Y` moves to another path in that fibre
along the base loop `β`. The two sides trace the endpoints. -/
def Sweeps (π : X → B) (β : I → B) (j : Y → X)
    {x y x' y' : Y} (p : Path x y) (p' : Path x' y') (l r : I → X) : Prop :=
  ∃ F : C(I × I, X), (∀ t u, π (F (t, u)) = β t) ∧
    (∀ u, F (0, u) = j (p u)) ∧ (∀ u, F (1, u) = j (p' u)) ∧
    (∀ t, F (t, 0) = l t) ∧ (∀ t, F (t, 1) = r t)

namespace Sweeps

variable {π : X → B} {β : I → B} {j : Y → X} {l m r s : I → X}
    {x y z x' y' z' : Y} {p : Path x y} {p' : Path x' y'}

/-- Apply the exterior parametrization to a fixed reference path.
For a neck use the moving cylinder as `M` and the radial path as `c`. -/
theorem of_product {U Z : Type} [TopologicalSpace U] [TopologicalSpace Z]
    (M : C(U × Z, X)) (a : C(I, U)) (c : C(I, Z))
    (hπ : ∀ t u, π (M (a t, c u)) = β t)
    (hp : ∀ u, M (a 0, c u) = j (p u)) (hp' : ∀ u, M (a 1, c u) = j (p' u)) :
    Sweeps π β j p p' (fun t => M (a t, c 0)) (fun t => M (a t, c 1)) :=
  ⟨⟨fun w => M (a w.1, c w.2), by fun_prop⟩, hπ, hp, hp', fun _ => rfl, fun _ => rfl⟩

/-- Use the literal `Path.trans` parametrization at both ends. -/
theorem trans {q : Path y z} {q' : Path y' z'}
    (h : Sweeps π β j p p' l m) (k : Sweeps π β j q q' r s)
    (seam : ∀ t, m t = r t) :
    Sweeps π β j (p.trans q) (p'.trans q') l s := by
  obtain ⟨F, hF, hp, hp', hl, hm⟩ := h
  obtain ⟨G, hG, hq, hq', hr, hs⟩ := k
  let f (t : I) : Path (l t) (m t) :=
    ⟨⟨fun u => F (t, u), by fun_prop⟩, hl t, hm t⟩
  let g (t : I) : Path (m t) (s t) :=
    ⟨⟨fun u => G (t, u), by fun_prop⟩, (hr t).trans (seam t).symm, hs t⟩
  let H : C(I × I, X) := ⟨fun w => ((f w.1).trans (g w.1)) w.2,
    Path.trans_continuous_family f F.continuous g G.continuous⟩
  refine ⟨H, ?_, ?_, ?_, fun t => ((f t).trans (g t)).source,
    fun t => ((f t).trans (g t)).target⟩
  · intro t u
    change π (((f t).trans (g t)) u) = β t
    rw [Path.trans_apply]
    split_ifs
    · exact hF t _
    · exact hG t _
  · intro u
    change ((f 0).trans (g 0)) u = j ((p.trans q) u)
    rw [Path.trans_apply, Path.trans_apply]
    split_ifs
    · exact hp _
    · exact hq _
  · intro u
    change ((f 1).trans (g 1)) u = j ((p'.trans q') u)
    rw [Path.trans_apply, Path.trans_apply]
    split_ifs
    · exact hp' _
    · exact hq' _

/-- Reverse the path direction while keeping the direction of the turn. -/
theorem symm (h : Sweeps π β j p p' l m) :
    Sweeps π β j p.symm p'.symm m l := by
  obtain ⟨F, hF, hp, hp', hl, hm⟩ := h
  refine ⟨⟨fun u => F (u.1, unitInterval.symm u.2),
    F.continuous.comp (continuous_fst.prodMk (unitInterval.continuous_symm.comp continuous_snd))⟩,
    fun t u => hF t (unitInterval.symm u), fun u => hp (unitInterval.symm u),
    fun u => hp' (unitInterval.symm u), ?_, ?_⟩
  · intro t
    change F (t, unitInterval.symm 0) = m t
    rw [unitInterval.symm_zero, hm]
  · intro t
    change F (t, unitInterval.symm 1) = l t
    rw [unitInterval.symm_one, hl]

/-- Move the connector out and back with the loop between its two copies.
The resulting loops start and finish on the same moving track. -/
theorem conj {q : Path y y} {q' : Path y' y'}
    (h : Sweeps π β j p p' l m) (k : Sweeps π β j q q' r s)
    (start : ∀ t, m t = r t) (stop : ∀ t, s t = m t) :
    Sweeps π β j ((p.trans q).trans p.symm) ((p'.trans q').trans p'.symm) l l :=
  (h.trans k start).trans h.symm stop

end Sweeps

open AlgebraicGeometry OAI.NumberTheory.Transcendence Betti
open PeriodBounds MarkedSystems GeometricFamilies

/-- When only the coordinate is needed, the connector in the initial
dual basis cancels. A sweep of the free loop alone suffices. -/
theorem swept_turn_repr_of_based {H : Hall} {n : Type} [Fintype n] [DecidableEq n]
    {V : SchFT H.A} (m : Marking H n (Cell.single V) 1)
    {s t : H.Mark} (a : Path s t) (e : H.loc s = H.loc t)
    {x y z : V.pt (H.seat (H.loc s))} (c : Path x y) (p : Path y y) (q : Path z z)
    {l r : I → V.X.pt ℂ}
    (h : Sweeps V.π.pt (fun u => H.seat (H.loc (a u)))
      (fun z : V.pt (H.seat (H.loc s)) => z.val) p q l r)
    (closed : ∀ u, r u = l u) (i : n)
    (dual : ∀ j, loopValue ((c.trans p).trans c.symm) (Cell.singleB _ ℚ 1 V (m.b s j)) =
      if j = i then 1 else 0)
    (w : (Cell.single V).HB (H.seat (H.loc s)) ℚ 1) :
    (m.b t).repr (Marking.remark e w) i = loopValue q (Cell.singleB _ ℚ 1 V w) := by
  obtain ⟨F, hπ, hp, hq, hl, hr⟩ := h
  refine swept_turn_repr m a e p q F hπ hp hq
    (fun u => (hr u).trans ((closed u).trans (hl u).symm)) i ?_ w
  simpa only [loopValue_conj] using dual

end SectionConjecture.LogBound.PlaneAnchor.Smoothing

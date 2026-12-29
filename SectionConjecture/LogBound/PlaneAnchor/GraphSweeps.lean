import SectionConjecture.LogBound.PlaneAnchor.GraphReturns
import SectionConjecture.LogBound.PlaneAnchor.SweptPieces

/-!
# A sweep of the actual graph loops

C2 step 5. The exterior maps act on the reference arcs chosen in
`Attachments.returns`. The two forward crossings can change during
the turn. Reverse the tree path, leaving the direction of time fixed.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing.Necks

open scoped unitInterval

variable {B X O Y : Type} [TopologicalSpace X] [TopologicalSpace O] [TopologicalSpace Y]
    {near : C(O, Y)} {π : X → B} {β : I → B} {f : Y → X} {track : Y → I → X}

/-- Follow the chosen reference arc under the product parametrization.
Only tracks of exterior points are used. -/
theorem Leg.sweep {A U : Type} [TopologicalSpace A] [TopologicalSpace U]
    {ι : C(A, O)} {x y : Y} (p : Leg near ι x y)
    (M : C(U × O, X)) (d : C(I, U))
    (hπ : ∀ t o, π (M (d t, o)) = β t)
    (h₀ : ∀ o, M (d 0, o) = f (near o)) (h₁ : ∀ o, M (d 1, o) = f (near o))
    (ht : ∀ t o, M (d t, o) = track (near o) t) :
    Sweeps π β f p.path p.path (track x) (track y) := by
  have h := Sweeps.of_product (π := π) (β := β) (j := f) (p := p.path) (p' := p.path)
    M d (ι.comp p.arc) (fun t u => hπ t (ι (p.arc u)))
    (fun u => h₀ (ι (p.arc u))) (fun u => h₁ (ι (p.arc u)))
  simpa only [ContinuousMap.comp_apply, ht, p.start, p.stop] using h

variable {G OC OJ : Type} [TopologicalSpace (Option G)]
    [TopologicalSpace OC] [TopologicalSpace OJ]
    {neck : C(Option G × I × Circle, Y)} {c : C(OC, O)} {j : C(OJ, O)}
    {join : G → Prop} {i : G} {u v a b : Circle}

/-- The free loop whose conjugate is read in `Test.graph`. -/
theorem ReturnLegs.sweep (D : ReturnLegs near neck c j join i u v a b)
    (hc : ∀ ⦃x y⦄ (l : Leg near c x y), Sweeps π β f l.path l.path (track x) (track y))
    (hj : ∀ ⦃x y⦄ (l : Leg near j x y), Sweeps π β f l.path l.path (track x) (track y))
    {p p' : Path ((0 : I), u) ((1 : I), v)} {r r' : Path ((0 : I), a) ((1 : I), b)}
    (hp : Sweeps π β f (p.map (collar neck (some i)).continuous)
      (p'.map (collar neck (some i)).continuous)
      (track (collar neck (some i) (0, u))) (track (collar neck (some i) (1, v))))
    (hr : Sweeps π β f (r.map (collar neck none).continuous)
      (r'.map (collar neck none).continuous)
      (track (collar neck none (0, a))) (track (collar neck none (1, b)))) :
    Sweeps π β f ((p.map (collar neck (some i)).continuous).trans (D.back r))
      ((p'.map (collar neck (some i)).continuous).trans (D.back r'))
      (track (collar neck (some i) (0, u))) (track (collar neck (some i) (0, u))) := by
  cases D with
  | self _ l => exact hp.trans (hc l) (fun _ => rfl)
  | joining _ l k =>
    have back := ((hc l).trans hr.symm (fun _ => rfl)).trans (hj k) (fun _ => rfl)
    exact hp.trans back (fun _ => rfl)

end SectionConjecture.LogBound.PlaneAnchor.Smoothing.Necks

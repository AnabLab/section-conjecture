import SectionConjecture.LogBound.PlaneAnchor.AlongSheets
import SectionConjecture.LogBound.PlaneAnchor.NeckMotion

/-!
# Moving the marked exterior and its necks between two readings

A seam incidence in the initial fibre identifies the exterior label by
injectivity. That label follows the corresponding neck end along the
entire lifted path.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node.Chart.Cuts.Product

open Smoothing.Necks
open scoped unitInterval

variable {S G E X O J Y Y' : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [TopologicalSpace X] [TopologicalSpace O]
    [TopologicalSpace Y] [TopologicalSpace Y']
    [TopologicalSpace (Option E)] [DiscreteTopology (Option E)]
    {p : S} {g : G} {F : Pencil S G} {A : Option E → Chart S G}
    {u v c : Option E → ℂ} {U V K : Set (S × G × ℂ)} {r : ℝ}
    {π : X → S × G × ℂ} {j : C(F.locus U, X)} {H : Cuts F A U K r u v}
    {B : J → (S × G × ℂ) × ℂ × ℂ → ℂ}
    {s s' : ↥V} {τ τ' : ℂ} {i : C(Y, X)} {i' : C(Y', X)}

/-- The two marked fibres may be realized independently at the endpoints.
Both their cylinder and exterior paths sweep in the original total space. -/
theorem reading_motion (P : H.Product π j V O) (base : ∀ w, π (j w) = w.val.1)
    (y : C(I, ↥V)) (z : C(I, ℂ))
    (R : ∀ e, Reading (A e) p g B (u e) (v e) (c e))
    (d : ∀ e t, (R e).Realization F (y t).val (z t))
    (hl : ∀ e, Continuous (fun t => (R e).log (y t).val))
    (hs : s = y 0) (hs' : s' = y 1) (hτ : τ = z 0) (hτ' : τ' = z 1)
    (D : P.Slice s i) (D' : P.Slice s' i')
    (n : ∀ e, (R e).Realization F s.val τ) (n' : ∀ e, (R e).Realization F s'.val τ') :
    Nonempty (Motion π (fun t => (y t).val) i i' D.old D'.old
      (assemble fun e => (n e).cylinder.place D.affine)
      (assemble fun e => (n' e).cylinder.place D'.affine)) := by
  subst s
  subst s'
  let M : C(I × O, X) := P.map.comp ⟨fun q => (y q.1, q.2),
    (y.continuous.comp continuous_fst).prodMk continuous_snd⟩
  refine ⟨⟨M, P.neckMotion y z R d hl, fun t o => P.base (y t) o,
    P.neckMotion_base y z R d hl base, fun o => (D.eq o).symm, fun o => (D'.eq o).symm,
    P.neckMotion_slice y z R d hl 0 rfl hτ D n,
    P.neckMotion_slice y z R d hl 1 rfl hτ' D' n', ?_⟩⟩
  intro o e b a hb ho t
  change D.old o = (n e).cylinder.place D.affine (b, a) at ho
  have ends := D.ends (n e).cylinder a
  have tracks := P.neckMotion_ends y z R d hl t e a
  rcases hb with rfl | rfl
  · rw [D.old_inj (ho.trans ends.1.symm)]
    exact tracks.1
  · rw [D.old_inj (ho.trans ends.2.symm)]
    exact tracks.2

end SectionConjecture.LogBound.PlaneAnchor.Node.Chart.Cuts.Product

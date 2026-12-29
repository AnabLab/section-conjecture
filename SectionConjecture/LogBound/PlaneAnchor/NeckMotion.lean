import SectionConjecture.LogBound.PlaneAnchor.JointReading

/-!
# Moving all marked necks along one lifted path

No endpoint condition on the lifted path is needed. In particular a
restriction to either endpoint can use the realization chosen there
for the period integrals.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node.Chart.Cuts.Product

open Smoothing.Necks
open scoped unitInterval

variable {S G E X O J : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [TopologicalSpace X] [TopologicalSpace O]
    {p : S} {g : G} {F : Pencil S G} {A : Option E → Chart S G}
    {u v c : Option E → ℂ} {U V K : Set (S × G × ℂ)} {r : ℝ}
    {π : X → S × G × ℂ} {j : C(F.locus U, X)} {H : Cuts F A U K r u v}
    {B : J → (S × G × ℂ) × ℂ × ℂ → ℂ}
    (P : H.Product π j V O) (y : C(I, ↥V)) (z : C(I, ℂ))
    (R : ∀ e, Reading (A e) p g B (u e) (v e) (c e))
    (d : ∀ e t, (R e).Realization F (y t).val (z t))
    (hl : ∀ e, Continuous (fun t => (R e).log (y t).val))

private def movingChart (e : Option E) : C(I × I × Circle, X) := by
  let a := fun t => (y t).val
  let L := fun t => spin * z t + (R e).log (a t)
  have ha : Continuous a := continuous_subtype_val.comp y.continuous
  have hL : Continuous L := (continuous_const.mul z.continuous).add (hl e)
  have hy (t : I) : a t ∈ U := H.sub (P.sub (y t).property)
  have W (t : I) : (A e).Window F (a t) r := H.windows.window e _ (hy t)
  let m : ∀ t, (A e).Cylinder F (a t) (u e) (v e) (neck (u e) (v e) (L t)) :=
    fun t => (d e t).cylinder
  have hc : Continuous (Cylinder.traceAt m hy) :=
    ((ha.comp continuous_fst).prodMk (Cylinder.continuous_family ha hL W m
      (H.below e).le (H.above e).le (fun t => (d e t).negative))).subtype_mk _
  exact j.comp ⟨_, hc⟩

variable [TopologicalSpace (Option E)] [DiscreteTopology (Option E)]

/-- One map for the entire family of necks, including the tree neck. -/
def neckMotion : C(I × Option E × I × Circle, X) :=
  let m : C(Option E, C(I × I × Circle, X)) :=
    ⟨P.movingChart y z R d hl, continuous_of_discreteTopology⟩
  m.uncurry.comp ⟨fun q => (q.2.1, q.1, q.2.2),
    continuous_snd.fst.prodMk (continuous_fst.prodMk continuous_snd.snd)⟩

theorem neckMotion_apply (t : I) (e : Option E) (q : I × Circle) :
    P.neckMotion y z R d hl (t, e, q) =
      j (Pencil.insert (H.sub (P.sub (y t).property)) ((d e t).cylinder.lift q)) :=
  rfl

theorem neckMotion_base (base : ∀ w, π (j w) = w.val.1) (t : I) (q : Option E × I × Circle) :
    π (P.neckMotion y z R d hl (t, q)) = (y t).val := by
  rcases q with ⟨e, a⟩
  exact base (Pencil.insert (H.sub (P.sub (y t).property)) ((d e t).cylinder.lift a))

theorem neckMotion_exp (base : ∀ w, π (j w) = w.val.1)
    (hz : ∀ t, Complex.exp (spin * z t) = (y t).val.2.2) (t : I) (q : Option E × I × Circle) :
    (π (P.neckMotion y z R d hl (t, q))).2.2 = Complex.exp (spin * z t) := by
  rw [P.neckMotion_base y z R d hl base, hz]

/-- Both boundary tracks coincide with the fixed exterior labels for the whole path. -/
theorem neckMotion_ends (t : I) (e : Option E) (a : Circle) :
    P.map (y t, P.label (e, false) a) = P.neckMotion y z R d hl (t, e, 0, a) ∧
    P.map (y t, P.label (e, true) a) = P.neckMotion y z R d hl (t, e, 1, a) := by
  have h := H.rim_lift j (P.sub (y t).property) (d e t).cylinder a
  exact ⟨(P.rim _ _ _).trans h.1, (P.rim _ _ _).trans h.2⟩

/-- At a specified lift, the moving necks recover the very cylinders used
in a marking of that fibre, even when those were chosen separately. -/
theorem neckMotion_slice {Y : Type} [TopologicalSpace Y] {i : C(Y, X)}
    (t : I) {s : ↥V} {τ : ℂ} (hs : s = y t) (hτ : τ = z t) (D : P.Slice s i)
    (n : ∀ e, (R e).Realization F s.val τ) (q : Option E × I × Circle) :
    P.neckMotion y z R d hl (t, q) =
      i ((assemble fun e => (n e).cylinder.place D.affine) q) := by
  subst s
  subst τ
  rcases q with ⟨e, a⟩
  rw [neckMotion_apply, (d e t).cylinder.same_lift (n e).cylinder]
  exact (D.inc ((n e).cylinder.lift a)).symm

end SectionConjecture.LogBound.PlaneAnchor.Node.Chart.Cuts.Product

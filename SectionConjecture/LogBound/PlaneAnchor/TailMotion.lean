import SectionConjecture.LogBound.PlaneAnchor.SheetMotion

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Node.Chart.Cuts.Product

open Smoothing.Necks AlgebraicGeometry
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open scoped unitInterval

variable {S G E X O J : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [TopologicalSpace X] [TopologicalSpace O]
    {p : S} {g : G} {F : Pencil S G} {A : Option E → Chart S G}
    {u v c : Option E → ℂ} {U V K : Set (S × G × ℂ)} {r : ℝ}
    {π : X → S × G × ℂ} {j : C(F.locus U, X)} {H : Cuts F A U K r u v}
    {B : J → (S × G × ℂ) × ℂ × ℂ → ℂ}
    {R : ∀ e, Reading (A e) p g B (u e) (v e) (c e)}
    {D : Hall} {M : SchFT D.A} {W : Set ((S × G × ℂ) × ℂ)} {loc : ↥W → D.Pt}

namespace Sheets

variable (Z : Sheets F R π V M loc)


variable [TopologicalSpace (Option E)] [DiscreteTopology (Option E)]
    {P : H.Product π j V O} {w w' : ↥W} {s s' : D.Mark}
    {i : C(M.pt (D.seat (D.loc s)), X)} {i' : C(M.pt (D.seat (D.loc s')), X)}

/-- The tail of one marked lifted arc gives a motion along every
reparametrization from the cut to the original endpoint. -/
theorem tail_motion (base : ∀ z, π (j z) = z.val.1)
    (a : I → D.Mark) (ha : ContinuousOn a (Set.Ioi 0))
    (y : C(↥(Set.Ioi (0 : I)), ↥W)) (hy : ∀ u, D.loc (a u.val) = loc (y u))
    (t : I) (ht : 0 < t)
    (hw : w = y ⟨t, ht⟩) (hw' : w' = y ⟨1, (zero_lt_one : (0 : I) < 1)⟩)
    (hs : s = a t) (hs' : s' = a 1)
    (L : P.Slice (Z.point w) i) (L' : P.Slice (Z.point w') i')
    (inc : ∀ a h, Z.map ⟨i a, h⟩ = a.val) (inc' : ∀ a h, Z.map ⟨i' a, h⟩ = a.val)
    (n : ∀ e, (R e).Realization F w.val.1 w.val.2)
    (n' : ∀ e, (R e).Realization F w'.val.1 w'.val.2) :
    ∀ (ρ : C(I, I)) (γ : Path (D.seat (D.loc s)) (D.seat (D.loc s'))),
      ρ 0 = t → ρ 1 = 1 → (∀ i, t ≤ ρ i) → (∀ i, γ i = D.seat (D.loc (a (ρ i)))) →
      Nonempty (Motion M.π.pt γ (fibreIn M s) (fibreIn M s') L.old L'.old
        (assemble fun e => (n e).cylinder.place L.affine)
        (assemble fun e => (n' e).cylinder.place L'.affine)) := by
  intro ρ γ h0 h1 hlow hγ
  have pos : ∀ u, 0 < ρ u := fun u => lt_of_lt_of_le ht (hlow u)
  let q : C(I, ↥(Set.Ioi (0 : I))) := ⟨fun u => ⟨ρ u, pos u⟩, ρ.continuous.subtype_mk _⟩
  let γW : Path w w' :=
    { toContinuousMap := y.comp q
      source' := by
        change y ⟨ρ 0, pos 0⟩ = w
        rw [hw]
        exact congrArg y (Subtype.ext h0)
      target' := by
        change y ⟨ρ 1, pos 1⟩ = w'
        rw [hw']
        exact congrArg y (Subtype.ext h1) }
  let δ : Path s s' :=
    { toFun := fun u => a (ρ u)
      continuous_toFun := ha.comp_continuous ρ.continuous pos
      source' := by rw [h0, hs]
      target' := by rw [h1, hs'] }
  obtain ⟨N⟩ := Z.motion base γW δ (fun u => hy (q u)) L L' inc inc' n n'
  have e : (fun u => D.seat (D.loc (δ u))) = ⇑γ := funext fun u => (hγ u).symm
  rw [← e]
  exact ⟨N⟩

end Sheets
end SectionConjecture.LogBound.PlaneAnchor.Node.Chart.Cuts.Product

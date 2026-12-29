import SectionConjecture.LogBound.PlaneAnchor.CutProduct
import SectionConjecture.LogBound.PlaneAnchor.LogPencil
import SectionConjecture.LogBound.PlaneAnchor.SheetRoutes

/-!
# Use the given logarithmic marks on a smaller exterior product

For trperiod, Lemma `lem:gen`, C2.12–15, the exterior, the logarithms
and the prescribed marks may be defined on different neighbourhoods.
Restrict once, preserving the labels and the complete turn of every lift.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor

open Filter Topology MvPolynomial Node
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open OAI.AlgebraicGeometry.ZilberPink Jacobi
open OAI.AlgebraicGeometry.ZilberPink.Transport (splice)
open SectionConjecture.LogBound.PlaneAnchor.Transport
open scoped unitInterval

namespace Node.Chart.Cuts.Product

variable {S G E X O : Type} [NormedAddCommGroup S] [NormedSpace ℂ S]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [TopologicalSpace X] [TopologicalSpace O]
    {F : Pencil S G} {A : E → Chart S G} {U K V W : Set (S × G × ℂ)} {r : ℝ}
    {u v : E → ℂ} {π : X → S × G × ℂ} {j : C(F.locus U, X)}
    {H : Cuts F A U K r u v}

/-- Restriction keeps every central path and every point of its labelled rim. -/
def smaller (P : H.Product π j V O) (h : W ⊆ V) : H.Product π j W O where
  sub := h.trans P.sub
  map := P.map.comp ⟨fun t => (Set.inclusion h t.1, t.2),
    ((continuous_inclusion h).comp continuous_fst).prodMk continuous_snd⟩
  base s := P.base (Set.inclusion h s)
  inj s := P.inj (Set.inclusion h s)
  hits s := P.hits (Set.inclusion h s)
  label := P.label
  rim s := P.rim (Set.inclusion h s)

end Node.Chart.Cuts.Product

namespace PlaneChart

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {ι τ : Type} [Fintype ι] [Fintype τ]
    {S : AffineChart E} {z : ι → S.A} {F : MvPolynomial (Option τ) S.A}
    {P : PlaneChart S z F} {e : (ι → ℂ) → S.H.Pt} {p : ι → ℂ} {g : τ → ℂ}

local notation "par" => ((ι → ℂ) × (τ → ℂ) × ℂ)

variable {m : ((ι → ℂ) × (τ → ℂ) × ℂ) → ℂ → P.star.U.H.Mark}

/-- Choose the window before the initial lift and the loops. A location
computed in the algebraic family with these coordinates agrees on every
path and on every turn with the one prescribed by the marks. -/
theorem LogSheet.routes (hm : P.LogSheet e p g m) {U : Set par}
    (hU : U ∈ 𝓝 (p, g, (0 : ℂ))) :
    ∃ V ∈ 𝓝 (p, g, (0 : ℂ)), V ⊆ U ∧ IsOpen V ∧ Nonempty ↥(sheetDomain V) ∧
      (∀ᶠ y in 𝓝 (p, g, (0 : ℂ)), ∀ v, Puiseux.q v = y.2.2 →
        (y, v) ∈ sheetDomain V ∧ Continuous (fun t : I => m (circleAt y t) (v + (t : ℂ)))) ∧
      ∀ loc : ↥(sheetDomain V) → P.star.U.H.Pt,
        (∀ w, P.coords (loc w) =
          eval₂Hom (e w.val.1.1).toRingHom (splice w.val.1.2.1 w.val.1.2.2)) →
        (∀ w, P.star.U.H.loc (m w.val.1 w.val.2) = loc w) ∧
        ∀ w₀ w : ↥(sheetDomain V), ∃ α : Path w₀ w,
          ∃ δ : Path (m w₀.val.1 w₀.val.2) (m w.val.1 w.val.2),
            ∀ t, P.star.U.H.loc (δ t) = loc (α t) := by
  obtain ⟨D, hD, cont, coord⟩ := hm
  have sub : sheetDomain (U ∩ D) ⊆ sheetDomain D := fun _ h => ⟨h.1.2, h.2⟩
  obtain ⟨V, hv, small, op, ne, paths, turns⟩ :=
    sheet_routes (inter_mem hU hD) m (cont.comp (continuous_inclusion sub))
  refine ⟨V, hv, fun _ h => (small h).1, op, ne, ?_, ?_⟩
  · filter_upwards [hv] with y hy v eq
    exact ⟨⟨hy, eq⟩, turns y hy v eq⟩
  intro loc hl
  have h (w : ↥(sheetDomain V)) : P.star.U.H.loc (m w.val.1 w.val.2) = loc w :=
    P.coords_inj ((coord _ (small w.property.1).2 _ w.property.2).trans (hl w).symm)
  refine ⟨h, fun a b => ?_⟩
  obtain ⟨α, δ, ht⟩ := paths a b
  exact ⟨α, δ, fun t => (congrArg P.star.U.H.loc (ht t)).trans (h (α t))⟩

end PlaneChart
end SectionConjecture.LogBound.PlaneAnchor

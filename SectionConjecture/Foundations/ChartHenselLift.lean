import OAI.NumberTheory.Transcendence.Geo.Smooth.Affine
import OAI.NumberTheory.Transcendence.Geo.An.SmoothLift

/-!
# Hensel lifting with prescribed chart coordinates

For the formal coordinates of a good model (Lemma 2.2, `intnorms.tex`, lines 104–111), points
over a Henselian local ring are lifted from the residue field with prescribed values of the
coordinate functions of an étale chart. This combines openai/math's
`Scheme.Hom.Chart.exists_affineSpace_raw` (an étale map to affine space whose coordinates are the
chart functions) with `Scheme.Hom.SmoothAt.exists_lift_henselian` (Hensel lifting along a smooth
map, EGA IV₄, Théorème 18.5.17).
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace SectionConjecture

/-- **Hensel lifting along a chart.** Let `z` be the functions of an étale chart of `f : X → S`
at `x`, regular at `x`. Let `A` be a Henselian local ring with a surjection `p` onto a field
`k`, `a` a `k`-point of `X` at `x`, and `r` an `A`-point of `S` under `f(a)`. Then for any
values `v_i ∈ A` lifting the `a(z_i)` there is an `A`-point `b` of `X` over `r`, lifting `a`,
with `b(z_i) = v_i`.

Proof: the chart gives an étale map `g : U → 𝔸^n_S` on a neighbourhood `U` of `x` whose
coordinates are the `z_i` (openai/math's `Scheme.Hom.Chart.exists_affineSpace_raw`). Lift `a`
along `g` to the `A`-point of `𝔸^n_S` over `r` with coordinates `v`
(`Scheme.Hom.SmoothAt.exists_lift_henselian`). -/
theorem chart_exists_lift_henselian {X S : Scheme.{0}} {f : X ⟶ S} {x : X} {n : Type}
    [Finite n] (z : n → X.Raw) (hz : ∀ i, X.RegAt x (z i)) (hf : f.Chart x (fun i => z i x))
    {A k : Type} [CommRing A] [HenselianLocalRing A] [Field k] {p : A →+* k} [IsLocalHom p]
    (hp : Function.Surjective p) {a : X.pt k} (ha : a.support = x) {r : S.pt A}
    (hr : f.pt a = r.map p) (v : n → A) (hv : ∀ i, p (v i) = a.eval (z i)) :
    ∃ b : X.pt A, b.map p = a ∧ f.pt b = r ∧ ∀ i, b.eval (z i) = v i := by
  obtain ⟨U, hxU, g, hg, hgf, hraw⟩ := hf.exists_affineSpace_raw z hz
  let a' := a.restrict U (ha ▸ hxU)
  let y : 𝔸(n; S).pt A := AffineSpace.pt r v
  have he : g.pt a' = y.map p := by
    apply AffineSpace.pt_ext_raw
    · rw [← Scheme.pt.pt_comp, hgf, Scheme.pt.pt_comp, Scheme.pt.pt_restrict, hr,
        Scheme.pt.pt_map, AffineSpace.pt_over]
    · intro i
      rw [Scheme.pt.eval_pt, hraw, ← Scheme.pt.eval_pt, Scheme.pt.pt_restrict,
        Scheme.pt.eval_map, AffineSpace.eval_pt_raw, hv]
  obtain ⟨b', hb', hgb'⟩ := (Scheme.Hom.smoothAt g a'.support).exists_lift_henselian hp he
  refine ⟨U.ι.pt b', ?_, ?_, fun i => ?_⟩
  · rw [← Scheme.pt.pt_map, hb', Scheme.pt.pt_restrict]
  · rw [← Scheme.pt.pt_comp, ← hgf, Scheme.pt.pt_comp, hgb', AffineSpace.pt_over]
  · rw [Scheme.pt.eval_pt, ← hraw, ← Scheme.pt.eval_pt, hgb', AffineSpace.eval_pt_raw]

end SectionConjecture

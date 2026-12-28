import Mathlib.Topology.Subpath
import OAI.NumberTheory.Transcendence.Geo.Betti.Path

/-!
# Loop readings unchanged by a modification in a collar

Prefix III of the log bound. Apply this to the initial and final loops
of a sweep around a single node, with W the local annulus.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PlaneAnchor.Smoothing

open OAI.NumberTheory.Transcendence Betti
open scoped unitInterval

/-- If a class reads zero on every loop in W, changing a loop inside W
does not change its reading. The change may have arbitrarily many pieces
and the two loops may have different basepoints. -/
theorem loopValue_of_collar
    {X A : Type} [TopologicalSpace X] [AddCommGroup A] {x y : X}
    (p : Path x x) (q : Path y y)
    (W : Set X) (w : cohom A X 1)
    (vanish : ∀ (z : X) (r : Path z z), (∀ s, r s ∈ W) → loopValue r w = 0)
    (U V : Set I) (hu : IsOpen U) (hv : IsOpen V) (cover : ∀ t, t ∈ U ∨ t ∈ V)
    (inside : ∀ t ∈ U, p t ∈ W ∧ q t ∈ W)
    (fixed : ∀ t ∈ V, p t = q t) :
    loopValue p w = loopValue q w := by
  classical
  obtain ⟨c, hc, rfl⟩ := Cx.cl_surj w
  let ι : C(W, X) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨b, hb⟩ := (Cx.bdry_iff (i := 0) (by decide) _).mp
    (bdry_of_pathEval_loops (hc.map (pull A ι)) fun z r => by
      rw [pathEval_pull, ← loopValue_cl _ hc]
      exact vanish _ _ fun s => (r s).2)
  let Φ : X → A := fun z => if h : z ∈ W then evalZero b ⟨z, h⟩ else 0
  let E : ∀ {u v : X}, Path u v → A := fun γ => pathEval γ c - (Φ (γ 1) - Φ (γ 0))
  have E_congr {u v u' v' : X} {γ : Path u v} {δ : Path u' v'} (h : ∀ t, γ t = δ t) :
      E γ = E δ := by
    simp only [E, pathEval_congr h, h]
  have E_trans {u v z : X} (γ : Path u v) (δ : Path v z) : E (γ.trans δ) = E γ + E δ := by
    simp only [E, pathEval_trans hc, Path.source, Path.target]
    abel
  have E_hom {u v : X} {γ δ : Path u v} (h : γ.Homotopic δ) : E γ = E δ := by
    simp only [E, pathEval_homotopic hc h, Path.source, Path.target]
  have E_in {u v : X} (γ : Path u v) (h : ∀ t, γ t ∈ W) : E γ = 0 := by
    let γW : Path (⟨u, γ.source ▸ h 0⟩ : W) ⟨v, γ.target ▸ h 1⟩ :=
      ⟨⟨fun t => ⟨γ t, h t⟩, by fun_prop⟩, Subtype.ext γ.source, Subtype.ext γ.target⟩
    have e : pathEval γ c = Φ (γ 1) - Φ (γ 0) := by
      rw [pathEval_congr (p := γ) (q := γW.map ι.continuous) fun _ => rfl, ← pathEval_pull, ← hb,
        pathEval_d]
      simp only [Φ, h, ↓reduceDIte]
      congr 3 <;> simp
    simp only [E, e, sub_self]
  obtain ⟨t, ht0, htm, ⟨n, hn⟩, ht⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := fun i : Bool => cond i U V) (fun i => by cases i <;> assumption)
    (fun s _ => by
      rcases cover s with h | h
      · exact Set.mem_iUnion.mpr ⟨true, h⟩
      · exact Set.mem_iUnion.mpr ⟨false, h⟩)
  have piece (m : ℕ) : E (p.subpath (t m) (t (m + 1))) = E (q.subpath (t m) (t (m + 1))) := by
    have mem (s : I) : Set.Icc.convexComb (t m) (t (m + 1)) s ∈ Set.Icc (t m) (t (m + 1)) := by
      rw [← Set.uIcc_of_le (htm m.le_succ), ← Path.range_subpathAux]
      exact Set.mem_range_self s
    obtain ⟨i, hi⟩ := ht m
    cases i with
    | true =>
      rw [E_in _ fun s => (inside _ (hi (mem s))).1, E_in _ fun s => (inside _ (hi (mem s))).2]
    | false => exact E_congr fun s => fixed _ (hi (mem s))
  have main (m : ℕ) : E (p.subpath 0 (t m)) = E (q.subpath 0 (t m)) := by
    induction m with
    | zero =>
      rw [ht0, Path.subpath_self, Path.subpath_self]
      simp only [E, pathEval_refl hc, Path.refl_apply, sub_self]
    | succ m ih =>
      rw [← E_hom (Path.Homotopic.subpath_trans_subpath p 0 (t m) (t (m + 1))),
        ← E_hom (Path.Homotopic.subpath_trans_subpath q 0 (t m) (t (m + 1))),
        E_trans, E_trans, ih, piece]
  have whole {u : X} (γ : Path u u) : E (γ.subpath 0 (t n)) = loopValue γ ((cochain A X).cl c) := by
    rw [loopValue_cl _ hc,
      E_congr (δ := γ) fun s => by rw [hn n le_rfl, Path.subpath_zero_one]; rfl]
    simp only [E, Path.source, Path.target, sub_self, sub_zero]
  rw [← whole p, ← whole q, main]

end SectionConjecture.LogBound.PlaneAnchor.Smoothing

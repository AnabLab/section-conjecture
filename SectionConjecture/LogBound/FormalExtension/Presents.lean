import SectionConjecture.LogBound.FormalExtension.Split
import SectionConjecture.LogBound.InverseChart.Unique

/-!
# Formal points and their coordinates

Trperiod 779–815. Interleave the selected base parameters with the
vertical entries in one tuple. This tuple determines the point and
is determined by it. Every tuple without constant term occurs.
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.FormalExtension

noncomputable section

open SAV AV Vertical InverseChart MvPowerSeries

variable {k σ T : Type} [Field k] {G : AbVar k} {O : OriginChart G} {n r : ℕ}
  {V : Family G n} (s : V.Normalized O) {u : σ → O.R} {b : Parameters O.origin u}
  (e : b.J ⊕ Fin n ≃ Fin r)

/-- A tuple of formal coordinates represents the indicated point
relative to the normalized section. -/
def Presents (p : Fin r → MvPowerSeries T k) (Y : V.B (MvPowerSeries T k)) : Prop :=
  ∃ (x : O.R →ₐ[k] MvPowerSeries T k) (v : Fin n → MvPowerSeries T k),
    (∀ a, constantCoeff (x a) = O.origin a) ∧ (∀ j, constantCoeff (v j) = 0) ∧
    (∀ i, x (b.coord i) = p (e (.inl i))) ∧ (∀ j, v j = p (e (.inr j))) ∧
    split s x v = Y

namespace Presents

variable {s e} {p q : Fin r → MvPowerSeries T k} {Y Z : V.B (MvPowerSeries T k)}

theorem unique (hp : Presents s e p Y) (hq : Presents s e p Z) : Y = Z := by
  obtain ⟨x, v, hx, _, hi, hj, rfl⟩ := hp
  obtain ⟨y, w, hy, _, hi', hj', rfl⟩ := hq
  rw [b.ext_series hx hy (fun i => (hi i).trans (hi' i).symm),
    show v = w from funext fun j => (hj j).trans (hj' j).symm]

theorem inj (hp : Presents s e p Y) (hq : Presents s e q Y) : p = q := by
  obtain ⟨x, v, _, _, hi, hj, rfl⟩ := hp
  obtain ⟨y, w, _, _, hi', hj', he⟩ := hq
  obtain ⟨rfl, rfl⟩ := split_inj s he
  funext l
  obtain ⟨i | j, rfl⟩ := e.surjective l
  · exact (hi i).symm.trans (hi' i)
  · exact (hj j).symm.trans (hj' j)

theorem centered (hp : Presents s e p Y) (l : Fin r) : constantCoeff (p l) = 0 := by
  obtain ⟨x, v, hx, hv, hi, hj, _⟩ := hp
  obtain ⟨i | j, rfl⟩ := e.surjective l
  · rw [← hi, hx, b.coord_zero]
  · rw [← hj, hv]

theorem zero : Presents s e (0 : Fin r → MvPowerSeries T k) 0 := by
  let x : O.R →ₐ[k] MvPowerSeries T k := (Algebra.ofId k _).comp O.origin
  refine ⟨x, 0, fun a => constantCoeff_C _, fun _ => map_zero _, ?_, fun _ => rfl, ?_⟩
  · intro i
    rw [show x (b.coord i) = C (O.origin (b.coord i)) from rfl, b.coord_zero, map_zero]
    rfl
  · rw [split, map_zero, add_zero]
    change V.map ((Algebra.ofId k _).comp O.origin) s.val = _
    rw [← V.comp, s.zero, map_zero]

theorem exists_point {f : O.R →ₐ[k] b.Series} (hf : b.IsInverse f)
    (hp : ∀ i, constantCoeff (p i) = 0) : ∃ Y, Presents s e p Y := by
  let a := fun i => p (e (.inl i))
  have ha : ∀ i, constantCoeff (a i) = 0 := fun i => hp _
  have hs := hasSubst_of_constantCoeff_zero ha
  let x := (substAlgHom hs).comp f
  exact ⟨_, x, fun j => p (e (.inr j)), fun t => by
      unfold x
      rw [AlgHom.comp_apply, substAlgHom_apply, closed_point ha, hf.origin],
    fun j => hp _, fun i => by
      unfold x
      rw [AlgHom.comp_apply, substAlgHom_apply, Parameters.coord, hf.parameter,
        subst_X hs], fun _ => rfl, rfl⟩

end Presents
end
end SectionConjecture.LogBound.FormalExtension

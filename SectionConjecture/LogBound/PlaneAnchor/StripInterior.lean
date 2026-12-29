import SectionConjecture.LogBound.PlaneAnchor.StripPatch

/-!
# Change of marking on the interior of overlapping strips

On a connected window both patches compare to the same auxiliary
marking throughout a turn. Their relative marking therefore compares
the two consecutive logarithmic sheets at every point of the window.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.MarkedStrip

open OAI.NumberTheory.Transcendence PeriodBounds.MarkedSystems
open Matrix Set
open scoped unitInterval Matrix.Norms.Elementwise

variable {H : Hall} {n : Type} [Fintype n] [DecidableEq n] {V : Panel 2 H n}
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {w : X → ℂ} {x' : Y} {w' : Y → ℂ}
    {S : MarkedStrip V x w} {S' : MarkedStrip V x' w'}
    {m : (I × I) × I → H.Mark} {W : Set (I × I)}

/-- The comparison criterion for two regular factors on consecutive sheets. -/
def RegularOverlap (n : Type) [Fintype n] [DecidableEq n] : Prop :=
  ∀ (A D B : Matrix n n ℚ), A * A = 0 → D * D = 0 →
    ∀ (U V : Matrix n n ℂ) (z : ℂ),
    IsUnit ((1 + z • A.map (algebraMap ℚ ℂ)) * U) →
    (∀ t ∈ ({z, z + 1} : Set ℂ),
      B.map (algebraMap ℚ ℂ) * ((1 + t • A.map (algebraMap ℚ ℂ)) * U) =
        (1 + t • D.map (algebraMap ℚ ℂ)) * V) →
    B * A = D * B ∧ B.map (algebraMap ℚ ℂ) * U = V

private theorem Patch.sheet (P : S.Patch m W) {v : I × I} (hv : v ∈ W)
    {t : ℂ} (ht : t ∈ ({P.z (v, 0), P.z (v, 0) + 1} : Set ℂ)) :
    (V.P (S.mark (P.y (v, 0)) t)).val =
      (1 + t • S.N.map (algebraMap ℚ ℂ)) * S.U (P.y (v, 0)) := by
  have h : (v, (0 : I)) ∈ W ×ˢ (univ : Set I) := ⟨hv, mem_univ _⟩
  apply (interior_subset (P.mem _ h)).2
  rcases mem_insert_iff.mp ht with rfl | h'
  · exact P.time _ h
  rw [mem_singleton_iff.mp h', Puiseux.q_add_one]
  exact P.time _ h

/-- The actual marking shift on the overlap intertwines the two logarithmic
residues and compares their regular factors at every point. -/
theorem Patch.interior_agreement (P : S.Patch m W) (P' : S'.Patch m W)
    (hw : IsConnected W) (hm : ContinuousOn (fun v => (V.P (m v)).val) (W ×ˢ univ))
    (hz : ∀ v ∈ W, P.z (v, 0) = P'.z (v, 0))
    (overlap : ConstantChanges V) (regular : RegularOverlap n) :
    ∃ J : GL n ℚ,
      (∀ v ∈ W, ∃ e, V.shift (S.mark (P.y (v, 0)) (P.z (v, 0)))
        (S'.mark (P'.y (v, 0)) (P'.z (v, 0))) e = J) ∧
      J.val * S.N = S'.N * J.val ∧
      ∀ v ∈ W, J.val.map (algebraMap ℚ ℂ) * S.U (P.y (v, 0)) = S'.U (P'.y (v, 0)) := by
  obtain ⟨B, hB⟩ := P.change hw hm overlap
  obtain ⟨B', hB'⟩ := P'.change hw hm overlap
  let J := B' * B⁻¹
  have rel {u s t : H.Mark} (hs : ∃ e, V.shift u s e = B) (ht : ∃ e, V.shift u t e = B') :
      ∃ e, V.shift s t e = J := by
    obtain ⟨e, he⟩ := hs
    obtain ⟨d, hd⟩ := ht
    refine ⟨e.symm.trans d, ?_⟩
    rw [show J = B' * B⁻¹ from rfl, eq_mul_inv_iff_mul_eq, ← he, ← hd,
      ← V.shift_trans _ _ _ e (e.symm.trans d)]
  have cmp (v) (hv : v ∈ W) : J.val * S.N = S'.N * J.val ∧
      J.val.map (algebraMap ℚ ℂ) * S.U (P.y (v, 0)) = S'.U (P'.y (v, 0)) := by
    apply regular S.N S'.N J.val S.square S'.square _ _ (P.z (v, 0))
    · rw [← P.sheet hv (mem_insert _ _)]
      exact (V.P _).isUnit
    intro t ht
    have ht' : t ∈ ({P'.z (v, 0), P'.z (v, 0) + 1} : Set ℂ) := by rwa [← hz v hv]
    have shift : ∃ e, V.shift (S.mark (P.y (v, 0)) t) (S'.mark (P'.y (v, 0)) t) e = J := by
      have hb := hB' v hv
      rw [← hz v hv] at hb
      rcases mem_insert_iff.mp ht with rfl | h'
      · exact rel (hB v hv).1 hb.1
      rw [mem_singleton_iff.mp h']
      exact rel (hB v hv).2 hb.2
    obtain ⟨e, he⟩ := shift
    rw [← P.sheet hv ht, ← P'.sheet hv ht', ← he]
    exact (congrArg Units.val (V.P_eq _ _ e)).symm
  obtain ⟨u, hu⟩ := hw.nonempty
  exact ⟨J, fun v hv => rel (hB v hv).1 (hB' v hv).1, (cmp u hu).1,
    fun v hv => (cmp v hv).2⟩

end SectionConjecture.LogBound.PlaneAnchor.MarkedStrip

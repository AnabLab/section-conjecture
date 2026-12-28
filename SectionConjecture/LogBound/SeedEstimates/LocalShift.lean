import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.CompatibleMaps

/-!
# The change of marking is locally constant on overlaps

Use two local sections on a common path connected neighbourhood.
This uses the topology of the target hall only, so it also applies
after restricting to arbitrary sets of parameters.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.SeedEstimates.RootedSweep

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Filter Topology

variable {H : Hall} {I : Type} [Fintype I] [DecidableEq I]
    (X : ArithmeticSystem 2 H I)

theorem local_shift (x y : H.Mark) (e : H.loc x = H.loc y) :
    ∀ᶠ p : H.Mark × H.Mark in 𝓝 (x,y), ∀ h : H.loc p.1 = H.loc p.2,
      X.shift _ _ h = X.shift _ _ e := by
  obtain ⟨A,hx,ha⟩ := H.covering.isLocalHomeomorph x
  obtain ⟨B,hy,hb⟩ := H.covering.isLocalHomeomorph y
  have h₀ : H.loc x ∈ A.target ∩ B.target :=
    ⟨by rw [ha]; exact A.map_source hx, by rw [e,hb]; exact B.map_source hy⟩
  obtain ⟨U,⟨ho, hu, hc⟩,sub⟩ := (isOpen_isPathConnected_basis (H.loc x)).mem_iff.mp
    ((A.open_target.inter B.open_target).mem_nhds h₀)
  let : PathConnectedSpace U := isPathConnected_iff_pathConnectedSpace.mp hc
  let s : C(↥U,H.Mark) := ⟨fun z => A.symm z, A.continuousOn_symm.comp_continuous
    continuous_subtype_val (fun z => (sub z.property).1)⟩
  let t : C(↥U,H.Mark) := ⟨fun z => B.symm z, B.continuousOn_symm.comp_continuous
    continuous_subtype_val (fun z => (sub z.property).2)⟩
  have eq (z : U) : H.loc (s z) = H.loc (t z) := by
    calc
      _ = z.val := (congrFun ha _).trans (A.right_inv (sub z.property).1)
      _ = _ := ((congrFun hb _).trans (B.right_inv (sub z.property).2)).symm
  have transfer (u v : H.Mark) (i : u ∈ A.source) (j : v ∈ B.source)
      (k : H.loc u ∈ U) (d : H.loc u = H.loc v) :
      X.shift u v d = X.shift _ _ (eq ⟨H.loc u,k⟩) := by
    have h : s ⟨H.loc u,k⟩ = u := by
      change A.symm (H.loc u) = u
      rw [ha, A.left_inv i]
    have l : t ⟨H.loc u,k⟩ = v := by
      change B.symm (H.loc u) = v
      rw [d,hb,B.left_inv j]
    congr 1 <;> first | exact h.symm | exact l.symm
  filter_upwards [continuous_fst.continuousAt (A.open_source.mem_nhds hx),
    continuous_snd.continuousAt (B.open_source.mem_nhds hy),
    (H.loc.continuous.comp continuous_fst).continuousAt (ho.mem_nhds hu)] with p i j k
  intro d
  exact (transfer _ _ i j k d).trans
    ((X.shift_eq s t eq _ _).trans (transfer _ _ hx hy hu e).symm)

end SectionConjecture.LogBound.SeedEstimates.RootedSweep

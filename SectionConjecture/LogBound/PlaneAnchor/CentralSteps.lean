import SectionConjecture.LogBound.PlaneAnchor.CentralCone
import SectionConjecture.LogBound.AbelianPanel.Bounds

/-!
# Filtration and graph classes on the marked incidence cone
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative.CentralCone

open AlgebraicGeometry
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies
open Cell

/-- Weight zero consists of classes restricting trivially to the normalization,
in the Betti marking of the same central cone. -/
theorem central_steps {H : Hall} (K : CentralCone H) (s : H.Mark) :
    let X := K.C₀.fiber s
    X.W (-1) = ⊥ ∧ X.W 1 = ⊤ ∧ X.F 0 = ⊤ ∧ X.F 2 = ⊥ ∧
      X.W 0 = LinearMap.ker ((pullB (H.seat (H.loc s)) ℂ 1 (inCone K.g)).comp
        (betti (K.m.b s))) := by
  intro X
  have := Geo.Mixed.assembled
  have := Geo.Comparison.assembled
  have := Geo.LogComparison.assembled
  have := HBFinite.assembled
  let P : Cell (SchFT H.A) :=
    Cell.plus (Cell.plus (single K.O) (single K.A)) (single (SFT.base (Sp H.A)))
  let u : Sp ℂ ⟶ Sp H.A := Sp.map (H.loc s).toRingHom
  let Z := SFT.baseChange K.C u
  have : Smooth Z.π :=
    CategoryTheory.MorphismProperty.of_isPullback (K.C.cart _).pb inferInstance
  have : IsProjective Z.π :=
    CategoryTheory.MorphismProperty.of_isPullback (K.C.cart _).pb inferInstance
  -- The cone over `ℂ`, with the normalization replaced by its base change `Z`.
  have hC := Along.isCart_singleCart (K.C.cart u)
  let fP := P.bc u
  let g' : P.bch u ⟶ single Z := hC.vertLift (fP.rcomp K.g)
  have cm : fP.Comm (Along.singleCart (K.C.cart u)) g' K.g := hC.lcomp_vertLift _
  let F := Along.cone g' K.g fP (Along.singleCart (K.C.cart u)) cm
  have hF : F.IsCart := (isCart_bc P u).cone hC cm
  have e : u.pt (Sp.pt (RingHom.id ℂ)) = H.seat (H.loc s) := by
    show (Sp.map (H.loc s).toRingHom).pt (Sp.pt (RingHom.id ℂ)) = _
    rw [Sp.map_pt, Sp.toRingHom_pt, RingHom.id_comp]
    rfl
  obtain ⟨w, f⟩ := K.frame.mhs s (RingHom.id ℂ) F e hF
  -- The terms of `P` sit in degree `0`, those of the cone in degrees `0` and `1`.
  have hP : ∀ a, (P.bch u).deg a = 0 := by rintro ((a|a)|a) <;> rfl
  have hdeg : ∀ a, 0 ≤ (cone g').deg a := by
    rintro (a|a)
    · show (0 : ℤ) ≤ (P.bch u).deg a + 1
      rw [hP a]
      norm_num
    · exact le_rfl
  let p0 := Sp.pt (RingHom.id ℂ)
  let ι₀ := Cell.pullB p0 ℂ 1 (inCone g')
  have hδ := exact_δS_pullS (SFT.anFunctor p0) ℂ g' (show (0 : ℤ) + 1 = 1 by norm_num)
  -- Weight zero is the kernel of restriction to the normalization.
  have hW0 : (cone g').W (RingHom.id ℂ) ℂ 1 0 = LinearMap.ker ι₀ := by
    apply le_antisymm
    · intro x hx
      have h1 : ι₀ x ∈ ((cone g').W (RingHom.id ℂ) ℂ 1 0).map ι₀ := Submodule.mem_map_of_mem hx
      rw [map_W_pullB ℂ (RingHom.id ℂ) 1 (inCone g') 0,
        projective_W_bot (RingHom.id ℂ) ℂ Z (by norm_num : (0 : ℤ) < 1), inf_bot_eq] at h1
      exact LinearMap.mem_ker.mpr ((Submodule.mem_bot ℂ).mp h1)
    · intro x hx
      obtain ⟨y, rfl⟩ := (hδ x).mp (LinearMap.mem_ker.mp hx)
      have hy : y ∈ (P.bch u).W (RingHom.id ℂ) ℂ 0 0 := by
        rw [W_top_of_amp _ (RingHom.id ℂ) ℂ 0 0 0 (fun a => by rw [hP a]; norm_num) le_rfl]
        trivial
      have h1 := Submodule.mem_map_of_mem
        (f := δB p0 ℂ g' (show (0 : ℤ) + 1 = 1 by norm_num)) hy
      rw [map_W_δB ℂ (RingHom.id ℂ) g' _ 0] at h1
      exact h1.2
  -- Every class has weight at most one: lift its restriction by strictness.
  have hW1 : (cone g').W (RingHom.id ℂ) ℂ 1 1 = ⊤ := by
    apply top_unique
    intro x _
    have h1 : ι₀ x ∈ ((cone g').W (RingHom.id ℂ) ℂ 1 1).map ι₀ := by
      rw [map_W_pullB ℂ (RingHom.id ℂ) 1 (inCone g') 1,
        projective_W_top (RingHom.id ℂ) ℂ Z (le_refl (1 : ℤ)), inf_top_eq]
      exact LinearMap.mem_range_self _ _
    obtain ⟨x', hx', ex⟩ := h1
    have hd : x - x' ∈ (cone g').W (RingHom.id ℂ) ℂ 1 0 := by
      rw [hW0, LinearMap.mem_ker, map_sub, ex, sub_self]
    simpa using ((cone g').W (RingHom.id ℂ) ℂ 1 1).add_mem
      ((cone g').W_mono (RingHom.id ℂ) ℂ 1 (by norm_num : (0 : ℤ) ≤ 1) hd) hx'
  have hb : Function.Injective (betti (K.m.b s)) := by
    have hli := ((cone K.g).castBasis _ 1 ℚ ℂ (K.m.b s)).linearIndependent
    rw [show ⇑((cone K.g).castBasis _ 1 ℚ ℂ (K.m.b s)) =
        fun j => (cone K.g).castB _ 1 ℚ ℂ (K.m.b s j) from
      funext fun j => castBasis_apply _ _ _ _ _ _ j] at hli
    exact hli.fintypeLinearCombination_injective
  have inj : Function.Injective ((F.pullB ℂ 1 e).comp (betti (K.m.b s))) :=
    (hF.bijective_pullB ℂ 1 e).1.comp hb
  refine ⟨(w (-1)).trans ?_, (w 1).trans ?_, (f 0).trans ?_, (f 2).trans ?_, (w 0).trans ?_⟩
  · rw [W_bot_of_neg _ _ _ _ (by norm_num), Submodule.comap_bot, LinearMap.ker_eq_bot]
    exact inj
  · rw [hW1, Submodule.comap_top]
  · rw [F_eq_top _ _ _ le_rfl, Submodule.comap_top]
  · rw [F_eq_bot_of_lt _ _ _ (fun a => by have := hdeg a; omega), Submodule.comap_bot,
      LinearMap.ker_eq_bot]
    exact inj
  · rw [hW0]
    ext v
    simp only [Submodule.mem_comap, LinearMap.mem_ker, LinearMap.comp_apply]
    rw [(Along.comm_inCone g' K.g fP _ cm).pullB ℂ 1 e]
    exact map_eq_zero_iff _ (hC.bijective_pullB ℂ 1 e).1

end SectionConjecture.LogBound.PlaneAnchor.Relative.CentralCone

import SectionConjecture.LogBound.TraceCharts.TicketInstruction
import SectionConjecture.LogBound.TraceCharts.CuspRead

/-!
# One deformation of the joint algebra from the reads at every vertex

Trmark 397–425. A sheet algebra is the central fibre `E ⊗[r.D] r.E` of a room. A map out of it is
a map on `E` and a map on the room which agree on the rail (`SheetAlgebras.sheetLift`). The joint
algebra is the tensor product of the sheets over the cover. So one map on the cover and one map
on the room of every sheet, all agreeing on the rails, give one map on the joint algebra
(`SeedLines.AtOrder.exists_joint_hom`).

For the receiver, the map on each room is the run of the arc lift cut to right degree zero
(`RightFace.exists_face_cut`). It kills the rail `X`. The map on the cover is any map that has
only terms of right degree zero and there agrees with the arc run of the base series. Then the
reads at the cusp (`cusp_read_at`) and at the ordinary vertices (`ordinary_read_at`) put every
named room function into the ring `RightZero` with the two ticket values, and the seed bases are
room functions at any vertex of their seed. This gives an `IdempotentBridge`, so the two tickets
have the same raw shift (`SeedLines.raw_eq_of_reads`).
-/

set_option autoImplicit false

noncomputable section

namespace SectionConjecture.LogBound.TraceCharts

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems HodgeBounds PuiseuxBounds
open TorusCharts SAV AV Vertical MarkedCharts LevelTorsors Polynomial
open VolumeComparison Puiseux MovingGates
open scoped TensorProduct

/-! ### Maps out of a sheet algebra -/

namespace SheetAlgebras

variable {A G E : Type} [CommRing A] [Group G] [CommRing E]
  {C : PuncturedLineData A} {c : A} {base : A →+* E} {F : Torsor C.B G} {e : ℕ+}
  (r : Room c F e) (h : ClearOver C c base) {𝒮 : Type} [CommRing 𝒮]
  (ΦN : E →+* 𝒮) (ΦE : r.E →+* 𝒮)
  (hrail : ΦE.comp r.rail = ΦN.comp (eval₂RingHom base 0))

include hrail in
/-- A map on the room and a map on `E` agreeing on the rail agree on the base of the room,
through the central map. -/
theorem lift_compat : ΦE.comp (algebraMap r.D r.E) = ΦN.comp (central r h) := by
  refine IsLocalization.ringHom_ext (Submonoid.powers (shade C c e)) ?_
  rw [RingHom.comp_assoc, RingHom.comp_assoc, central_rail]
  exact hrail

/-- **A map out of the sheet algebra** from a map on `E` and a map on the room which agree on
the rail. -/
def sheetLift : Sheet r h →+* 𝒮 :=
  letI := (central r h).toAlgebra
  letI : Algebra r.D 𝒮 := (ΦN.comp (central r h)).toAlgebra
  (Algebra.TensorProduct.productMap (R := r.D) (A := E) (B := r.E) (S := 𝒮)
    { ΦN with commutes' := fun _ => rfl }
    { ΦE with commutes' := fun x => RingHom.congr_fun (lift_compat r h ΦN ΦE hrail) x }).toRingHom

theorem sheetLift_algebraMap (n : E) :
    sheetLift r h ΦN ΦE hrail (algebraMap E (Sheet r h) n) = ΦN n := by
  let _ := (central r h).toAlgebra
  let _ : Algebra r.D 𝒮 := (ΦN.comp (central r h)).toAlgebra
  change Algebra.TensorProduct.productMap (R := r.D) (A := E) (B := r.E) (S := 𝒮)
    { ΦN with commutes' := fun _ => rfl }
    { ΦE with commutes' := fun x => RingHom.congr_fun (lift_compat r h ΦN ΦE hrail) x }
    (n ⊗ₜ 1) = ΦN n
  rw [Algebra.TensorProduct.productMap_left_apply]
  rfl

theorem sheetLift_res (ζ : r.E) : sheetLift r h ΦN ΦE hrail (res r h ζ) = ΦE ζ := by
  let _ := (central r h).toAlgebra
  let _ : Algebra r.D 𝒮 := (ΦN.comp (central r h)).toAlgebra
  change Algebra.TensorProduct.productMap (R := r.D) (A := E) (B := r.E) (S := 𝒮)
    { ΦN with commutes' := fun _ => rfl }
    { ΦE with commutes' := fun x => RingHom.congr_fun (lift_compat r h ΦN ΦE hrail) x }
    (1 ⊗ₜ ζ) = ΦE ζ
  rw [Algebra.TensorProduct.productMap_right_apply]
  rfl

end SheetAlgebras

/-! ### The face of a room lift, with all its coefficients -/

namespace RightFace

open MvPowerSeries MarkedCharts.Sew PadicMatch LocalSplitting

variable {A B : Type}

/-- **The cut to right degree zero.** A regular map into Puiseux series, with every term of
nonzero right degree removed, is again a ring map. -/
theorem exists_cut [Fintype A] [Fintype B] {R : Type} [CommRing R] (f : R →+* Puiseux (A ⊕ B) qbar)
    (hf : ∀ y, ∀ i ∈ (f y).support, 0 ≤ i) :
    ∃ Φ : R →+* Puiseux (A ⊕ B) qbar, ∀ y i,
      (Φ y).coeff i = if ∀ j : B, i (.inr j) = 0 then (f y).coeff i else 0 := by
  obtain ⟨f₀, hf₀⟩ := exists_sew_comp f hf
  refine ⟨(sew (A ⊕ B) qbar).comp ((rescale (keepLeft (A := A) (B := B) (W := qbar))).comp f₀),
    fun y i => ?_⟩
  rw [← RingHom.congr_fun hf₀ y]
  exact coeff_sew_rescale (f₀ y) i

/-- A coefficient of nonzero right degree of a cut is zero. -/
theorem coeff_cut_eq_zero [Fintype B] {P Q : Puiseux (A ⊕ B) qbar} {i : A ⊕ B → ℤ}
    (hP : P.coeff i = if ∀ j : B, i (.inr j) = 0 then Q.coeff i else 0)
    (hi : ∃ j : B, i (.inr j) ≠ 0) : P.coeff i = 0 := by
  rw [hP]
  split_ifs with h
  · obtain ⟨j, hj⟩ := hi
    exact absurd (h j) hj
  · rfl

/-- An index of right degree zero is the extension of its left part by zero. -/
theorem eq_elim_of_right_zero {i : A ⊕ B → ℤ} (hi : ∀ j : B, i (.inr j) = 0) :
    i = Sum.elim (fun m => i (.inl m)) 0 :=
  funext fun j => by rcases j with m | m <;> simp [hi]

variable [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  {S : Bottom} {U : Coords S} {M : MarkedChart S} (L : M.RoomLift U)
  (s : Subst U.Var (A ⊕ B) qbar) (keep : none ∉ s.moved)

include keep in
/-- **The face of a room lift, coefficient by coefficient.** As `exists_face`, and every term
of nonzero right degree is zero. -/
theorem exists_face_cut {b : B} (hroot : s.ι none = .inr b) :
    ∃ Φ : L.r.E →+* Puiseux (A ⊕ B) qbar,
      (∀ x i, (Φ x).coeff i =
        if ∀ j : B, i (.inr j) = 0 then (s.run (sew U.Var qbar (L.δ x))).coeff i else 0) ∧
      (∀ x, ∀ i ∈ (Φ x).support, 0 ≤ i) ∧
      Φ (L.r.rail Polynomial.X) = 0 := by
  let f' := (L.runPass s keep).comp (algebraMap L.r.E L.r.M)
  have hf'eq (y : L.r.E) : f' y = s.run (sew U.Var qbar (L.δ y)) :=
    (show f' y = s.run (L.pass (algebraMap L.r.E L.r.M y)) from rfl).trans
      (congrArg s.run (L.pass_algebraMap y))
  have hf' (y : L.r.E) : ∀ i ∈ (f' y).support, 0 ≤ i := by
    rw [hf'eq]
    refine run_support_nonneg s fun i hi => ?_
    by_contra e
    exact hi (coeff_sew_of_not_nonneg _ e)
  obtain ⟨Φ, hc⟩ := exists_cut f' hf'
  refine ⟨Φ, fun y i => by rw [hc, hf'eq], fun y i hi => ?_, ?_⟩
  · have hi' : (Φ y).coeff i ≠ 0 := hi
    rw [hc] at hi'
    split_ifs at hi' with h
    · exact hf' y i hi'
    · exact absurd rfl hi'
  · refine HahnSeries.ext (funext fun i => ?_)
    rw [hc, HahnSeries.coeff_zero]
    split_ifs with hi
    · rw [hf'eq]
      change (s.run ((((sew U.Var qbar).comp L.δ).comp L.r.rail) Polynomial.X)).coeff i = 0
      rw [L.sew_comp_lift, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, Coords.zRoot,
        s.run_single_kept
          (fun i hi => Pi.single_eq_of_ne (fun (h : i = none) => keep (h ▸ hi)) _),
        HahnSeries.coeff_single_of_ne]
      intro e
      have h := hi b
      rw [e, ← hroot, s.rename_ι keep, Pi.single_eq_same] at h
      exact one_ne_zero h
    · rfl

end RightFace

/-! ### One map on the joint algebra -/

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  {G : AbVar k} {n N : ℕ} {V : Universal G n}
  {U : ScalarOpen V.family} {K L : Type} [Field K] [Field L]
  [Algebra (MvPolynomial (Fin n) U.C.R) K] [Algebra K L]
  {B : Centre U N K L} {σ : k →+* ℂ} {O : OriginChart G}
  {s : V.family.Normalized O} {ι : Type} {z : ι → O.R}

namespace SeedLines

variable {S : Type} {J I H : S → Type} {D : ∀ t, B.Paths (J t) (I t) (H t)}
  {C : (Centre.Paths.jointPaths D).OnCover s z σ} (a : SeedLines C)
  (F : ∀ t, SeedFrames (a.line t).cage.W)
  [Fintype S] (levels : S → ℕ)
  (e₀ : ℕ+) (he₀ : ∀ i, Nat.card (GL (F i).I (ZMod (2 ^ levels i))) ∣ e₀.val)
variable [DecidableEq S] [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]

local notation "Towers" => AtOrder.joint a F levels e₀ he₀
local notation "N₁" => C.P.Cover B.ring

/-- **One map on the joint algebra.** A map on the cover and a map on the room of every sheet,
agreeing on every rail, give one map on the joint algebra. It is the map on the cover on the
cover, and the map on the room on the named room functions. -/
theorem exists_joint_hom {𝒮 : Type} [CommRing 𝒮] (ΦN : N₁ →+* 𝒮)
    (ΦE : ∀ v : Σ t, J t, (AtOrder.room a F levels e₀ he₀ v).E →+* 𝒮)
    (hrail : ∀ v, (ΦE v).comp (AtOrder.room a F levels e₀ he₀ v).rail =
      ΦN.comp (eval₂RingHom (a.coverBase v.1) 0)) :
    ∃ Φ : Towers →+* 𝒮, (∀ n, Φ (algebraMap N₁ Towers n) = ΦN n) ∧
      ∀ v ζ, Φ (PiTensorProduct.singleAlgHom (R := N₁) (A := AtOrder.sheet a F levels e₀ he₀) v
        ((a.line v.1).seedRes (he₀ v.1) v.2 ζ)) = ΦE v ζ := by
  let _ : Algebra N₁ 𝒮 := ΦN.toAlgebra
  let f : ∀ v, AtOrder.sheet a F levels e₀ he₀ v →ₐ[N₁] 𝒮 := fun v =>
    { SheetAlgebras.sheetLift (AtOrder.room a F levels e₀ he₀ v) (a.clear F levels v) ΦN (ΦE v)
        (hrail v) with
      commutes' := SheetAlgebras.sheetLift_algebraMap _ _ ΦN (ΦE v) (hrail v) }
  refine ⟨(MarkingAlgebra.prodHom f).toRingHom, fun n => (MarkingAlgebra.prodHom f).commutes n,
    fun v ζ => ?_⟩
  change MarkingAlgebra.prodHom f _ = _
  exact (MarkingAlgebra.prodHom_single f v _).trans
    (SheetAlgebras.sheetLift_res _ _ ΦN (ΦE v) (hrail v) ζ)

omit [Fintype S] [∀ i, Fintype (J i)] in
/-- A seed base is the room function of its constant at any vertex of the seed. -/
theorem base_eq_single (t : S) (j : J t) (c : (a.line t).M.D.R) :
    algebraMap N₁ Towers (a.coverBase t c) =
      PiTensorProduct.singleAlgHom (R := N₁) (A := AtOrder.sheet a F levels e₀ he₀) ⟨t, j⟩
        ((a.line t).seedRes (he₀ t) j ((AtOrder.room a F levels e₀ he₀ ⟨t, j⟩).rail
          (Polynomial.C c))) := by
  have h := SheetAlgebras.res_rail (AtOrder.room a F levels e₀ he₀ ⟨t, j⟩)
    (a.clear F levels ⟨t, j⟩) (Polynomial.C c)
  rw [Polynomial.eval₂_C] at h
  exact ((PiTensorProduct.singleAlgHom (R := N₁) (A := AtOrder.sheet a F levels e₀ he₀)
    ⟨t, j⟩).commutes (a.coverBase t c)).symm.trans
      (congrArg (PiTensorProduct.singleAlgHom (R := N₁) (A := AtOrder.sheet a F levels e₀ he₀)
        ⟨t, j⟩) h.symm)

/-! ### The bridge from the reads at every vertex -/

section Reads

open Arith Specialize PadicMatch LocalSplitting

variable {A₁ B₁ : Type} [Fintype A₁] [Fintype B₁] [DecidableEq A₁] [DecidableEq B₁]
  {pl : Option Nat.Primes} (ω : qbar →+* completedAt pl) (a₀ : A₁ → completedAt pl)
  (x y : AtOrder.joint a F levels e₀ he₀ →+* qbar) (b₀ : S → ℕ) (h₀ : ∀ t, 1 ≤ b₀ t)
  (hb : ∀ t, b₀ t ≤ levels t)
  (s₁ : ∀ t, Subst ((a.line t).seedCoords (F t) (b₀ t)).Var (A₁ ⊕ B₁) qbar)
  (s₂ : ∀ t, Subst ((a.line t).seedCoords (F t) (b₀ t)).Var B₁ qbar)
  (b₁ : S → B₁ → completedAt pl)

local notation "sampled[" u ", " t ", " j "]" => SeedLine.seedSampledVertex (SeedLines.line a t)
  (he₀ t) j (h₀ t) (hb t) (AtOrder.base a F levels e₀ he₀ u)
  (AtOrder.point a F levels e₀ he₀ u (Sigma.mk t j))

set_option maxHeartbeats 400000 in
/-- **The bridge from the reads.** At every seed take the arc substitution `s₁ t` and the
common substitution `s₂ t` of the receiver, with the inputs of `cusp_read_at` and
`ordinary_read_at` at every named vertex for the sheets of `x` and `y`. Take a map on the cover
with only terms of right degree zero, which there agrees with the arc run of the base series at
`x`. If every seed has a vertex, the deformation of the joint algebra with the faces of the arc
lifts on the rooms joins `x` and `y`. -/
theorem exists_bridge_of_reads (hJ : ∀ t, Nonempty (J t))
    (hb₁ : ∀ t i, b₁ t i ≠ 0) (hm : ∀ t, (s₁ t).moved = (s₂ t).moved)
    (hι : ∀ t (i : ((a.line t).seedCoords (F t) (b₀ t)).Var), i ∉ (s₁ t).moved →
      (s₁ t).ι i = .inr ((s₂ t).ι i))
    (hn : ∀ t, none ∉ (s₁ t).moved)
    (conv : ∀ t j f, RunConv (s₁ t) ω (Sum.elim a₀ (b₁ t)) ((sampled[x, t, j]).1 f))
    (match₁ : ∀ t j f, spec ω a₀ ((s₁ t).run ((sampled[x, t, j]).1 f)) =
      up ω ((s₂ t).run ((sampled[y, t, j]).1 f)))
    (ΦN : N₁ →+* Puiseux (A₁ ⊕ B₁) qbar)
    (hcut : ∀ n (i : A₁ ⊕ B₁ → ℤ), (∃ j : B₁, i (.inr j) ≠ 0) → (ΦN n).coeff i = 0)
    (hbase : ∀ t (c : (a.line t).M.D.R) (m : A₁ → ℤ),
      (ΦN (a.coverBase t c)).coeff (Sum.elim m 0) =
        ((s₁ t).run (((a.line t).seedCoords (F t) (b₀ t)).baseSeries
          ((AtOrder.base a F levels e₀ he₀ x).comp (a.coverBase t)) c)).coeff (Sum.elim m 0)) :
    Nonempty (a.IdempotentBridge F levels e₀ he₀ (ω.comp x) (ω.comp y)) := by
  have hroot (t : S) : (s₁ t).ι none = .inr ((s₂ t).ι none) := hι t none (hn t)
  choose ΦE hΦE hreg hX using fun v : Σ t, J t =>
    RightFace.exists_face_cut ((a.line v.1).seedRoomLift (he₀ v.1) v.2 (h₀ v.1) (hb v.1)
      (AtOrder.base a F levels e₀ he₀ x) (AtOrder.point a F levels e₀ he₀ x v))
      (s₁ v.1) (hn v.1) (hroot v.1)
  have hrail (v : Σ t, J t) : (ΦE v).comp (AtOrder.room a F levels e₀ he₀ v).rail =
      ΦN.comp (eval₂RingHom (a.coverBase v.1) 0) := by
    -- the room types agree with those of the lifts only up to unfolding, so no `rw` here
    refine Polynomial.ringHom_ext (fun c => ?_) ?_
    · refine Eq.trans ?_ (congrArg ΦN (Polynomial.eval₂_C _ _)).symm
      refine HahnSeries.ext (funext fun i => ?_)
      by_cases hi : ∀ j : B₁, i (.inr j) = 0
      · obtain ⟨m, rfl⟩ : ∃ m : A₁ → ℤ, i = Sum.elim m 0 := ⟨_, RightFace.eq_elim_of_right_zero hi⟩
        have hs := RingHom.congr_fun ((a.line v.1).seedRoomLift (he₀ v.1) v.2 (h₀ v.1) (hb v.1)
          (AtOrder.base a F levels e₀ he₀ x) (AtOrder.point a F levels e₀ he₀ x v)).sew_comp_lift
          (Polynomial.C c)
        refine ((hΦE v _ _).trans (ite_eq_left hi)).trans (Eq.trans ?_ (hbase v.1 c m).symm)
        refine (congrArg (fun P => ((s₁ v.1).run P).coeff (Sum.elim m 0)) hs).trans ?_
        exact congrArg (fun P => ((s₁ v.1).run P).coeff (Sum.elim m 0)) (Polynomial.eval₂_C _ _)
      · push Not at hi
        exact (RightFace.coeff_cut_eq_zero (hΦE v _ i) hi).trans (hcut _ i hi).symm
    · refine Eq.trans ?_ (congrArg ΦN (Polynomial.eval₂_X _ _)).symm
      exact (hX v).trans (map_zero ΦN).symm
  obtain ⟨Φ, hΦN, hΦ⟩ := a.exists_joint_hom F levels e₀ he₀ ΦN ΦE hrail
  have room (v : Σ t, J t) (ζ : (AtOrder.room a F levels e₀ he₀ v).E) :
      ∃ h : ΦE v ζ ∈ RightZero ω a₀,
        atOrigin ω a₀ ⟨_, h⟩ = ω (x (PiTensorProduct.singleAlgHom (R := N₁)
          (A := AtOrder.sheet a F levels e₀ he₀) v ((a.line v.1).seedRes (he₀ v.1) v.2 ζ))) ∧
        rightZero ω a₀ ⟨_, h⟩ = ω (y (PiTensorProduct.singleAlgHom (R := N₁)
          (A := AtOrder.sheet a F levels e₀ he₀) v ((a.line v.1).seedRes (he₀ v.1) v.2 ζ))) := by
    obtain ⟨t, j⟩ := v
    have heq (m : A₁ → ℤ) : (ΦE ⟨t, j⟩ ζ).coeff (Sum.elim m 0) =
        ((s₁ t).run (sew _ qbar (((a.line t).seedRoomLift (he₀ t) j (h₀ t) (hb t)
          (AtOrder.base a F levels e₀ he₀ x)
          (AtOrder.point a F levels e₀ he₀ x ⟨t, j⟩)).δ ζ))).coeff (Sum.elim m 0) := by
      have hz : ∀ j : B₁, (Sum.elim m 0 : A₁ ⊕ B₁ → ℤ) (.inr j) = 0 := fun _ => rfl
      exact (hΦE ⟨t, j⟩ ζ (Sum.elim m 0)).trans (ite_eq_left hz)
    by_cases hc : (a.line t).M.centre j ∈ (a.line t).M.line.holes
    · exact (a.line t).cusp_read_at (he₀ t) j (h₀ t) (hb t) _ _
        (AtOrder.point a F levels e₀ he₀ x ⟨t, j⟩) (AtOrder.point a F levels e₀ he₀ y ⟨t, j⟩)
        ω a₀ (s₁ t) (s₂ t) hc (hb₁ t) (hm t) (hι t) (hn t) (conv t j) (match₁ t j) ζ _
        (hreg ⟨t, j⟩ ζ) heq
    · exact (a.line t).ordinary_read_at (he₀ t) j (h₀ t) (hb t) _ _
        (AtOrder.point a F levels e₀ he₀ x ⟨t, j⟩) (AtOrder.point a F levels e₀ he₀ y ⟨t, j⟩)
        ω a₀ (s₁ t) (s₂ t) hc (hι t) (hn t) (conv t j) (match₁ t j) ζ _
        (hreg ⟨t, j⟩ ζ) heq
  have : IsDomain (Puiseux (A₁ ⊕ B₁) qbar) := CompositeHeights.coreDomain _ _
  refine ⟨{
    𝒮 := Puiseux (A₁ ⊕ B₁) qbar
    Φ := Φ
    R₀ := RightZero ω a₀
    idem := fun e _ he => by
      have h : e * (e - 1) = 0 := by rw [mul_sub, mul_one, he.eq, sub_self]
      rcases mul_eq_zero.mp h with h | h
      · exact Or.inl h
      · exact Or.inr (sub_eq_zero.mp h)
    sA := atOrigin ω a₀
    sC := rightZero ω a₀
    gen := ?_ }⟩
  -- stated for any `r` equal to the generator, so that the generators of `gens` (written with
  -- `RingHom.comp`) match it without unfolding `singleAlgHom`
  have single (v : Σ t, J t) (ζ : (AtOrder.room a F levels e₀ he₀ v).E) (r : Towers)
      (hr : r = PiTensorProduct.singleAlgHom (R := N₁) (A := AtOrder.sheet a F levels e₀ he₀) v
        ((a.line v.1).seedRes (he₀ v.1) v.2 ζ)) :
      ∃ h : Φ r ∈ RightZero ω a₀, atOrigin ω a₀ ⟨_, h⟩ = (ω.comp x) r ∧
        rightZero ω a₀ ⟨_, h⟩ = (ω.comp y) r := by
    subst hr
    rw [hΦ v ζ]
    exact room v ζ
  rintro r (hr | hr)
  · obtain ⟨t, hr⟩ := Set.mem_iUnion.mp hr
    obtain ⟨c, rfl⟩ := Set.mem_range.mp hr
    obtain ⟨j⟩ := hJ t
    rw [RingHom.comp_apply, a.base_eq_single F levels e₀ he₀ t j c]
    exact single ⟨t, j⟩ _ _ rfl
  · obtain ⟨v, hr⟩ := Set.mem_iUnion.mp hr
    obtain ⟨ζ, rfl⟩ := Set.mem_range.mp hr
    exact single v ζ _ (RingHom.comp_apply _ _ _)

/-- **Equal raw shifts from the reads.** Under the hypotheses of `exists_bridge_of_reads`, every
ticket instruction gives the same raw shift on `x` and on `y`. -/
theorem raw_eq_of_reads (hJ : ∀ t, Nonempty (J t))
    (hb₁ : ∀ t i, b₁ t i ≠ 0) (hm : ∀ t, (s₁ t).moved = (s₂ t).moved)
    (hι : ∀ t (i : ((a.line t).seedCoords (F t) (b₀ t)).Var), i ∉ (s₁ t).moved →
      (s₁ t).ι i = .inr ((s₂ t).ι i))
    (hn : ∀ t, none ∉ (s₁ t).moved)
    (conv : ∀ t j f, RunConv (s₁ t) ω (Sum.elim a₀ (b₁ t)) ((sampled[x, t, j]).1 f))
    (match₁ : ∀ t j f, spec ω a₀ ((s₁ t).run ((sampled[x, t, j]).1 f)) =
      up ω ((s₂ t).run ((sampled[y, t, j]).1 f)))
    (ΦN : N₁ →+* Puiseux (A₁ ⊕ B₁) qbar)
    (hcut : ∀ n (i : A₁ ⊕ B₁ → ℤ), (∃ j : B₁, i (.inr j) ≠ 0) → (ΦN n).coeff i = 0)
    (hbase : ∀ t (c : (a.line t).M.D.R) (m : A₁ → ℤ),
      (ΦN (a.coverBase t c)).coeff (Sum.elim m 0) =
        ((s₁ t).run (((a.line t).seedCoords (F t) (b₀ t)).baseSeries
          ((AtOrder.base a F levels e₀ he₀ x).comp (a.coverBase t)) c)).coeff (Sum.elim m 0))
    (instr : a.TicketInstruction F levels e₀ he₀) :
    instr.shift.raw x = instr.shift.raw y := by
  obtain ⟨β⟩ := a.exists_bridge_of_reads F levels e₀ he₀ ω a₀ x y b₀ h₀ hb s₁ s₂ b₁ hJ hb₁ hm
    hι hn conv match₁ ΦN hcut hbase
  exact IdempotentBridge.raw_eq_comp ω β instr

end Reads

end SeedLines

end SectionConjecture.LogBound.TraceCharts

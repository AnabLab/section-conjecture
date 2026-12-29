import SectionConjecture.LogBound.PlaneAnchor.CentralKernel
import SectionConjecture.LogBound.PlaneAnchor.CentralIndependence
import SectionConjecture.LogBound.PlaneAnchor.ReturnRows
import SectionConjecture.LogBound.PlaneAnchor.CentralFormsLift

/-!
# The central de Rham comparison for the labelled pencil

Prefix II of #3672. Choose one denominator on the base of the pointed
projection. On every allowed restriction the kernel of the non-tree
residues maps onto the reduced incidence cohomology. The inverse
matrix gives the central inclusion before choosing the return paths.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative

open AlgebraicGeometry CategoryTheory Matrix MvPolynomial Module PlaneEquation PlaneTest
open OAI.NumberTheory.Transcendence Cell PeriodBounds MarkedSystems GeometricFamilies Geo
open IncidenceSpread PeriodBounds.FlagInterpolation LimitWeight

variable {H J : Hall} {s₀ : H.Mark} {S : PlaneSpread H.A (H.loc s₀).toRingHom}
  {d : ℕ} {W : S.Source d}

namespace PlaneSpread.Source

/-- Keep the affine chart and the basis of the simultaneous kernel
through the same restriction. No periods or pinches are inputs. -/
def Prepared (r : W.Restriction J) : Prop :=
  ∀ {B : Type} [Fintype B] [DecidableEq B] [DecidableEq S.o] [DecidableEq S.a]
    (e : Rows S B ≃ FrameLabels d),
    ∃ (_ : AffinePart (r.face e)) (κ : Type) (_fin : Fintype κ), Nonempty (Numerators (r.face e) κ)

/-- Spread the finite chart and the kernel with its low subspace.
Use the joining-line count including the tree attachment, then the
Jacobian ideal at the ordinary double points. Split the residue
matrix and the projection to high coordinates at the generic point.
Clear the denominators of the two splittings and of the polynomial
identities before the final restriction. -/
theorem prepare (W : S.Source d) (gen : Function.Injective (H.eval s₀)) :
    ∃ a : H.A, H.eval s₀ a ≠ 0 ∧
      ∀ {J : Hall} (r : W.Restriction J), IsUnit (r.p.ψ a) → Prepared r := by
  classical
  let : IsDomain H.A := Function.Injective.isDomain (H.eval s₀) gen
  let K := FractionRing H.A
  let φ := algebraMap H.A K
  have htop : IsUnit (infinityTest (φ ∘ W.a)) := by
    rw [← map_infinityTest, isUnit_iff_ne_zero]
    have ne : H.eval s₀ (infinityTest W.a) ≠ 0 := by
      rw [map_infinityTest]
      exact (infinity_cut W.hd _ (homogeneous _)).mpr
        ⟨W.node.monic.trans_ne one_ne_zero, W.node.infinity⟩
    exact fun h => ne (by
      rw [IsFractionRing.injective H.A K (h.trans (map_zero φ).symm), map_zero])
  obtain ⟨m, ⟨F⟩⟩ := Adjoint.residue_frame (W.nodeMatrix φ htop) (lowLabels d)
  have hrep (k : Fin m) := W.generic_representative gen (W.enough_attachments gen)
    htop (F.W.col k) (by
      ext i
      change (W.nodeMatrix φ htop * F.W) i k = 0
      rw [F.vanish]
      rfl)
  choose P Q D eqn using hrep
  let b : W.KernelData φ htop m := ⟨F, P, Q, D, eqn⟩
  obtain ⟨u, hu, hu'⟩ := W.kernel_away gen b
  obtain ⟨v, hv, hv'⟩ := W.finite_chart gen
  refine ⟨u * v, by rw [map_mul]; exact mul_ne_zero hu hv, ?_⟩
  intro J r h
  rw [map_mul, IsUnit.mul_iff] at h
  obtain ⟨Z⟩ := hu' r h.1
  intro B _ _ _ _ e
  obtain ⟨U⟩ := hv' r h.2 e
  exact ⟨U, Fin m, inferInstance, W.kernel_numerators r Z e⟩

variable (r : W.Restriction J) {B : Type} [Fintype B] [DecidableEq B]
  [DecidableEq S.o] [DecidableEq S.a] (e : Rows S B ≃ FrameLabels d)
  (M : r.I.Marked) (U : AffinePart (r.face e)) {κ : Type} [Fintype κ]
  (Z : Numerators (r.face e) κ)

/-- Extend the forms to the proper curve by the second plane chart.
On the low columns the extension is regular with zero boundary,
so it represents F¹. On the other columns lift the underlying
class and correct its restriction by the connecting homomorphism
from the unchanged marked source. -/
theorem realize [Geo.Comparison] :
    ∃ T : Matrix M.c κ J.A, Realizes M U Z T := by
  exact realize_forms r e M U Z

/-- An exact affine form yields a primitive with
equal values on the two branches of each self-node, and a common
value at every attachment. Extend it constantly to the line and
descend through the finite plane projection.
The tangent derivative of the descended polynomial is the numerator
modulo the plane equation, so adjoint independence kills the vector. -/
theorem independent [Geo.Comparison] (T : Matrix M.c κ J.A)
    (h : Realizes M U Z T) (s : J.Mark) :
    Function.Injective (T.map (J.eval s)).mulVec :=
  independent_of_affine r e M U Z T h s

end PlaneSpread.Source

namespace IncidenceSpread

variable {I : IncidenceSpread H} {o a B : Type} [Fintype B] [Fintype o] [Fintype a]
  [DecidableEq B] [DecidableEq o] [DecidableEq a]
  {Y : I.Face o a B} {M : I.Marked} {U : AffinePart Y} {κ : Type} [Fintype κ]
  {Z : Numerators Y κ} {T : Matrix M.c κ H.A}

local notation "G" => ((o ⊕ a) ⊕ Unit)
local notation "N" => (G ⊕ B ⊕ G)

/-- The rank condition follows from one system of geometric paths.
Only the rational collapse and the central monodromy enter here. -/
theorem Paths.size {s : H.Mark} {p : G → ℤ} {A : Matrix N M.c ℚ}
    {eo : o → (SFT.base (Sp H.A) ⟶ I.O)} {ea : a → (SFT.base (Sp H.A) ⟶ I.A)}
    {view : I.Z.pt (H.seat (H.loc s)) → (PSpace (Fin 3)).pt ℂ}
    (paths : Paths (B := B) M eo ea s view p A) :
    Fintype.card N = Fintype.card M.c + Fintype.card G := by
  have hi : Function.Injective A.mulVecLin := paths.inj
  have hn := (Smoothing.logRows_spec (J := B) p).2.1
  unfold Matrix.rank at hn
  have h := (Smoothing.logRows B p).mulVecLin.finrank_range_add_finrank_ker
  rw [hn, ← paths.exactRows, LinearMap.finrank_range_of_inj hi, Module.finrank_pi,
    Module.finrank_pi] at h
  exact h.symm.trans (Nat.add_comm _ _)

section Helpers

omit [DecidableEq B] [DecidableEq o] [DecidableEq a]

/-- The residues at the nodes are linear in the coefficients of the columns. -/
private theorem residue_eq_sum (Y : I.Face o a B) (s : H.Mark) (i : G) (v : N → ℂ) :
    Y.residue s i v = ∑ l, v l * eval (Y.node s i) (Y.col s l) := by
  simp [Face.residue, map_sum]

private theorem residue_mulVec (Y : I.Face o a B) (s : H.Mark) (i : G) {ι : Type}
    [Fintype ι] (A : Matrix N ι ℂ) (y : ι → ℂ) :
    Y.residue s i (A *ᵥ y) = ∑ j, y j * Y.residue s i (A.col j) := by
  simp only [residue_eq_sum, Matrix.mulVec, dotProduct, Matrix.col_apply, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end Helpers

/-- The residue bound: the numerators span the residue kernel, which has dimension at
least `card N - card G`, and an injective coordinate matrix has at most as many columns
as rows. -/
private theorem card_columns (Z : Numerators Y κ) {c : Type} [Fintype c]
    {T : Matrix c κ H.A} (inj : ∀ s, Function.Injective (T.map (H.eval s)).mulVec)
    (size : Fintype.card N = Fintype.card c + Fintype.card G) :
    Fintype.card κ = Fintype.card c := by
  classical
  let R : (N → ℂ) →ₗ[ℂ] G → ℂ :=
    (Matrix.of fun i l => eval (Y.node H.zero i) (Y.col H.zero l)).mulVecLin
  have hR : ∀ v i, R v i = Y.residue H.zero i v := fun v i => by
    simp [R, residue_eq_sum, Matrix.mulVec, dotProduct, mul_comm]
  have hker : LinearMap.ker R = LinearMap.range (Z.W.map (H.eval H.zero)).mulVecLin := by
    apply le_antisymm
    · intro v hv
      obtain ⟨y, hy⟩ := Z.span H.zero v fun i => by
        rw [← hR, LinearMap.mem_ker.mp hv, Pi.zero_apply]
      exact ⟨y, hy⟩
    · rintro _ ⟨y, rfl⟩
      refine LinearMap.mem_ker.mpr (funext fun i => ?_)
      rw [hR, Matrix.mulVecLin_apply, residue_mulVec]
      simp [Z.vanish]
  have h1 := R.finrank_range_add_finrank_ker
  have h2 : finrank ℂ (LinearMap.range R) ≤ Fintype.card G :=
    (Submodule.finrank_le _).trans (finrank_fintype_fun_eq_card ℂ).le
  have h3 := LinearMap.finrank_range_of_inj (f := (Z.W.map (H.eval H.zero)).mulVecLin)
    (Z.inj H.zero)
  have h4 := LinearMap.finrank_le_finrank_of_injective
    (f := (T.map (H.eval H.zero)).mulVecLin) (inj H.zero)
  rw [hker, h3] at h1
  simp only [finrank_fintype_fun_eq_card] at h1 h4
  omega

/-- A matrix over the Hall with as many columns as rows which is injective at every
mark is invertible: test its determinant on all complex marks. -/
private theorem exists_inverse [DecidableEq κ] {c : Type} [Fintype c] [DecidableEq c]
    {T : Matrix c κ H.A}
    (inj : ∀ s, Function.Injective (T.map (H.eval s)).mulVec)
    (card : Fintype.card κ = Fintype.card c) :
    ∃ T' : Matrix κ c H.A, T * T' = 1 ∧ T' * T = 1 := by
  classical
  let : GeometricPeriods.Tin := GeometricPeriods.Tin.holds
  let e : κ ≃ c := Fintype.equivOfCardEq card
  let S : Matrix c c H.A := T.submatrix id e.symm
  have hS : IsUnit S := by
    refine GeometricPeriods.Tin.matrix_unit (H := H) none fun s => ?_
    show IsUnit (S.map (H.eval s))
    rw [← Matrix.mulVec_injective_iff_isUnit, ← Matrix.submatrix_map]
    intro v w hvw
    simp only [Matrix.submatrix_mulVec_equiv, Equiv.symm_symm, Function.comp_id] at hvw
    have hvw' := inj s hvw
    funext i
    simpa using congrFun hvw' (e.symm i)
  have hdet := (Matrix.isUnit_iff_isUnit_det S).mp hS
  have hT : T = S.submatrix id e := by
    ext i j
    simp [S]
  refine ⟨S⁻¹.submatrix e id, ?_, ?_⟩
  · rw [hT, Matrix.submatrix_mul_equiv S S⁻¹ id e id, Matrix.mul_nonsing_inv _ hdet]
    exact Matrix.submatrix_id_id _
  · have h := Matrix.submatrix_mul_equiv S⁻¹ S e (Equiv.refl c) e
    rw [Equiv.coe_refl] at h
    rw [hT, h, Matrix.nonsing_inv_mul _ hdet, Matrix.submatrix_one_equiv]

section Represents

omit [DecidableEq B] [DecidableEq o] [DecidableEq a]

/-- The one-form `P dx + Q dy` on the affine part. -/
private def AffinePart.form (U : AffinePart Y) (P Q : MvPolynomial (Fin 2) H.A) :
    (LogFam.rd (Sp.adj U.V.π)).cdga.Piece 1 :=
  PlaneTest.planeEval U.V U.x U.y P • (LogFam.rd (Sp.adj U.V.π)).dx₁ U.x +
    PlaneTest.planeEval U.V U.x U.y Q • (LogFam.rd (Sp.adj U.V.π)).dx₁ U.y

/-- The cochain of the cone which `AffinePart.Represents` attaches to `P dx + Q dy`. -/
private def AffinePart.cocycle (U : AffinePart Y) (P Q : MvPolynomial (Fin 2) H.A) :
    ((Cell.cone U.g).coh (NΓ H.A)).E 1 :=
  (Cell.eCone (NΓ H.A) U.g 1).symm
    (Cx.fiber.mk ((cohSingleIso (NΓ H.A) U.V).inv.f 1 ((toNΓ U.V).f 1 (U.form P Q))) 0)

private theorem AffinePart.represents_iff (U : AffinePart Y) {P Q : MvPolynomial (Fin 2) H.A}
    {z : (Cell.cone I.cone).HN 1} :
    U.Represents P Q z ↔ ((Cell.cone U.g).coh (NΓ H.A)).Cycle (U.cocycle P Q) ∧
      Cell.pullN 1 (coneMap U.g I.cone (𝟙 _) (singleMap U.j) U.sq) z =
        ((Cell.cone U.g).cohNat (Ninto H.A)).H 1
          (((Cell.cone U.g).coh (NΓ H.A)).cl (U.cocycle P Q)) :=
  Iff.rfl

private theorem AffinePart.form_add_smul (U : AffinePart Y) (c : H.A)
    (P Q P' Q' : MvPolynomial (Fin 2) H.A) :
    U.form (c • P + P') (c • Q + Q') = Sp.adj U.V.π c • U.form P Q + U.form P' Q' := by
  simp only [AffinePart.form, MvPolynomial.smul_eq_C_mul, map_add, map_mul,
    PlaneTest.planeEval, MvPolynomial.eval₂Hom_C, add_smul, mul_smul, smul_add]
  abel

private theorem AffinePart.cocycle_inl (U : AffinePart Y) (P Q : MvPolynomial (Fin 2) H.A)
    (b) (q : ℤ) : (U.cocycle P Q).val (Sum.inl b) q = 0 :=
  rfl

private theorem AffinePart.cocycle_inr (U : AffinePart Y) (P Q : MvPolynomial (Fin 2) H.A)
    (b) (q : ℤ) : (U.cocycle P Q).val (Sum.inr b) q =
      ((cohSingleIso (NΓ H.A) U.V).inv.f 1 ((toNΓ U.V).f 1 (U.form P Q))).val b q :=
  rfl

private theorem AffinePart.cocycle_add_smul (U : AffinePart Y) (c : H.A)
    (P Q P' Q' : MvPolynomial (Fin 2) H.A) :
    U.cocycle (c • P + P') (c • Q + Q') = c • U.cocycle P Q + U.cocycle P' Q' := by
  have hinv := Cx.linear_iso_inv (cohSingleIso (NΓ H.A) U.V)
    (cohSingleIso_linear (NΓ H.A) H.A U.V)
  have hα : (cohSingleIso (NΓ H.A) U.V).inv.f 1
      ((toNΓ U.V).f 1 (U.form (c • P + P') (c • Q + Q'))) =
      c • (cohSingleIso (NΓ H.A) U.V).inv.f 1 ((toNΓ U.V).f 1 (U.form P Q)) +
        (cohSingleIso (NΓ H.A) U.V).inv.f 1 ((toNΓ U.V).f 1 (U.form P' Q')) := by
    rw [U.form_add_smul, map_add, toNΓ_smul, map_add, hinv.map_smul]
  ext b q
  rcases b with b | b
  · simp only [Cell.val_add, Cell.val_smul, AffinePart.cocycle_inl, smul_zero, add_zero]
  · simp only [Cell.val_add, Cell.val_smul, AffinePart.cocycle_inr, hα]

private theorem AffinePart.cocycle_zero (U : AffinePart Y) : U.cocycle 0 0 = 0 := by
  have h := U.cocycle_add_smul 1 0 0 0 0
  simp only [smul_zero, add_zero, one_smul] at h
  simpa using h

private theorem AffinePart.represents_zero (U : AffinePart Y) : U.Represents 0 0 0 := by
  rw [U.represents_iff, U.cocycle_zero]
  simp

private theorem AffinePart.represents_add_smul (U : AffinePart Y) (c : H.A)
    {P Q P' Q' : MvPolynomial (Fin 2) H.A} {z z' : (Cell.cone I.cone).HN 1}
    (h : U.Represents P Q z) (h' : U.Represents P' Q' z') :
    U.Represents (c • P + P') (c • Q + Q') (c • z + z') := by
  rw [U.represents_iff] at h h' ⊢
  rw [U.cocycle_add_smul]
  have hl := cohNat_linear (A := Cell.cone U.g) (Ninto_linear (K := H.A))
  refine ⟨(h.1.smul c).add h'.1, ?_⟩
  rw [map_add, map_smul, h.2, h'.2, Cx.cl_add (h.1.smul c) h'.1, Cx.cl_smul c h.1, map_add,
    hl.H_smul]

/-- Affine representatives recombine linearly over the Hall. -/
private theorem AffinePart.represents_sum (U : AffinePart Y) {ι : Type} [Fintype ι]
    (c : ι → H.A) {P Q : ι → MvPolynomial (Fin 2) H.A} {z : ι → (Cell.cone I.cone).HN 1}
    (h : ∀ j, U.Represents (P j) (Q j) (z j)) :
    U.Represents (∑ j, c j • P j) (∑ j, c j • Q j) (∑ j, c j • z j) := by
  classical
  suffices ∀ t : Finset ι,
      U.Represents (∑ j ∈ t, c j • P j) (∑ j ∈ t, c j • Q j) (∑ j ∈ t, c j • z j) from
    this Finset.univ
  intro t
  induction t using Finset.induction_on with
  | empty => simpa using U.represents_zero
  | insert j t hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, Finset.sum_insert hj]
    exact U.represents_add_smul (c j) (h j) ih

end Represents

/-- Invert the coordinate matrix on the Hall. The residue bound forces
the matrix square. Test its determinant on all complex marks. Recombine
the affine representatives by the inverse and use the adapted basis
property for F¹. -/
theorem reindex_columns (h : Realizes M U Z T)
    (inj : ∀ s, Function.Injective (T.map (H.eval s)).mulVec)
    (size : Fintype.card N = Fintype.card M.c + Fintype.card G) :
    ∃ K : Matrix N M.c H.A,
      (∀ s i k, Y.residue s i ((K.map (H.eval s)).col k) = 0) ∧
      (∀ s v, (∀ i, Y.residue s i v = 0) → ∃ y, K.map (H.eval s) *ᵥ y = v) ∧
      (∀ s v, K.map (H.eval s) *ᵥ v ∈ std (regularDegrees Y.low) 1 →
        (M.C₀.P s).val *ᵥ v ∈ (M.C₀.fiber s).F 1) ∧
      ∀ k, ∃ P Q D : MvPolynomial (Fin 2) H.A, U.Represents P Q (M.D k) ∧
        ∀ s, (∑ l : N, MvPolynomial.C ((K.map (H.eval s)) l k) * Y.col s l) =
          MvPolynomial.map (H.eval s) P * pderiv 1 (Y.f s) -
          MvPolynomial.map (H.eval s) Q * pderiv 0 (Y.f s) +
          MvPolynomial.map (H.eval s) D * Y.f s ∧
          ∀ z : ℂ, eval ![z, 0] (MvPolynomial.map (H.eval s) P) = 0 := by
  classical
  obtain ⟨T', hTT', hT'T⟩ := exists_inverse inj (card_columns Z inj size)
  have ev₁ : ∀ s, T.map (H.eval s) * T'.map (H.eval s) = 1 := fun s => by
    rw [← Matrix.map_mul, hTT', Matrix.map_one _ (map_zero _) (map_one _)]
  have ev₂ : ∀ s, T'.map (H.eval s) * T.map (H.eval s) = 1 := fun s => by
    rw [← Matrix.map_mul, hT'T, Matrix.map_one _ (map_zero _) (map_one _)]
  refine ⟨Z.W * T', fun s i k => ?_, fun s v hv => ?_, fun s v hv => ?_, fun k => ?_⟩
  · have hcol : ((Z.W * T').map (H.eval s)).col k =
        Z.W.map (H.eval s) *ᵥ (T'.map (H.eval s)).col k := by
      ext l
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    rw [hcol, residue_mulVec]
    simp [Z.vanish]
  · obtain ⟨y, hy⟩ := Z.span s v hv
    refine ⟨T.map (H.eval s) *ᵥ y, ?_⟩
    rw [Matrix.map_mul, Matrix.mulVec_mulVec, Matrix.mul_assoc, ev₂, Matrix.mul_one, hy]
  · rw [Matrix.map_mul, ← Matrix.mulVec_mulVec, Z.adapted] at hv
    have hv' : v = T.map (H.eval s) *ᵥ (T'.map (H.eval s) *ᵥ v) := by
      rw [Matrix.mulVec_mulVec, ev₁, Matrix.one_mulVec]
    have hsum : T.map (H.eval s) *ᵥ (T'.map (H.eval s) *ᵥ v) =
        ∑ j, (T'.map (H.eval s) *ᵥ v) j • (T.map (H.eval s)).col j := by
      ext i
      simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
    rw [hv', hsum, Matrix.mulVec_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [Matrix.mulVec_smul]
    by_cases hj : j ∈ Z.low
    · exact Submodule.smul_mem _ _ (h.low s j hj)
    · rw [hv j hj, zero_smul]
      exact Submodule.zero_mem _
  · refine ⟨∑ j, MvPolynomial.C (T' j k) * Z.P j, ∑ j, MvPolynomial.C (T' j k) * Z.Q j,
      ∑ j, MvPolynomial.C (T' j k) * Z.D j, ?_, fun s => ⟨?_, fun z => ?_⟩⟩
    · have h1 : ∑ j, T' j k • T.col j = Pi.single k 1 := by
        ext i
        have hik := congrFun (congrFun hTT' i) k
        rw [Matrix.mul_apply] at hik
        rw [Finset.sum_apply]
        simp only [Pi.smul_apply, Matrix.col_apply, smul_eq_mul, mul_comm (T' _ k)]
        rw [hik, Matrix.one_apply, Pi.single_apply]
      have hD : ∑ j, T' j k • M.D.equivFun.symm (T.col j) = M.D k := by
        calc ∑ j, T' j k • M.D.equivFun.symm (T.col j)
            = M.D.equivFun.symm (∑ j, T' j k • T.col j) := by
              rw [map_sum]
              simp only [map_smul]
          _ = M.D k := by
              rw [h1, Basis.equivFun_symm_apply]
              simp [Pi.single_apply]
      simp only [← MvPolynomial.smul_eq_C_mul]
      rw [← hD]
      exact U.represents_sum (fun j => T' j k) h.rep
    · have key : (∑ l : N, MvPolynomial.C (((Z.W * T').map (H.eval s)) l k) * Y.col s l) =
          ∑ j, MvPolynomial.C (H.eval s (T' j k)) *
            ∑ l, MvPolynomial.C (H.eval s (Z.W l j)) * Y.col s l := by
        simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul, Finset.sum_mul,
          Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      rw [key]
      simp only [Z.eqn s, map_sum, map_mul, MvPolynomial.map_C, Finset.sum_mul, mul_add,
        mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc]
    · simp [map_sum, Z.line s _ z]

open SFT Analytic
open SectionConjecture.LogBound.AbelianPanel.TwoMarks
/-- Pull back along the same two marked points on the affine open.
Use the component, self-node and joining versions of the row formula.
Identify the specialized one-form on the reversed path in the two
affine coordinates, using equality in the interior for the derivatives.
Only the cochain with the zero boundary is used in this comparison. -/
theorem represent_signed [Geo.Comparison] {P Q : MvPolynomial (Fin 2) H.A} {k : M.c}
    (h : U.Represents P Q (M.D k)) (s : H.Mark)
    (p : G → ℤ) (A : Matrix N M.c ℚ)
    (paths : Paths (B := B) M Y.eo Y.ea s (Y.view s) p A) (t : B ⊕ G) :
    Signed M s k (A (.inr t)) ((paths.ret t).integral
      (MvPolynomial.map (H.eval s) P) (MvPolynomial.map (H.eval s) Q)) := by
  have lift := Return.lift_affine (H := H) (I := I) (s := s) (Y := Y) U (paths.ret t)
  obtain ⟨L⟩ := lift
  have hr := Paths.return_reading (H := H) (I := I) (s := s) (Y := Y)
    (M := M) (U := U) (A := A) (p := p) joining_path_value paths t L
  obtain ⟨i, e, read⟩ := hr
  have hh := AffinePart.Represents.on_lift (s := s) (Y := Y) (r := paths.ret t)
    (P := P) (Q := Q) (z := M.D k) (U := U) h L i e
  have hz := Return.Lift.integrate (s := s) (Y := Y) (r := paths.ret t) (U := U) L P Q
  let f := coneMap U.g I.cone (𝟙 _) (singleMap U.j) U.sq
  let g := Along.cone (diff L.x) U.g i (Along.singleCart L.c) e
  unfold Signed
  refine ⟨L.X, L.smoothX, L.x, Cell.cone U.g, f, g, L.p, L.form P Q, 0, L.F, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact read
  · exact hh.1
  · with_reducible exact hh.2
  · simp only [map_zero, Analytic.Form.value_zero]
  · exact L.smooth
  · exact L.path
  · exact hz

end IncidenceSpread

namespace PlaneSpread.Source

/-- Common reduction for the inclusion. Apply Assigned.continued once
the geometric readings on the time-zero face have been identified. -/
theorem central_columns [Geo.Comparison] (W : S.Source d)
    (gen : Function.Injective (H.eval s₀)) :
    ∃ a : H.A, H.eval s₀ a ≠ 0 ∧
      ∀ {J : Hall} (r : W.Restriction J), IsUnit (r.p.ψ a) →
      ∀ {B : Type} [Fintype B] [DecidableEq B] [DecidableEq S.o] [DecidableEq S.a]
        (e : Rows S B ≃ FrameLabels d) (M : r.I.Marked),
        Fintype.card (Rows S B) = Fintype.card M.c + Fintype.card ((S.o ⊕ S.a) ⊕ Unit) →
        ∃ K : Matrix (Rows S B) M.c J.A, Assigned M (r.face e) K := by
  obtain ⟨a, ne, prep⟩ := prepare W gen
  refine ⟨a, ne, ?_⟩
  intro J r ha B _ _ _ _ e M size
  obtain ⟨U, κ, fin, ⟨Z⟩⟩ := prep r ha e
  obtain ⟨T, ht⟩ := realize r e M U Z
  obtain ⟨K, van, span, reg, reps⟩ :=
    reindex_columns ht (independent r e M U Z T ht) size
  refine ⟨K, assigned_of_signed K van span reg ?_⟩
  intro s k
  obtain ⟨P, Q, D, repr, eq⟩ := reps k
  exact ⟨_, _, _, (eq s).1, (eq s).2, represent_signed repr s⟩

end PlaneSpread.Source
end SectionConjecture.LogBound.PlaneAnchor.Relative

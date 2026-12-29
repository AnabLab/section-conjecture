import SectionConjecture.LogBound.PlaneAnchor.CentralForms
import SectionConjecture.LogBound.PlaneAnchor.CentralInfinity
import SectionConjecture.LogBound.PlaneAnchor.KernelSpread
import SectionConjecture.LogBound.PlaneAnchor.NodalNumerator
import SectionConjecture.LogBound.PlaneAnchor.NodalChart
import SectionConjecture.LogBound.PlaneAnchor.JoinedAdjoints
import SectionConjecture.LogBound.PlaneAnchor.InfinityCut
import SectionConjecture.LogBound.PlaneAnchor.AttachmentCount

/-!
# Polynomial representatives for the simultaneous residue kernel

Use the intrinsic labels of the adjoint frame until the final change
of indices. All the finite data are chosen before the restriction of
the coefficient ring.
-/

set_option autoImplicit false
noncomputable section

namespace SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source

open AlgebraicGeometry CategoryTheory Matrix PlaneEquation PlaneTest Adjoint MvPolynomial
open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems GeometricFamilies
open IncidenceSpread

variable {H : Hall} {s₀ : H.Mark} {S : PlaneSpread H.A (H.loc s₀).toRingHom}
  {d : ℕ} (W : S.Source d)

local notation "G" => ((S.o ⊕ S.a) ⊕ Unit)

/-- At least d − 2 distinct non-tree attachments, and the tree
attachment itself, are on the joining line. -/
def EnoughAttachments : Prop :=
  W.ν (.inr ()) 0 = 0 ∧
    ∃ i : Fin (d - 2) → G,
      (∀ j, W.ν (.inl (i j)) 0 = 0) ∧
      Function.Injective fun j => W.ν (.inl (i j)) 2

/-- On the generic fibre write the plane equation as Y times a form
of degree d − 1. Its restriction to Y = 0 has degree d − 1 on the
affine chart by transversality at infinity. Its roots are simple by
the Hessian condition and all are named by NodalForm.off. Use reps
and onLine for P. Drop that root and transport the resulting tests
back by injectivity of evaluation.
See trperiod, Lemma `lem:gen`. -/
theorem enough_attachments (gen : Function.Injective (H.eval s₀)) : W.EnoughAttachments := by
  classical
  let x := Sp.pt (H.loc s₀).toRingHom
  have rep (e) := W.reps x e (SFT.basePt x)
  simp only [x, Sp.toRingHom_pt] at rep
  -- Distinct labels have distinct coordinates.
  have inj : Function.Injective fun e => H.eval s₀ ∘ W.ν e := by
    intro e e' h
    refine S.node₀ e e' (SFT.basePt x) (W.m.hom.pt_bijective.1 ((model W.a).injective_incl _ ?_))
    have h : (H.loc s₀).toRingHom ∘ W.ν e = (H.loc s₀).toRingHom ∘ W.ν e' := h
    exact (rep e).unique (h ▸ rep e')
  -- The tree attachment P is on the joining line.
  have tree : H.eval s₀ (W.ν (.inr ()) 0) = 0 := by
    obtain ⟨e, he⟩ := W.onLine
    have h : planeNode S.φ S.ℓ S.r S.b S.k S.Q S.P S.jQ S.jP (.inr ()) (SFT.basePt x) =
        S.ℓ.an x (S.jP.an x (SFT.basePt x)) := by
      have h := DFunLike.congr_fun (congrArg (fun f => f.an x) S.hP) (SFT.basePt x)
      rwa [SFT.comp_an, SFT.comp_an] at h
    have r := rep (.inr ())
    rw [h, he] at r
    exact (PSpace.relEmb_pt_range (Fin.succEmb 2) r).mp ⟨_, rfl⟩ 0
      (by simp [Fin.coe_succEmb, Fin.range_succ])
  -- Count the labels on the line and drop P.
  have card : Fintype.card {i : G // H.eval s₀ (W.ν (.inl i) 0) = 0} = d - 2 := by
    have h : Fintype.card {e // H.eval s₀ (W.ν e 0) = 0} = d - 1 :=
      NodalForm.card_line (v := fun e => H.eval s₀ ∘ W.ν e) W.node inj fun t ht => by
        rw [Function.comp_apply, W.line t ht, map_zero]
    have one : Fintype.card {u : Unit // H.eval s₀ (W.ν (.inr u) 0) = 0} = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨⟨(), tree⟩, fun _ => rfl⟩
    rw [Fintype.card_congr (Equiv.subtypeSum (p := fun e => H.eval s₀ (W.ν e 0) = 0)),
      Fintype.card_sum, one] at h
    omega
  let i := (Fintype.equivFinOfCardEq card).symm
  refine ⟨gen (tree.trans (map_zero _).symm), fun j => (i j).val,
    fun j => gen ((i j).property.trans (map_zero _).symm), fun j k h => ?_⟩
  refine i.injective (Subtype.ext (Sum.inl_injective (inj (funext fun l => ?_))))
  fin_cases l
  · exact (i j).property.trans (i k).property.symm
  · exact (W.node.affine _).trans (W.node.affine _).symm
  · exact congrArg (H.eval s₀) h

variable {R : Type} [CommRing R] [Algebra ℚ R]
  (σ : H.A →+* R) (u : IsUnit (infinityTest (σ ∘ W.a)))

/-- Both the rows and the columns are on the original labels, before
the order used for the periods has been chosen. -/
def nodeMatrix : Matrix G (FrameLabels d) R :=
  fun i j => eval ![σ (W.ν (.inl i) 2), σ (W.ν (.inl i) 0)]
    (frameColumn (chosenSplits W.hd (σ ∘ W.a) u) j)

def lowLabels (d : ℕ) : Set (FrameLabels d) := Set.range Sum.inl

/-- A polynomial identity in the Jacobian ideal with the differential
zero on the joining line. -/
def Representative (v : FrameLabels d → R) (P Q D : MvPolynomial (Fin 2) R) : Prop :=
  let f := dehom (form (σ ∘ W.a))
  (∑ i, MvPolynomial.C (v i) * frameColumn (chosenSplits W.hd (σ ∘ W.a) u) i) =
      P * pderiv 1 f - Q * pderiv 0 f + D * f ∧ onJoining P = 0

/-- Split all the rows at once and keep the witnesses for every
polynomial identity. -/
structure KernelData (m : ℕ) where
  basis : ResidueFrame (W.nodeMatrix σ u) (lowLabels d) m
  P : Fin m → MvPolynomial (Fin 2) R
  Q : Fin m → MvPolynomial (Fin 2) R
  D : Fin m → MvPolynomial (Fin 2) R
  eqn : ∀ k, W.Representative σ u (basis.W.col k) (P k) (Q k) (D k)

/-- A polynomial vanishing along the joining line, and at the nodes away from it, is the
numerator of a differential with zero `dx` coefficient on the line. The nodal equation is
tested on one complex fibre, where all its singular points are labelled. -/
private theorem nodal_representative {K N : Type} [Field K] [Algebra K ℂ] [Finite N] {d : ℕ}
    {a : Terms d → K} {ν : N → Fin 3 → K}
    (node : NodalForm (algebraMap K ℂ ∘ a) fun e => algebraMap K ℂ ∘ ν e)
    (line : ∀ t : Terms d, t.val 0 = 0 → a t = 0) {p : MvPolynomial (Fin 2) K}
    (hp : onJoining p = 0) (zero : ∀ e, ν e 0 = 0 ∨ eval ![ν e 2, ν e 0] p = 0) :
    ∃ P Q D, p = P * pderiv 1 (dehom (form a)) - Q * pderiv 0 (dehom (form a)) +
      D * dehom (form a) ∧ onJoining P = 0 := by
  have value (F : MvPolynomial (Fin 3) K) (z : Fin 2 → ℂ) : aeval z (dehom F) =
      eval ![z 1, 1, z 0] (MvPolynomial.map (algebraMap K ℂ) F) := by
    rw [aeval_def, eval₂_eq_eval_map, map_dehom, eval_affine]
  -- The singular points of the complex fibre are the labels.
  have label (z : Fin 2 → ℂ) (h : aeval z (dehom (form a)) = 0)
      (hx : aeval z (pderiv 0 (dehom (form a))) = 0)
      (hy : aeval z (pderiv 1 (dehom (form a))) = 0) :
      ∃ e, algebraMap K ℂ ∘ ν e = ![z 1, 1, z 0] := by
    rw [value, map_form] at h
    rw [pderiv_x_dehom, value, ← pderiv_map, map_form] at hx
    rw [pderiv_y_dehom, value, ← pderiv_map, map_form] at hy
    exact node.off _ _ h hy hx
  obtain ⟨P, Q, D, rep⟩ := nodal_numerator (L := ℂ) (dehom (form a)) (pderiv 0 (dehom (form a)))
    (pderiv 1 (dehom (form a))) p fun z h hx hy => by
      obtain ⟨e, he⟩ := label z h hx hy
      have hz : z = algebraMap K ℂ ∘ ![ν e 2, ν e 0] := by
        funext j
        fin_cases j
        exacts [(congrFun he 2).symm, (congrFun he 0).symm]
      refine ⟨_, hz, ?_, fun hess => (node.node e).2.2.2.2 ?_⟩
      · rcases zero e with h | h
        · rw [h, ← onJoining_eval, hp, Polynomial.eval_zero]
        · exact h
      · have comm : pderiv 2 (pderiv 0 (form a)) = pderiv 0 (pderiv 2 (form a)) := by
          simp only [form, map_sum, pderiv_monomial]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [tsub_right_comm]
          simp [mul_right_comm]
        have test (F : MvPolynomial (Fin 3) K) : algebraMap K ℂ (eval ![ν e 2, ν e 0] (dehom F)) =
            eval (algebraMap K ℂ ∘ ν e) (MvPolynomial.map (algebraMap K ℂ) F) := by
          rw [he, ← value, hz, aeval_algebraMap_apply]
          rfl
        have h := congrArg (algebraMap K ℂ) hess
        simp only [pderiv_y_dehom, pderiv_x_dehom, comm, map_sub, map_mul, map_zero, test,
          ← pderiv_map, map_form] at h
        linear_combination h
  -- The equation is `y` times the other component, which is not singular along the line.
  obtain ⟨L, hL⟩ : X 0 ∣ form a := Finset.dvd_sum fun t _ => by
    rw [X_dvd_monomial]
    exact (em (t.val 0 = 0)).imp (line t) id
  have hf : dehom (form a) = X 1 * dehom L := by
    rw [hL, map_mul]
    simp [dehom]
  refine ⟨P, Q, D, rep, joining_differential (H := dehom L) (fun h => ?_) hp (hf ▸ rep)⟩
  have : CharZero K := (algebraMap K ℂ).charZero
  have on (x : K) : ∃ e, ν e 2 = x := by
    have test (q : MvPolynomial (Fin 2) K) (hq : eval ![x, 0] q = 0) :
        aeval (algebraMap K ℂ ∘ ![x, 0]) q = 0 := by
      rw [aeval_algebraMap_apply]
      exact (congrArg _ hq).trans (map_zero _)
    have hx : eval ![x, 0] (dehom L) = 0 := by rw [← onJoining_eval, h, Polynomial.eval_zero]
    obtain ⟨e, he⟩ := label _ (test _ (by simp [hf])) (test _ (by simp [hf, pderiv_X]))
      (test _ (by simp [hf, hx]))
    exact ⟨e, (algebraMap K ℂ).injective (congrFun he 2)⟩
  choose e he using on
  exact not_injective_infinite_finite e fun x y hxy => (he x).symm.trans (hxy ▸ he y)

/-- Apply joining_zero to the restricted column to obtain vanishing
also at the omitted node. Use nodal_numerator over the fraction field,
tested in ℂ at the injective generic mark. The Hessian and the list
of common zeros are given by W.node in coordinates [y,1,x]. Finish
by joining_differential.
See trperiod, Lemma `lem:gen`. -/
theorem generic_representative {K : Type} [Field K] [Algebra ℚ K] [Algebra H.A K]
    [IsFractionRing H.A K] (gen : Function.Injective (H.eval s₀))
    (enough : W.EnoughAttachments)
    (top : IsUnit (infinityTest (algebraMap H.A K ∘ W.a)))
    (v : FrameLabels d → K) (hv : W.nodeMatrix (algebraMap H.A K) top *ᵥ v = 0) :
    ∃ P Q D, W.Representative (algebraMap H.A K) top v P Q D := by
  have : IsDomain H.A := gen.isDomain (H.eval s₀)
  let _ : Algebra K ℂ := (IsFractionRing.lift gen : K →+* ℂ).toAlgebra
  have eval_generic {ι : Type} (w : ι → H.A) :
      algebraMap K ℂ ∘ (algebraMap H.A K ∘ w) = (H.loc s₀).toRingHom ∘ w :=
    funext fun x => IsFractionRing.lift_algebraMap gen (w x)
  have line (t : Terms d) (ht : t.val 0 = 0) : (algebraMap H.A K ∘ W.a) t = 0 := by
    rw [Function.comp_apply, W.line t ht, map_zero]
  have node : NodalForm (algebraMap K ℂ ∘ (algebraMap H.A K ∘ W.a))
      fun e => algebraMap K ℂ ∘ (algebraMap H.A K ∘ W.ν e) := by
    simp only [eval_generic]
    exact W.node
  -- The combination vanishes at every label except possibly the tree attachment.
  let N := chosenSplits W.hd (algebraMap H.A K ∘ W.a) top
  have zero (i : G) :
      eval ![algebraMap H.A K (W.ν (.inl i) 2), algebraMap H.A K (W.ν (.inl i) 0)]
        (∑ j, MvPolynomial.C (v j) * frameColumn N j) = 0 := by
    rw [map_sum]
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (congrFun hv i)
    rw [map_mul, eval_C, mul_comm]
    rfl
  obtain ⟨tree, i, on, inj⟩ := enough
  have hp := joining_zero N (onJoining_form _ line)
    (fun j => algebraMap H.A K (W.ν (.inl (i j)) 2)) ((IsFractionRing.injective H.A K).comp inj)
    (by have := W.hd; rw [Fintype.card_fin]; omega) v fun j => by
      have h := zero (i j)
      rwa [on j, map_zero] at h
  refine nodal_representative node line hp fun e => ?_
  rcases e with i | u
  · exact Or.inr (zero i)
  · exact Or.inl (by rw [Function.comp_apply, tree, map_zero])

section Transfer

variable {σ u} {T : Type} [CommRing T] [Algebra ℚ T]
  {τ : H.A →+* T}
  {w : IsUnit (infinityTest (τ ∘ W.a))}
  {m : ℕ}

/-- Node evaluations use the same universal split along both maps. -/
private theorem map_nodes (f : R →+* T) (h : f.comp σ = τ) :
    (W.nodeMatrix σ u).map f = W.nodeMatrix τ w := by
  have eq : ∀ x, f (σ x) = τ x := DFunLike.congr_fun h
  ext i j
  rw [Matrix.map_apply, nodeMatrix, MvPolynomial.map_eval, nodeMatrix,
    frameColumn_natural W.hd _ u _ w f (fun k => eq (W.a k))]
  congr 2
  funext k
  fin_cases k <;> exact eq _

omit [Algebra ℚ R] [Algebra ℚ T] in
private theorem map_joining (f : R →+* T) (P : MvPolynomial (Fin 2) R) :
    Polynomial.map f (onJoining P) = onJoining (MvPolynomial.map f P) := by
  change Polynomial.mapRingHom f (onJoining P) = _
  unfold onJoining
  rw [map_eval₂Hom, eval₂Hom_map_hom]
  apply eval₂Hom_congr _ _ rfl
  · ext x
    simp
  · funext i
    fin_cases i <;> simp

/-- Transport the two polynomial identities before testing injectivity. -/
private theorem map_equation (f : R →+* T) (h : f.comp σ = τ)
    (v : FrameLabels d → R) (P Q D : MvPolynomial (Fin 2) R) :
    W.Representative τ w (f ∘ v) (MvPolynomial.map f P)
      (MvPolynomial.map f Q) (MvPolynomial.map f D) ↔
    let F := dehom (form (σ ∘ W.a))
    MvPolynomial.map f (∑ i, MvPolynomial.C (v i) *
      frameColumn (chosenSplits W.hd (σ ∘ W.a) u) i) =
      MvPolynomial.map f (P * pderiv 1 F - Q * pderiv 0 F + D * F) ∧
    Polynomial.map f (onJoining P) = Polynomial.map f 0 := by
  have eq : f ∘ σ ∘ W.a = τ ∘ W.a := funext fun i => DFunLike.congr_fun h (W.a i)
  unfold Representative
  simp only [map_sum, map_mul, MvPolynomial.map_C, map_sub, map_add, ← pderiv_map,
    map_dehom, map_form, eq, map_joining, Polynomial.map_zero,
    frameColumn_natural W.hd _ u _ w f (congrFun eq), Function.comp_apply]

private def KernelData.push (b : W.KernelData σ u m) (f : R →+* T)
    (h : f.comp σ = τ) : W.KernelData τ w m where
  basis := b.basis.specialize f (W.map_nodes f h)
  P j := MvPolynomial.map f (b.P j)
  Q j := MvPolynomial.map f (b.Q j)
  D j := MvPolynomial.map f (b.D j)
  eqn j := by
    apply (W.map_equation (u := u) f h (b.basis.W.col j) _ _ _).mpr
    exact ⟨congrArg _ (b.eqn j).1, congrArg _ (b.eqn j).2⟩

private theorem kernel_down (b : W.KernelData τ w m)
    (f : R →+* T) (hf : Function.Injective f) (h : f.comp σ = τ)
    (hw : ∀ i j, b.basis.W i j ∈ Set.range f)
    (ht : ∀ i j, b.basis.T i j ∈ Set.range f)
    (hz : ∀ i j, b.basis.Z i j ∈ Set.range f)
    (hp : ∀ j, b.P j ∈ Set.range (MvPolynomial.map f))
    (hq : ∀ j, b.Q j ∈ Set.range (MvPolynomial.map f))
    (hd : ∀ j, b.D j ∈ Set.range (MvPolynomial.map f)) :
    Nonempty (W.KernelData σ u m) := by
  choose A ha using hw
  choose B hb using ht
  choose C₀ hc using hz
  choose P hP using hp
  choose Q hQ using hq
  choose D hD using hd
  let split := b.basis.reflect f hf (W.map_nodes (u := u) (w := w) f h)
    (Matrix.of A) (Matrix.of B) (Matrix.of C₀)
    (Matrix.ext ha) (Matrix.ext hb) (Matrix.ext hc)
  refine ⟨split, P, Q, D, fun j => ?_⟩
  have eq : f ∘ split.W.col j = b.basis.W.col j := funext fun i => ha i j
  have hj := b.eqn j
  rw [← eq, ← hP j, ← hQ j, ← hD j] at hj
  have mapped := (W.map_equation (u := u) (w := w) f h _ _ _ _).mp hj
  exact ⟨MvPolynomial.map_injective f hf mapped.1, Polynomial.map_injective f hf mapped.2⟩

end Transfer

/-- Clear one denominator for the coefficients of W, T, Z, P, Q and D
and the infinity test. Over the corresponding localization the identities
hold by injection into the fraction field. Specialize along each pass.
Use frameColumn_natural for the actual universal choice of columns.
See trperiod, Lemma `lem:gen`. -/
theorem kernel_away {K : Type} [Field K] [Algebra ℚ K] [Algebra H.A K]
    [IsFractionRing H.A K] (gen : Function.Injective (H.eval s₀))
    {top : IsUnit (infinityTest (algebraMap H.A K ∘ W.a))}
    {m : ℕ} (b : W.KernelData (algebraMap H.A K) top m) :
    ∃ a : H.A, H.eval s₀ a ≠ 0 ∧
      ∀ {J : Hall} (r : W.Restriction J), IsUnit (r.p.ψ a) →
        Nonempty (W.KernelData r.p.ψ r.inf m) := by
  classical
  let : IsDomain H.A := Function.Injective.isDomain (H.eval s₀) gen
  let coeffs (P : Fin m → MvPolynomial (Fin 2) K) :=
    Finset.univ.biUnion fun j => (P j).coeffs
  let s := Finset.univ.image (fun ij : FrameLabels d × Fin m => b.basis.W ij.1 ij.2) ∪
    Finset.univ.image (fun ij : Fin m × FrameLabels d => b.basis.T ij.1 ij.2) ∪
    Finset.univ.image (fun ij : FrameLabels d × ((S.o ⊕ S.a) ⊕ Unit) => b.basis.Z ij.1 ij.2) ∪
    coeffs b.P ∪ coeffs b.Q ∪ coeffs b.D
  have ne : algebraMap H.A K (infinityTest W.a) ≠ 0 := by
    rw [map_infinityTest]
    exact top.ne_zero
  obtain ⟨a, ha, unit, f, inj, hf, hs⟩ := denominator_for _ ne s
  let L := Localization.Away a
  let φ := algebraMap H.A L
  have u : IsUnit (infinityTest (φ ∘ W.a)) := by
    rw [← map_infinityTest]
    exact unit
  have lift (P : Fin m → MvPolynomial (Fin 2) K) (incl : (coeffs P : Set K) ⊆ Set.range f)
      (j : Fin m) : P j ∈ Set.range (MvPolynomial.map f) := by
    apply MvPolynomial.mem_range_map_iff_coeffs_subset.mpr
    intro x hx
    exact incl (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hx⟩)
  simp only [s, Finset.coe_union, Set.union_subset_iff] at hs
  obtain ⟨⟨⟨⟨⟨hw, ht⟩, hz⟩, hp⟩, hq⟩, hd⟩ := hs
  obtain ⟨c⟩ := W.kernel_down (u := u) b f inj hf
    (fun i j => hw (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩))
    (fun i j => ht (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩))
    (fun i j => hz (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩))
    (lift _ hp) (lift _ hq) (lift _ hd)
  refine ⟨a, fun e => ha (gen (e.trans (map_zero _).symm)), ?_⟩
  intro J r h
  exact ⟨KernelData.push W c (IsLocalization.Away.lift a h)
    (IsLocalization.Away.lift_comp a h)⟩

section Frame

variable {κ n A K : Type} [Fintype κ] [Fintype n] [DecidableEq n] [CommRing A] [CommRing K]
  {M : Matrix κ n A} {low : Set n} {m : ℕ} (f : A →+* K)

/-- The splitting after a change of coefficients, on vectors. -/
private theorem frame_map (b : ResidueFrame M low m) :
    (∀ v, M.map f *ᵥ (b.W.map f *ᵥ v) = 0) ∧
    (∀ v, b.T.map f *ᵥ (b.W.map f *ᵥ v) = v) ∧
    ∀ v, M.map f *ᵥ v = 0 → b.W.map f *ᵥ (b.T.map f *ᵥ v) = v := by
  refine ⟨fun v => ?_, fun v => ?_, fun v hv => ?_⟩
  · rw [mulVec_mulVec, ← Matrix.map_mul, b.vanish, Matrix.map_zero _ (map_zero f), zero_mulVec]
  · rw [mulVec_mulVec, ← Matrix.map_mul, b.left, Matrix.map_one _ (map_zero f) (map_one f),
      one_mulVec]
  · have h := congrArg (fun A => A.map f *ᵥ v) b.span
    simpa only [Matrix.map_add _ (map_add f), Matrix.map_mul, add_mulVec, ← mulVec_mulVec, hv,
      mulVec_zero, add_zero, Matrix.map_one _ (map_zero f) (map_one f), one_mulVec] using h

/-- After a change of coefficients the first columns still span the part of the kernel
inside the low coordinates. -/
private theorem frame_low (b : ResidueFrame M low m) (v : Fin m → K) :
    (∀ i ∉ low, (b.W.map f *ᵥ v) i = 0) ↔ ∀ k ∉ b.first, v k = 0 := by
  constructor
  · intro h k hk
    rw [← (frame_map f b).2.1 v, mulVec, dotProduct]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : i ∈ low
    · rw [Matrix.map_apply, b.backward k hk i hi, map_zero, zero_mul]
    · rw [h i hi, mul_zero]
  · intro h i hi
    rw [mulVec, dotProduct]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : k ∈ b.first
    · rw [Matrix.map_apply, b.forward k hk i hi, map_zero, zero_mul]
    · rw [h k hk, mul_zero]

omit [DecidableEq n] in
/-- Test a combination of columns at a labelled point after a change of coefficients. -/
private theorem eval_combination {n' : Type} [Fintype n'] (col : n → MvPolynomial (Fin 2) A)
    (e : n' ≃ n) (x y : A) (v : n' → K) :
    eval ![f x, f y] (∑ k, MvPolynomial.C (v k) * MvPolynomial.map f (col (e k))) =
      ∑ j, f (eval ![x, y] (col j)) * v (e.symm j) := by
  have h (p : MvPolynomial (Fin 2) A) :
      eval ![f x, f y] (MvPolynomial.map f p) = f (eval ![x, y] p) := by
    rw [eval_map, ← eval₂_id, eval₂_comp_left]
    congr 1
    funext i
    fin_cases i <;> rfl
  rw [map_sum, ← e.sum_comp]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, eval_C, h, mul_comm, Equiv.symm_apply_apply]

/-- A polynomial vanishing on the joining line vanishes there after a change of coefficients. -/
private theorem eval_joining {P : MvPolynomial (Fin 2) A} (hP : onJoining P = 0) (z : K) :
    eval ![z, 0] (MvPolynomial.map f P) = 0 := by
  have h : (Polynomial.eval₂RingHom f z).comp onJoining =
      (eval ![z, 0]).comp (MvPolynomial.map f) := by
    ext i
    · simp [onJoining]
    · fin_cases i <;> simp [onJoining]
  have h := DFunLike.congr_fun h P
  rw [RingHom.comp_apply, hP, map_zero] at h
  exact h.symm

end Frame

/-- Read the splitting after evaluation at a complex mark. The coordinate
map T gives the inverse on the kernel and its zero entries give the
reverse filtration implication. Reindex the rows by e and transport
the polynomial identities with the very same permutation.
See trperiod, Lemma `lem:gen`. -/
theorem kernel_numerators {J : Hall} (r : W.Restriction J)
    {m : ℕ} (b : W.KernelData r.p.ψ r.inf m)
    {B : Type} [Fintype B] [DecidableEq B] [DecidableEq S.o] [DecidableEq S.a]
    (e : Rows S B ≃ FrameLabels d) : Nonempty (Numerators (r.face e) (Fin m)) := by
  have residue (s : J.Mark) (i : G) (v : Rows S B → ℂ) : (r.face e).residue s i v =
      ((W.nodeMatrix r.p.ψ r.inf).map (J.eval s) *ᵥ (v ∘ e.symm)) i :=
    eval_combination (J.eval s) _ e _ _ v
  have sub (s : J.Mark) (y : Fin m → ℂ) : (b.basis.W.submatrix e id).map (J.eval s) *ᵥ y =
      (b.basis.W.map (J.eval s) *ᵥ y) ∘ e := rfl
  have test (s : J.Mark) := frame_map (J.eval s) b.basis
  have hf (s : J.Mark) : (r.face e).f s =
      MvPolynomial.map (J.eval s) (dehom (form (r.p.ψ ∘ W.a))) := by
    rw [map_dehom, map_form]
    rfl
  exact ⟨{
    W := b.basis.W.submatrix e id
    P := b.P
    Q := b.Q
    D := b.D
    low := b.basis.first
    vanish := fun s i k => by
      rw [residue, ← mulVec_single_one, sub, Function.comp_assoc, e.self_comp_symm,
        Function.comp_id, (test s).1, Pi.zero_apply]
    span := fun s v hv => by
      refine ⟨b.basis.T.map (J.eval s) *ᵥ (v ∘ e.symm), ?_⟩
      rw [sub, (test s).2.2 _ (funext fun i => (residue s i v).symm.trans (hv i)),
        Function.comp_assoc, e.symm_comp_self, Function.comp_id]
    inj := fun s y y' h => by
      rw [sub, sub] at h
      rw [← (test s).2.1 y, e.surjective.injective_comp_right h, (test s).2.1]
    adapted := fun s v => by
      have low (i : Rows S B) :
          LimitWeight.regularDegrees (regularSet e) i < 1 ↔ e i ∉ lowLabels d := by
        have h : i ∈ regularSet e ↔ e i ∈ lowLabels d := by
          simp only [regularSet, lowLabels, Finset.mem_map, Finset.mem_univ, true_and,
            Set.mem_range]
          exact exists_congr fun t => e.symm_apply_eq
        rw [← h, LimitWeight.regularDegrees]
        split <;> simp_all
      rw [← frame_low (J.eval s) b.basis v, e.surjective.forall]
      simp only [FlagInterpolation.std, Submodule.mem_pi, Set.mem_ofPred_eq, Pi.bot_apply,
        Submodule.mem_bot]
      exact forall_congr' fun i => imp_congr (low i) Iff.rfl
    eqn := fun s k => by
      have h := congrArg (MvPolynomial.map (J.eval s)) (b.eqn k).1
      simp only [map_sum, map_sub, map_add, map_mul, map_C, ← pderiv_map] at h
      rw [← e.sum_comp] at h
      rw [hf]
      exact h
    line := fun s k z => eval_joining (J.eval s) (b.eqn k).2 z
  }⟩

/-- The complex fibres of the curve over the plane curve are finite: the curve is a component of
the normalization, which is bijective off the nodes and has the two branches over a node. -/
private lemma curve_fibre_finite {J : Hall} (I : IncidenceSpread J) (t : (Sp J.A).pt ℂ)
    (z : I.Z.pt t) : {x : I.C.pt t | (I.c ≫ I.π).an t x = z}.Finite := by
  have inj : Function.Injective (I.c.an t) := fun a b h =>
    Sum.inl_injective ((I.hN t).injective (a₁ := Sum.inl a) (a₂ := Sum.inl b) h)
  have hN : {y : I.N.pt t | I.π.an t y = z}.Finite := by
    by_cases hz : z ∈ Set.range (I.i.an t)
    · obtain ⟨e, rfl⟩ := hz
      refine (Set.toFinite {(I.branch true).an t e, (I.branch false).an t e}).subset ?_
      intro y hy
      obtain ⟨b, hb, -⟩ := I.onNodes t e y hy
      cases b <;> simp [← hb]
    · obtain ⟨y₀, -, hu⟩ := I.offNodes t z hz
      exact Set.Subsingleton.finite fun a ha b hb => (hu a ha).trans (hu b hb).symm
  refine (hN.preimage inj.injOn).subset ?_
  intro x hx
  simpa [SFT.comp_an] using hx

/-- A morphism of schemes of finite type over a Hall is locally quasi-finite once its complex
fibres over the marks are finite. A point where it is not quasi-finite may be taken to be such a
complex point. Every closed point of its scheme-theoretic fibre then carries a complex point in
the same complex fibre, so this fibre is a Jacobson space with finitely many closed points, hence
discrete. -/
private lemma locallyQuasiFinite_of_marked {J : Hall} {X Y : SchFT J.A} (f : X ⟶ Y)
    (h : ∀ (s : J.Mark) (y : Y.pt (J.seat (J.loc s))),
      {x : X.pt (J.seat (J.loc s)) | f.an _ x = y}.Finite) :
    LocallyQuasiFinite f.hom := by
  rw [← Scheme.Hom.quasiFiniteLocus_eq_top_iff]
  refine top_le_iff.mp fun x _ => ?_
  by_contra hx
  obtain ⟨s, u, hu⟩ := exists_marked_point X (Z := (f.hom.quasiFiniteLocus : Set X.X)ᶜ)
    ⟨x, hx⟩ f.hom.quasiFiniteLocus.isOpen.isClosed_compl.isLocallyClosed
  apply hu
  rw [SetLike.mem_coe, Scheme.Hom.mem_quasiFiniteLocus,
    Scheme.Hom.quasiFiniteAt_iff_isOpen_singleton_asFiber]
  have hy : (f.hom.pt u.val).support = f.hom u.val.support := Scheme.pt.support_pt _ _
  have hft : LocallyOfFiniteType (f.hom.fiberToSpecResidueField (f.hom u.val.support)) :=
    show LocallyOfFiniteType (Limits.pullback.snd _ _) from inferInstance
  let i : (Sp (Y.X.residueField (f.hom u.val.support))).pt ℂ :=
    Sp.pt ((f.hom.pt u.val).evalRes' _ hy)
  have hpt (p : (f.hom.fiberToSpecResidueField (f.hom u.val.support)).fiberPt i) :
      f.hom.pt ((f.hom.fiberι _).pt p.val) = f.hom.pt u.val := by
    rw [← Scheme.pt.pt_comp, Scheme.Hom.fiber_fac, Scheme.pt.pt_comp, p.property]
    exact Scheme.pt.ptRes_map_evalRes' _ _ hy
  have hover (v : X.X.pt ℂ) (hv : f.hom.pt v = f.hom.pt u.val) :
      X.π.pt v = J.seat (J.loc s) := by
    have e := congrArg Y.π.pt hv
    rw [← Scheme.pt.pt_comp, ← Scheme.pt.pt_comp, f.over] at e
    exact e.trans u.property
  have hfin : (closedPoints (f.hom.fiber (f.hom u.val.support))).Finite := by
    refine (((h s (f.an _ u)).image fun v => v.val.support).preimage
      (f.hom.fiberι _).isEmbedding.injective.injOn).subset ?_
    intro w hw
    obtain ⟨p, hp⟩ := @Scheme.Hom.exists_geom_of_closed _ _ _ _ _ _
      (f.hom.fiberToSpecResidueField _) hft i _ hw
    refine ⟨⟨(f.hom.fiberι _).pt p.val, hover _ (hpt p)⟩, Subtype.ext (hpt p), ?_⟩
    · show ((f.hom.fiberι _).pt p.val).support = (f.hom.fiberι _) w
      rw [Scheme.pt.support_pt, hp]
  have := JacobsonSpace.discreteTopology hfin
  exact isOpen_discrete _

/-- A morphism factors through the inverse image of a chart of the plane once all its complex
points over the marks land in that chart. -/
private lemma top_le_chart {J : Hall} {X Y : SchFT J.A} (f : X ⟶ Y)
    (φ : Y.X ⟶ PSpace (Fin 3)) (k : Fin 3)
    (h : ∀ (s : J.Mark) (o : X.pt (J.seat (J.loc s))),
      PSpace.InChart (φ.pt (f.hom.pt o.val)) k) :
    ⊤ ≤ f.hom ⁻¹ᵁ (φ ⁻¹ᵁ PSpace.chart k) := by
  intro x _
  by_contra hx
  obtain ⟨s, o, ho⟩ := exists_marked_point X
    (Z := ((f.hom ⁻¹ᵁ (φ ⁻¹ᵁ PSpace.chart k) : X.X.Opens) : Set X.X)ᶜ) ⟨x, hx⟩
    (TopologicalSpace.Opens.isOpen _).isClosed_compl.isLocallyClosed
  apply ho
  have hc := PSpace.inChart_iff.mp (h s o)
  rw [Scheme.pt.support_pt, Scheme.pt.support_pt] at hc
  exact hc

/-- Take the inverse image of the finite chart on the proper curve,
using the labelled projection. Lift all finite sections through this
open immersion, then form the same signed differences on the affine
part. Use the projection and smoothness to check the dimension and
finiteness over the affine part of the plane.
See trperiod, Lemma `lem:gen`. -/
theorem finite_chart (gen : Function.Injective (H.eval s₀)) :
    ∃ a : H.A, H.eval s₀ a ≠ 0 ∧
      ∀ {J : Hall} (r : W.Restriction J), IsUnit (r.p.ψ a) →
      ∀ {B : Type} [Fintype B] [DecidableEq B] [DecidableEq S.o] [DecidableEq S.a]
        (e : Rows S B ≃ FrameLabels d), Nonempty (AffinePart (r.face e)) := by
  refine ⟨1, fun h => one_ne_zero (gen (h.trans (map_zero _).symm)), ?_⟩
  intro J r _ B _ _ _ _ e
  have : IsNoetherianRing J.A := Algebra.FiniteType.isNoetherianRing J.E J.A
  have : IsNoetherianRing H.A := Algebra.FiniteType.isNoetherianRing H.E H.A
  obtain ⟨hP, hQ, -, -, hφ, -, beo, bea, hro, hba, -⟩ := r.links
  -- the projection of the curve to the plane curve is finite
  let q : r.I.C ⟶ r.I.Z := r.I.c ≫ r.I.π
  let φ : r.I.C.X ⟶ PSpace (Fin 3) := q.hom ≫ r.z.hom ≫ W.m.hom.hom ≫ (model W.a).j
  have : LocallyQuasiFinite q.hom :=
    locallyQuasiFinite_of_marked q fun _ y => curve_fibre_finite r.I _ y
  have : IsProper r.I.C.π := IsProjective.isProper _
  have : IsProper q.hom := by
    have : IsProper (q.hom ≫ r.I.Z.π) := by rw [q.over]; infer_instance
    exact IsProper.of_comp q.hom r.I.Z.π
  have : IsFinite q.hom := IsFinite.of_isProper_of_locallyQuasiFinite q.hom
  have : IsAffineHom r.z.hom :=
    MorphismProperty.of_isPullback r.z.pb.flip (isAffineHom_of_isAffine (Sp.map r.p.ψ))
  -- the inverse image of the finite chart
  let O : r.I.C.X.Opens := φ ⁻¹ᵁ PSpace.chart 1
  have hO : IsAffineOpen O :=
    (show IsAffineOpen (chartOpen W.a 1) from patch_affine W.a 1).preimage
      (q.hom ≫ r.z.hom ≫ W.m.hom.hom)
  let V : SchFT J.A := r.I.C.openSub O
  let j : V ⟶ r.I.C := r.I.C.openImm O
  have hsm : Smooth V.π := j.smooth_π
  have h₁ : ⊤ ≤ (j.hom ≫ φ) ⁻¹ᵁ PSpace.chart 1 := fun x _ => x.property
  let ρ (k : Fin 3) : Γ(V.X, ⊤) := ((j.hom ≫ φ).appLE _ ⊤ h₁) (PSpace.ratio 1 k)
  have inChart {A : Type} [CommRing A] (v : V.X.pt A) : PSpace.InChart ((j.hom ≫ φ).pt v) 1 :=
    fun p _ => h₁ (show v.hom p ∈ (⊤ : V.X.Opens) from trivial)
  have evalρ {A : Type} [CommRing A] (v : V.X.pt A) (k : Fin 3) :
      v.evalΓ (ρ k) = PSpace.normVec 1 ((j.hom ≫ φ).pt v) k := by
    rw [(inChart v).normVec_def, Scheme.pt.evalΓ_def]
    apply congrArg Sp.global.symm
    change v.hom.app ⊤ ((j.hom ≫ φ).appLE _ ⊤ h₁ (PSpace.ratio 1 k)) = _
    rw [Scheme.Hom.app_eq_appLE, ← ConcreteCategory.comp_apply, Scheme.Hom.appLE_comp_appLE]
    rfl
  have view (s : J.Mark) (x : r.I.C.pt (J.seat (J.loc s))) :
      (r.face e).view s ((r.I.c ≫ r.I.π).an _ x) = φ.pt x.val := by
    show (model W.a).j.pt (W.m.hom.hom.pt (r.z.hom.pt ((r.I.c.hom ≫ r.I.π.hom).pt x.val))) = _
    simp only [φ, q, SFT.comp_hom, Scheme.pt.pt_comp]
  -- the finite sections land in the finite chart
  have node (s : J.Mark) (g : SFT.base (Sp J.A) ⟶ r.I.C) (g' : SFT.base (Sp H.A) ⟶ S.C)
      (hg : (SFT.Cart.base (Sp.map r.p.ψ)).Comm r.c g g') (i : G ⊕ Unit)
      (hi : ∀ x (w : (SFT.base (Sp H.A)).pt x),
        S.φ.pt (g'.pt w) = planeNode S.φ S.ℓ S.r S.b S.k S.Q S.P S.jQ S.jP i w)
      (w : (SFT.base (Sp J.A)).pt (J.seat (J.loc s))) :
      PSpace.InChart (φ.pt (g.hom.pt w.val)) 1 := by
    have hrep := W.reps _ i ((SFT.Cart.base (Sp.map r.p.ψ)).pt w)
    rw [← hi, ← hg.pt, ← hφ.pt] at hrep
    have e1 : (model W.a).incl ((W.m.hom.an _) (r.z.pt ((r.I.c ≫ r.I.π).pt (g.pt w)))) =
        φ.pt (g.hom.pt w.val) := by
      show (model W.a).j.pt (W.m.hom.hom.pt (r.z.hom.pt ((r.I.c.hom ≫ r.I.π.hom).pt
        (g.hom.pt w.val)))) = _
      simp only [φ, q, SFT.comp_hom, Scheme.pt.pt_comp]
    rw [e1] at hrep
    refine hrep.inChart_iff.mpr ?_
    have hx : ((Sp.map r.p.ψ).pt (J.seat (J.loc s))).toRingHom = (J.eval s).comp r.p.ψ := by
      show ((Sp.map r.p.ψ).pt (Sp.pt (J.loc s).toRingHom)).toRingHom = _
      rw [Sp.map_pt, Sp.toRingHom_pt, Sp.toRingHom_pt]
      rfl
    have ha : ((J.eval s).comp r.p.ψ) (W.ν i 1) = 1 := (r.nodal (J.eval s)).affine i
    rw [Function.comp_apply, hx, ha]
    exact isUnit_one
  have hself (t : Bool) (k : S.o) (x : (Sp H.A).pt ℂ) (w : (SFT.base (Sp H.A)).pt x) :
      S.φ.pt ((S.r t k).pt w) =
        planeNode S.φ S.ℓ S.r S.b S.k S.Q S.P S.jQ S.jP (.inl (.inl (.inl k))) w := by
    cases t
    · apply Subtype.ext
      show S.φ.hom.pt ((S.r false k).hom.pt w.val) = S.φ.hom.pt ((S.r true k).hom.pt w.val)
      rw [← Scheme.pt.pt_comp, ← Scheme.pt.pt_comp, ← SFT.comp_hom, ← SFT.comp_hom, S.hr k]
    · rfl
  have hrO (t : Bool) : ⊤ ≤ (r.I.r t).hom ⁻¹ᵁ O := by
    refine top_le_chart (r.I.r t) φ 1 fun s o => ?_
    obtain ⟨⟨k, w⟩, rfl⟩ := (beo (J.seat (J.loc s))).2 o
    have := node s (r.eo k ≫ r.I.r t) (S.r t k) (hro t k) _ (hself t k) w
    simp only [SFT.comp_hom, Scheme.pt.pt_comp] at this
    exact this
  have hbO : ⊤ ≤ r.I.b.hom ⁻¹ᵁ O := by
    refine top_le_chart r.I.b φ 1 fun s o => ?_
    obtain ⟨⟨k, w⟩, rfl⟩ := (bea (J.seat (J.loc s))).2 o
    have := node s (r.ea k ≫ r.I.b) (S.b k) (hba k) (.inl (.inl (.inr k))) (fun _ _ => rfl) w
    simp only [SFT.comp_hom, Scheme.pt.pt_comp] at this
    exact this
  have hQO : ⊤ ≤ r.I.Q.hom ⁻¹ᵁ O := top_le_chart r.I.Q φ 1 fun s o =>
    node s r.I.Q S.Q hQ (.inl (.inr ())) (fun _ _ => rfl) o
  have hPO : ⊤ ≤ r.I.P.hom ⁻¹ᵁ O := top_le_chart r.I.P φ 1 fun s o =>
    node s r.I.P S.P hP (.inr ()) (fun _ _ => rfl) o
  let rt (t : Bool) : r.I.O ⟶ V := (r.I.r t).openLift O (hrO t)
  let bt : r.I.A ⟶ V := r.I.b.openLift O hbO
  let Qt : SFT.base (Sp J.A) ⟶ V := r.I.Q.openLift O hQO
  let Pt : SFT.base (Sp J.A) ⟶ V := r.I.P.openLift O hPO
  have hrt (t : Bool) : rt t ≫ j = r.I.r t := SFT.Hom.openLift_imm _ _ _
  have hbt : bt ≫ j = r.I.b := SFT.Hom.openLift_imm _ _ _
  have hQt : Qt ≫ j = r.I.Q := SFT.Hom.openLift_imm _ _ _
  have hPt : Pt ≫ j = r.I.P := SFT.Hom.openLift_imm _ _ _
  refine ⟨{
    V := V, aff := hO, smooth := hsm, dim := fun t => (j.rdim_π t).trans (curve_rdim r _),
    j := j, x := ρ 2, y := ρ 0, chart := ?_, cover := ?_,
    r := rt, b := bt, Q := Qt, P := Pt, hr := hrt, hb := hbt, hQ := hQt, hP := hPt,
    g := Cell.plus.desc (Cell.plus.desc
      (Cell.singleMap (rt true) - Cell.singleMap (rt false))
      (Cell.singleMap bt - Cell.singleMap (r.I.k ≫ r.I.t ≫ Pt)))
      (Cell.singleMap Qt - Cell.singleMap Pt),
    signed := rfl, sq := ?_ }⟩
  · intro s u
    have hu : (r.face e).view s ((j ≫ r.I.c ≫ r.I.π).an _ u) = (j.hom ≫ φ).pt u.val := by
      show (model W.a).j.pt (W.m.hom.hom.pt (r.z.hom.pt
        ((j.hom ≫ r.I.c.hom ≫ r.I.π.hom).pt u.val))) = _
      simp only [φ, q, SFT.comp_hom, Scheme.pt.pt_comp]
    have hv : ![u.val.evalΓ (ρ 0), 1, u.val.evalΓ (ρ 2)] =
        PSpace.normVec 1 ((j.hom ≫ φ).pt u.val) := by
      funext k
      fin_cases k
      · exact evalρ _ 0
      · exact (inChart _).normVec_self.symm
      · exact evalρ _ 2
    rw [hu, hv]
    exact (inChart _).rep
  · intro s u z hz
    rw [view] at hz
    have hin : PSpace.InChart (φ.pt u.val) 1 := hz.inChart_iff.mpr (by simp)
    have hu : u.val.support ∈ O := by
      have := PSpace.inChart_iff.mp hin
      rw [Scheme.pt.support_pt] at this
      exact this
    refine ⟨⟨u.val.restrict O hu, ?_⟩, Subtype.ext (u.val.pt_restrict O hu)⟩
    show (O.ι ≫ r.I.C.π).pt (u.val.restrict O hu) = _
    rw [Scheme.pt.pt_comp, u.val.pt_restrict O hu]
    exact u.property
  · have hjQ : r.I.jQ ≫ r.I.t ≫ r.I.P = r.I.P := by
      rw [← Category.assoc, r.I.htQ, Category.id_comp]
    apply Cell.plus.hom_ext'
    · apply Cell.plus.hom_ext'
      · simp [IncidenceSpread.cone, IncidenceSpread.map, IncidenceSpread.contract,
          LabelledIncidence.lift_desc, Preadditive.sub_comp, ← Cell.singleMap_comp, hrt]
      · simp [IncidenceSpread.cone, IncidenceSpread.map, IncidenceSpread.contract,
          LabelledIncidence.lift_desc, ← Cell.singleMap_comp, hbt, hPt, sub_eq_add_neg]
    · simp [IncidenceSpread.cone, IncidenceSpread.map, IncidenceSpread.contract,
        LabelledIncidence.lift_desc, ← Cell.singleMap_comp, hQt, hPt, hjQ, sub_eq_add_neg]

end SectionConjecture.LogBound.PlaneAnchor.Relative.PlaneSpread.Source

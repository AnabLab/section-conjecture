import SectionConjecture.LogBound.PeriodFlags.RelativeFlag
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.IntegralFrames

/-!
# The generic frame of the flag of the intermediate polynomials

Block 1 of the generic list of `lem:gen` (trperiod 1129–1155), for the
finite spread of `marking_spread` (trmark 95–119). The flag `eq:flag`
of `RelativeFlag` is given by the kernels of the matrices of rows of
bounded order. Take an adapted frame of the flag, its inverse, and for
each step the coefficients that express the equations of the frame
through the rows. These finitely many algebraic functions are the
entries of the block. Every relation among them holds on any model on
which they are regular, since such a model embeds into the function
field. Hence at every point of the model each step specializes to the
span of the specialized frame columns, of the generic dimension
(`FrameData.spec`). This is the constancy of rank in the proof of
`lem:gen`, and in the proof of [M] `lem:Mlimits` (addendum,
Remark `rem:beyond`). The only tests of the block are `n y'_j - m` for
finitely many excluded values `m / n` of the coordinates: zero, for the
denominators of the connection, and the values excluded by the Legendre
pullbacks of the seed bridge (#2721).

The generic list of `lem:gen` for `marking_spread` (#2817) is the union
of three blocks: this one, the block of the generation witness of
`lem:gen` (b), and the block of the punctured line of the marked charts
(the holes and the auxiliary section with `MarkedCharts.lineTests`). The
last two are taken as parameters (`genericList`, `genericTests`).
-/

set_option autoImplicit false

namespace SectionConjecture.LogBound.PeriodFlags

noncomputable section

open OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags
open Matrix

variable {F : Type} [Field F] [CharZero F] {h : ℕ} (S : FlagData F h) (d R : ℕ)

/-- Words of length less than `i` in the coordinates `y'`. -/
abbrev Word (h i : ℕ) := Σ m : Fin i, Fin m → Fin h

/-- The rows of order less than `i`, as a matrix. -/
def rows (i : ℕ) : Matrix (Request h d × Word h i) (Ix h d R) F :=
  Matrix.of fun p => word (rowCovAt S d R) (List.ofFn p.2.2) (row d R p.1)

/-- The step `i - R` of the flag is the kernel of the rows of order
less than `i`. -/
theorem flag_eq_ker {i : ℕ} (h1 : 1 ≤ i) (hR : i ≤ R) :
    flag S d R ((i : ℤ) - R) = LinearMap.ker (rows S d R i).mulVecLin := by
  have hk : ¬ ((i : ℤ) - R ≤ -(R : ℤ)) := by omega
  have hk' : ¬ (0 < (i : ℤ) - R) := by omega
  ext v
  simp only [flag, hk, hk', ite_false, Submodule.mem_iInf, LinearMap.mem_ker, pairing,
    LinearMap.coe_mk, AddHom.coe_mk, mulVecLin_apply]
  constructor
  · intro H
    funext p
    have := H p.1 (List.ofFn p.2.2) (by simp only [List.length_ofFn]; omega)
    simpa [rows, mulVec] using this
  · intro H μ w hw
    have := congrFun H ⟨μ, ⟨⟨w.length, by omega⟩, w.get⟩⟩
    simpa [rows, mulVec, List.ofFn_get] using this

/-- An adapted frame of the flag, and for each step the frame equations
expressed through the rows. -/
structure FrameData where
  /-- The adapted frame. -/
  M : GL (Ix h d R) F
  /-- The step of each frame vector. -/
  e : Ix h d R → ℤ
  adapted : flag S d R = framed M.val e
  /-- The coefficients of the frame equations in the rows. -/
  C : (i : Fin R) → Matrix (Ix h d R) (Request h d × Word h (i + 1)) F
  eqns : ∀ (i : Fin R) α, e α < (i : ℤ) + 1 - R →
    (C i * rows S d R (i + 1)) α = (M⁻¹).val α

/-- An adapted frame with its frame equations exists. -/
theorem exists_frameData : Nonempty (FrameData S d R) := by
  classical
  obtain ⟨M, e, hM⟩ := (flag_good S d R).exists_framed
  have key : ∀ (i : Fin R) α, e α < (i : ℤ) + 1 - R →
      ∃ c : Request h d × Word h (i + 1) → F, c ᵥ* rows S d R (i + 1) = (M⁻¹).val α := by
    intro i α hα
    let N := (rows S d R (i + 1)).mulVecLin
    let φ : Module.Dual F (Ix h d R → F) := (LinearMap.proj α).comp (M⁻¹).val.mulVecLin
    have hφ : φ ∈ (LinearMap.ker N).dualAnnihilator := by
      rw [Submodule.mem_dualAnnihilator]
      intro v hv
      have hv' : v ∈ flag S d R (((i + 1 : ℕ) : ℤ) - R) := by
        rw [flag_eq_ker S d R (by omega) (by omega)]
        exact hv
      rw [hM] at hv'
      obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hv'
      have hu0 : u α = 0 := by
        have := (Submodule.mem_pi.mp hu) α (by show e α < _; push_cast at hα ⊢; omega)
        exact (Submodule.mem_bot F).mp this
      simp [φ, mulVec_mulVec, hu0]
    rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hφ
    obtain ⟨ψ, hψ⟩ := hφ
    refine ⟨fun p => ψ (fun j => if p = j then 1 else 0), ?_⟩
    ext β
    have hβ := LinearMap.congr_fun hψ (Pi.single β 1)
    simp only [LinearMap.dualMap_apply, φ, N, LinearMap.coe_comp, Function.comp_apply,
      LinearMap.coe_proj, Function.eval, mulVecLin_apply, mulVec_single_one,
      col_apply] at hβ
    rw [LinearMap.pi_apply_eq_sum_univ ψ] at hβ
    rw [← hβ, vecMul, dotProduct]
    simp [smul_eq_mul, mul_comm]
  choose c hc using key
  exact ⟨⟨M, e, hM, fun i => Matrix.of fun α => if hα : e α < (i : ℤ) + 1 - R then c i α hα else 0,
    fun i α hα => by
      funext β
      rw [Matrix.mul_apply, ← hc i α hα, vecMul, dotProduct]
      simp only [Matrix.of_apply, hα, ↓reduceDIte]⟩⟩

/-- The entries of block 1: the coordinates `y'_j`, the logarithmic
derivatives `dlog (δ j) i`, the rows, the frame, its inverse and the
coefficients of the frame equations. -/
abbrev Entry (h d R : ℕ) :=
  Fin h ⊕ (Fin h × Fin h) ⊕ (Σ i : Fin R, (Request h d × Word h (i + 1)) × Ix h d R) ⊕
    (Ix h d R × Ix h d R) ⊕ (Ix h d R × Ix h d R) ⊕
    (Σ i : Fin R, Ix h d R × (Request h d × Word h (i + 1)))

variable {S d R}

/-- The values of the entries. -/
def FrameData.val (T : FrameData S d R) : Entry h d R → F
  | .inl j => S.y j
  | .inr (.inl (j, i)) => S.dlog (S.δ j) i
  | .inr (.inr (.inl ⟨i, p, α⟩)) => rows S d R (i + 1) p α
  | .inr (.inr (.inr (.inl (α, β)))) => T.M.val α β
  | .inr (.inr (.inr (.inr (.inl (α, β))))) => (T.M⁻¹).val α β
  | .inr (.inr (.inr (.inr (.inr ⟨i, α, p⟩)))) => T.C i α p

/-- The excluded values of each coordinate `y'_j`, as pairs `(m, n)` for
`m / n`: zero (the denominators of the connection) and the values
excluded by the two Legendre pullbacks of the seed bridge (#2721),
`1, 2, 2/3, 1/2, 3/2, 3, 1/3`. -/
def excluded : List (ℤ × ℕ) := [(0, 1), (1, 1), (2, 1), (2, 3), (1, 2), (3, 2), (3, 1), (1, 3)]

variable (d R) in
/-- The tests of block 1: `n y'_j - m` for the excluded values `m / n`. -/
def chartTests (Rr : Type) [CommRing Rr] : Set (MvPolynomial (Entry h d R) Rr) :=
  Set.range fun q : Fin h × {c // c ∈ excluded} =>
    (q.2.1.2 : MvPolynomial (Entry h d R) Rr) * MvPolynomial.X (Sum.inl q.1) -
      (q.2.1.1 : MvPolynomial (Entry h d R) Rr)

theorem chartTests_finite (Rr : Type) [CommRing Rr] : (chartTests (h := h) d R Rr).Finite :=
  Set.finite_range _

/-- The tests of block 1 do not vanish generically: `y'_j` is not
constant, since `δ_j y'_j = 1`. -/
theorem FrameData.chartTests_ne_zero (T : FrameData S d R) {Rr Ω : Type} [CommRing Rr]
    [Field Ω] (φ : Rr →+* Ω) (σ : F →+* Ω) {f : MvPolynomial (Entry h d R) Rr}
    (hf : f ∈ chartTests d R Rr) : MvPolynomial.eval₂Hom φ (σ ∘ T.val) f ≠ 0 := by
  obtain ⟨⟨j, ⟨⟨m, n⟩, hc⟩⟩, rfl⟩ := hf
  have hn : n ≠ 0 := by
    simp only [excluded, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hc
    omega
  have key : (n : F) * S.y j - m ≠ 0 := by
    intro h0
    have h1 := congrArg (S.δ j) h0
    simp [Derivation.leibniz, S.δ_y] at h1
    exact hn h1
  intro h0
  apply key
  apply σ.injective
  rw [map_sub, map_mul, map_natCast, map_intCast] at h0
  simpa [FrameData.val] using h0

section Coordinates

variable {B : Type} [CommRing B] (c : Entry h d R → B)

/-- The rows read in coordinates. -/
def rowsAt (i : Fin R) : Matrix (Request h d × Word h (i + 1)) (Ix h d R) B :=
  Matrix.of fun p α => c (.inr (.inr (.inl ⟨i, p, α⟩)))

/-- The frame read in coordinates. -/
def frameAt : Matrix (Ix h d R) (Ix h d R) B :=
  Matrix.of fun α β => c (.inr (.inr (.inr (.inl (α, β)))))

/-- The inverse frame read in coordinates. -/
def frameInvAt : Matrix (Ix h d R) (Ix h d R) B :=
  Matrix.of fun α β => c (.inr (.inr (.inr (.inr (.inl (α, β))))))

/-- The coefficients of the frame equations read in coordinates. -/
def eqnAt (i : Fin R) : Matrix (Ix h d R) (Request h d × Word h (i + 1)) B :=
  Matrix.of fun α p => c (.inr (.inr (.inr (.inr (.inr ⟨i, α, p⟩)))))

end Coordinates

/-- **Specialization of the flag.** On any model of the entries (an
injective map `ι` to a field containing the function field through `σ`,
as in `GenericData.Reading`) and at any point `z` of it, the step `i + 1 - R` is the kernel of the
specialized rows of order at most `i`, and it is the span of the
specialized frame columns of steps at least `i + 1 - R`. -/
theorem FrameData.spec (T : FrameData S d R) {L : Type} [Field L] (σ : F →+* L)
    {B : Type} [CommRing B] (ι : B →+* L) (hι : Function.Injective ι) (c : Entry h d R → B)
    (hc : ∀ t, ι (c t) = σ (T.val t))
    {E : Type} [Field E] (z : B →+* E) (i : Fin R) :
    LinearMap.ker ((rowsAt c i).map z).mulVecLin =
      framed ((frameAt c).map z) T.e ((i : ℤ) + 1 - R) := by
  classical
  set k : ℤ := (i : ℤ) + 1 - R
  have inj : ∀ {m n : Type} (A A' : Matrix m n B), A.map ι = A'.map ι → A = A' :=
    fun A A' hA => Matrix.ext fun a b => hι (congrFun (congrFun hA a) b)
  have hrow : (rowsAt c i).map ι = (rows S d R (i + 1)).map σ := by
    ext p α; simp [rowsAt, hc, FrameData.val]
  have hfr : (frameAt c).map ι = T.M.val.map σ := by
    ext α β; simp [frameAt, hc, FrameData.val]
  have hfi : (frameInvAt c).map ι = (T.M⁻¹).val.map σ := by
    ext α β; simp [frameInvAt, hc, FrameData.val]
  have heq : (eqnAt c i).map ι = (T.C i).map σ := by
    ext α p; simp [eqnAt, hc, FrameData.val]
  -- the relations on the model
  have r1 : frameAt c * frameInvAt c = 1 :=
    inj _ _ (by
      rw [Matrix.map_mul, hfr, hfi, ← Matrix.map_mul, Units.mul_inv,
        Matrix.map_one _ σ.map_zero σ.map_one, Matrix.map_one _ ι.map_zero ι.map_one])
  have r3 : ∀ p β, k ≤ T.e β → (rowsAt c i * frameAt c) p β = 0 := by
    intro p β hβ
    apply hι
    rw [map_zero]
    have hmem : T.M.val *ᵥ Pi.single β 1 ∈ flag S d R (((i + 1 : ℕ) : ℤ) - R) := by
      rw [T.adapted]
      refine Submodule.mem_map.mpr ⟨Pi.single β 1, Submodule.mem_pi.mpr fun j hj => ?_, rfl⟩
      have hj' : T.e j < k := by simpa [k] using hj
      have hne : j ≠ β := by rintro rfl; omega
      exact (Submodule.mem_bot F).mpr (by simp [hne])
    rw [flag_eq_ker S d R (by omega) (by omega)] at hmem
    have h0 := congrFun (LinearMap.mem_ker.mp hmem) p
    have : ((rowsAt c i * frameAt c).map ι) p β = 0 := by
      rw [Matrix.map_mul, hrow, hfr, ← Matrix.map_mul]
      simp only [mulVecLin_apply, mulVec_single_one, Pi.zero_apply] at h0
      rw [Matrix.map_apply, ← σ.map_zero, ← h0]
      congr 1
    simpa using this
  have r4 : ∀ α, T.e α < k → (eqnAt c i * rowsAt c i) α = frameInvAt c α := by
    intro α hα
    funext β
    apply hι
    have := congrFun (T.eqns i α hα) β
    have e1 : ι ((eqnAt c i * rowsAt c i) α β) = ((eqnAt c i * rowsAt c i).map ι) α β := rfl
    rw [e1, Matrix.map_mul, heq, hrow, ← Matrix.map_mul, Matrix.map_apply, this]
    simp [frameInvAt, hc, FrameData.val]
  -- the relations at the point
  set N := (rowsAt c i).map z
  set G := (frameAt c).map z
  set H := (frameInvAt c).map z
  set Cz := (eqnAt c i).map z
  have s1 : G * H = 1 := by
    rw [← Matrix.map_mul, r1, Matrix.map_one _ z.map_zero z.map_one]
  have s3 : ∀ p β, k ≤ T.e β → (N * G) p β = 0 := by
    intro p β hβ
    rw [← Matrix.map_mul]
    simp [r3 p β hβ]
  have s4 : ∀ α, T.e α < k → (Cz * N) α = H α := by
    intro α hα
    rw [← Matrix.map_mul]
    funext β
    simp [congrFun (r4 α hα) β, H]
  ext u
  constructor
  · intro hu
    have hu' : N *ᵥ u = 0 := hu
    refine Submodule.mem_map.mpr ⟨H *ᵥ u, Submodule.mem_pi.mpr fun α hα => ?_, ?_⟩
    · have hα' : T.e α < k := hα
      show (H *ᵥ u) α ∈ (⊥ : Submodule E E)
      rw [Submodule.mem_bot]
      have : (H *ᵥ u) α = ((Cz * N) *ᵥ u) α := by
        simp only [mulVec, dotProduct]
        rw [← s4 α hα']
      rw [this, ← mulVec_mulVec, hu', mulVec_zero, Pi.zero_apply]
    · rw [mulVecLin_apply, mulVec_mulVec, s1, one_mulVec]
  · intro hu
    obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hu
    rw [LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec]
    funext p
    simp only [mulVec, dotProduct, Pi.zero_apply]
    refine Finset.sum_eq_zero fun β _ => ?_
    by_cases hβ : T.e β < k
    · have : v β = 0 := (Submodule.mem_bot E).mp ((Submodule.mem_pi.mp hv) β hβ)
      rw [this, mul_zero]
    · rw [s3 p β (not_lt.mp hβ), zero_mul]

section List

open MvPolynomial

variable {Rr : Type} [CommRing Rr] {Ω : Type}

/-- The index of the generic list: block 1, the block of the generation
witness (`lem:gen` (b)) and the block of the punctured line. -/
abbrev ListIndex (h d R : ℕ) (Ib Il : Type) := Entry h d R ⊕ Ib ⊕ Il

/-- **The generic list of `lem:gen`** (trperiod 1129–1155): block 1 through
`σ : F →+* Ω`, the entries `xb` of the generation witness, and the
entries `xl` of the punctured line (the holes and the auxiliary
section, `MarkedCharts.lineTests`). -/
def genericList [Field Ω] (T : FrameData S d R) (σ : F →+* Ω) {Ib Il : Type} (xb : Ib → Ω)
    (xl : Il → Ω) : ListIndex h d R Ib Il → Ω :=
  Sum.elim (σ ∘ T.val) (Sum.elim xb xl)

variable (d R) in
/-- **The tests of `lem:gen`**: the tests of block 1, the tests `tb` of
the generation witness and the tests of the punctured line. -/
def genericTests {Ib Il : Type} (tb : Set (MvPolynomial Ib Rr)) (tl : Set (MvPolynomial Il Rr)) :
    Set (MvPolynomial (ListIndex h d R Ib Il) Rr) :=
  rename Sum.inl '' chartTests d R Rr ∪ rename (Sum.inr ∘ Sum.inl) '' tb ∪
    rename (Sum.inr ∘ Sum.inr) '' tl

theorem genericTests_finite {Ib Il : Type} {tb : Set (MvPolynomial Ib Rr)}
    {tl : Set (MvPolynomial Il Rr)} (htb : tb.Finite) (htl : tl.Finite) :
    (genericTests (h := h) d R tb tl).Finite :=
  (((chartTests_finite Rr).image _).union (htb.image _)).union (htl.image _)

theorem genericList_isAlgebraic [Field Ω] {K : Type} [Field K] [Algebra K Ω] (T : FrameData S d R)
    (σ : F →+* Ω) (hσ : ∀ f, IsAlgebraic K (σ f)) {Ib : Type} {xb : Ib → Ω}
    (hb : ∀ i, IsAlgebraic K (xb i)) {Il : Type} {xl : Il → Ω} (hl : ∀ i, IsAlgebraic K (xl i))
    (i : ListIndex h d R Ib Il) : IsAlgebraic K (genericList T σ xb xl i) := by
  rcases i with t | i | i
  · exact hσ _
  · exact hb i
  · exact hl i

end List

end

end SectionConjecture.LogBound.PeriodFlags

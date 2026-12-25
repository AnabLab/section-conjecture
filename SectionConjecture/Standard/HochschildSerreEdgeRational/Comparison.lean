import SectionConjecture.Foundations.ContinuousCoinduction
import SectionConjecture.Standard.CoinducedAcyclic
import SectionConjecture.Standard.KernelH1Rep
import Mathlib.RingTheory.Finiteness.Finsupp
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Fixed points of the coinduced quotient in rational coefficients

The connecting cocycle of a fixed class is obtained by lifting it to a continuous function
and measuring the failure of the function to be fixed. In degree one, the connecting class
commutes with conjugation. The resulting exact sequence splits on the underlying topological
vector spaces, using finite dimensionality of the coboundaries and of the cohomology.
-/

open CategoryTheory CategoryTheory.Limits

noncomputable section

set_option maxHeartbeats 400000

namespace SectionConjecture.Foundations.ContinuousCoinduction

variable {k G Q : Type} [CommRing k] [TopologicalSpace k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group Q] [TopologicalSpace Q]
  [IsTopologicalGroup Q]
  (f : G →ₜ* Q) (hf : Function.Surjective f) {X Y : TopRep.{0} k G}

/-- The restriction of an equivariant continuous linear map to kernel invariants. -/
def invQMap (φ : X ⟶ Y) : invQ f hf X ⟶ invQ f hf Y := by
  let φ₀ := (φ.hom.toContinuousLinearMap.comp
    (X.ρ.restrict (f : G →* Q).ker.subtype).invariants.subtypeL).codRestrict
    (Y.ρ.restrict (f : G →* Q).ker.subtype).invariants (by
      intro v s
      change Y.ρ s (φ.hom (v : X.V)) = φ.hom (v : X.V)
      rw [← TopRep.hom_comm_apply, show X.ρ s v = (v : X.V) from v.2 s])
  refine TopRep.ofHom ⟨φ₀, fun q ↦ ?_⟩
  obtain ⟨g, rfl⟩ := hf q
  apply ContinuousLinearMap.ext
  intro v
  apply Subtype.ext
  change φ.hom (((invQ f hf X).ρ (f g) v : _) : X.V) =
    (((invQ f hf Y).ρ (f g) (φ₀ v) : _) : Y.V)
  rw [invRep_apply, invRep_apply]
  exact TopRep.hom_comm_apply φ g v

omit [IsTopologicalGroup G] [IsTopologicalGroup Q] in
/-- On underlying vectors the invariant map applies the original morphism. -/
theorem invQMap_apply (φ : X ⟶ Y) (v : (invQ f hf X).V) :
    ((invQMap f hf φ).hom v : Y.V) = φ.hom (v : X.V) := rfl

omit [IsTopologicalGroup G] [IsTopologicalGroup Q] in
/-- Taking invariants preserves topological embeddings. -/
theorem isEmbedding_invQMap (φ : X ⟶ Y) (hφ : Topology.IsEmbedding φ.hom) :
    Topology.IsEmbedding (invQMap f hf φ).hom :=
  Topology.IsEmbedding.of_comp (invQMap f hf φ).hom.continuous
    (continuous_subtype_val (p := fun y : Y.V ↦
      y ∈ (Y.ρ.restrict (f : G →* Q).ker.subtype).invariants))
    (hφ.comp (Topology.IsEmbedding.subtypeVal (p := fun x : X.V ↦
      x ∈ (X.ρ.restrict (f : G →* Q).ker.subtype).invariants)))

omit [IsTopologicalGroup G] [IsTopologicalGroup Q] in
/-- Left exactness of invariants, with the action descended to the quotient. -/
theorem exact_invQMap {Z : TopRep.{0} k G} (φ : X ⟶ Y) (ψ : Y ⟶ Z)
    (hi : Function.Injective φ.hom) (h : Function.Exact φ.hom ψ.hom) :
    Function.Exact (invQMap f hf φ).hom (invQMap f hf ψ).hom := by
  intro y
  constructor
  · intro hy
    have hz : ψ.hom y.val = 0 := congrArg Subtype.val hy
    obtain ⟨x, hx⟩ := (h y.val).mp hz
    refine ⟨⟨x, ?_⟩, Subtype.ext hx⟩
    intro g
    apply hi
    change φ.hom (X.ρ g x) = φ.hom x
    rw [TopRep.hom_comm_apply, hx]
    exact y.2 g
  · rintro ⟨x, rfl⟩
    exact Subtype.ext (h.apply_apply_eq_zero x.val)

end SectionConjecture.Foundations.ContinuousCoinduction

namespace SectionConjecture.Standard

open Foundations.ContinuousCoinduction

section Topology

variable {k H : Type} [Field k] [TopologicalSpace k]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {X : TopRep.{0} k H} [FiniteDimensional k X.V]

private theorem finiteDimensional_contZ1 [FiniteDimensional k (continuousCohomology 1 X)]
    (hX : Continuous fun q : H × X.V ↦ X.ρ q.1 q.2) : FiniteDimensional k (contZ1 X) := by
  refine Module.Finite.of_exact (f := coboundaryₗ hX) (g := cocycleClassₗ hX) ?_
    (cocycleClass_surjective hX)
  intro c
  constructor
  · intro hc
    obtain ⟨t, ht⟩ := coboundary_of_cocycleClass_eq_zero hX c hc
    exact ⟨t, Subtype.ext (funext fun n ↦ (ht n).symm)⟩
  · rintro ⟨t, rfl⟩
    exact cocycleClass_coboundary hX t

end Topology

section Connecting

variable {G Q N : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
  [Group N] [TopologicalSpace N] [IsTopologicalGroup N] [CompactSpace N]
  (f : G →ₜ* Q) (hf : Function.Surjective f) (j : N →ₜ* G)
  (hjf : (j : N →* G).range = (f : G →* Q).ker)
  (p : ℕ) [Fact p.Prime] (M : TopRep.{0} ℚ_[p] G)
  (hM : Continuous fun x : G × M.V ↦ M.ρ x.1 x.2)

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [IsTopologicalGroup N] [CompactSpace N] in
include hM in
private theorem continuous_res : Continuous fun x : N × (TopRep.res (j : N →* G) M).V ↦
    (TopRep.res (j : N →* G) M).ρ x.1 x.2 :=
  hM.comp ((j.continuous.comp continuous_fst).prodMk continuous_snd)

omit [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [IsTopologicalGroup Q] [IsTopologicalGroup N] [CompactSpace N] in
include hjf in
private theorem mem_invariants_iff (Y : TopRep.{0} ℚ_[p] G) (y : Y.V) :
    y ∈ (Y.ρ.restrict (f : G →* Q).ker.subtype).invariants ↔
      ∀ n : N, Y.ρ (j n) y = y := by
  constructor
  · intro h n
    have hmem : j n ∈ (f : G →* Q).ker := hjf ▸ MonoidHom.mem_range.mpr ⟨n, rfl⟩
    exact h ⟨j n, hmem⟩
  · intro h s
    have hs : (s : G) ∈ (j : N →* G).range := by rw [hjf]; exact s.2
    obtain ⟨n, hn⟩ := MonoidHom.mem_range.mp hs
    change Y.ρ (s : G) y = y
    rw [← hn]
    exact h n

private def connectFun (F : M.coind₁.V) (n : N) : M.V :=
  (M.coind₁.ρ (j n) F - F) 1

omit [T2Space G] [TotallyDisconnectedSpace G] [IsTopologicalGroup N] [CompactSpace N] in
include hM in
private theorem continuous_connectFun :
    Continuous fun q : M.coind₁.V × N ↦ connectFun j p M q.1 q.2 := by
  change Continuous fun q : C(G, M.V) × N ↦ M.ρ (j q.2) (q.1 ((j q.2)⁻¹ * 1)) - q.1 1
  have h := j.continuous.comp (continuous_snd : Continuous (Prod.snd : C(G, M.V) × N → N))
  exact (hM.comp (h.prodMk (continuous_eval.comp
    (continuous_fst.prodMk (h.inv.mul continuous_const))))).sub
    ((continuous_eval_const 1).comp continuous_fst)

omit [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] [IsTopologicalGroup N]
  [CompactSpace N] in
private theorem const_connectFun (F : M.coind₁.V)
    (hF : ∀ n : N, (coindQuot M).ρ (j n) ((coindπ M).hom F) = (coindπ M).hom F) (n : N) :
    (coindι M).hom (connectFun j p M F n) = M.coind₁.ρ (j n) F - F := by
  have hzero : (coindπ M).hom (M.coind₁.ρ (j n) F - F) = 0 := by
    rw [map_sub, TopRep.hom_comm_apply, hF n, sub_self]
  obtain ⟨a, ha⟩ := (exact_coindι M _).mp hzero
  have h := congrArg (fun F : C(G, M.V) ↦ F 1) ha
  change a = connectFun j p M F n at h
  rwa [← h]

private def connectCocycle (F : M.coind₁.V)
    (hF : ∀ n : N, (coindQuot M).ρ (j n) ((coindπ M).hom F) = (coindπ M).hom F) :
    contZ1 (TopRep.res (j : N →* G) M) := by
  refine ⟨connectFun j p M F, ?_⟩
  apply mem_contZ1_iff.mpr
  constructor
  · change Continuous (connectFun j p M F)
    exact (continuous_connectFun j p M hM).comp (continuous_const.prodMk continuous_id)
  · intro n m
    apply (isEmbedding_coindι M).injective
    change (coindι M).hom (connectFun j p M F (n * m)) =
      (coindι M).hom (connectFun j p M F n + M.ρ (j n) (connectFun j p M F m))
    rw [map_add, TopRep.hom_comm_apply, const_connectFun j p M F hF (n * m),
      const_connectFun j p M F hF n, const_connectFun j p M F hF m,
      map_sub, map_mul, map_mul, mul_apply_eq_comp]
    abel

omit [T2Space G] [TotallyDisconnectedSpace G] [CompactSpace N] in
private theorem connectCocycle_same_class (F F' : M.coind₁.V)
    (hF : ∀ n : N, (coindQuot M).ρ (j n) ((coindπ M).hom F) = (coindπ M).hom F)
    (hF' : ∀ n : N, (coindQuot M).ρ (j n) ((coindπ M).hom F') = (coindπ M).hom F')
    (h : (coindπ M).hom F = (coindπ M).hom F') :
    cocycleClass (continuous_res j p M hM) (connectCocycle j p M hM F hF) =
      cocycleClass (continuous_res j p M hM) (connectCocycle j p M hM F' hF') := by
  have hz : (coindπ M).hom (F - F') = 0 := by rw [map_sub, h, sub_self]
  obtain ⟨a, ha⟩ := (exact_coindι M _).mp hz
  have hFF : F = F' + (coindι M).hom a := by rw [ha]; abel
  let c : contZ1 (TopRep.res (j : N →* G) M) :=
    ⟨_, coboundary_mem_contZ1 (continuous_res j p M hM) a⟩
  have heq : connectCocycle j p M hM F hF = connectCocycle j p M hM F' hF' + c := by
    apply Subtype.ext
    funext n
    change connectFun j p M F n = connectFun j p M F' n + (M.ρ (j n) a - a)
    rw [hFF]
    simp only [connectFun, map_add, ContinuousMap.sub_apply,
      ContinuousMap.add_apply]
    change (M.coind₁.ρ (j n) F') 1 + M.ρ (j n) a - (F' 1 + a) =
      (M.coind₁.ρ (j n) F') 1 - F' 1 + (M.ρ (j n) a - a)
    abel
  rw [heq, map_add, cocycleClass_coboundary, add_zero]

private def liftFixed : (invQ f hf (coindQuot M)).V →L[ℚ_[p]] M.coind₁.V :=
  (coindSection M).comp ((coindQuot M).ρ.restrict (f : G →* Q).ker.subtype).invariants.subtypeL

omit [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] [IsTopologicalGroup Q] in
private theorem liftFixed_proj (v : (invQ f hf (coindQuot M)).V) :
    (coindπ M).hom (liftFixed f hf p M v) = (v : (coindQuot M).V) :=
  coindπ_coindSection M v

omit [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] [IsTopologicalGroup Q]
  [IsTopologicalGroup N] [CompactSpace N] in
include hjf in
private theorem liftFixed_invariant (v : (invQ f hf (coindQuot M)).V) (n : N) :
    (coindQuot M).ρ (j n) ((coindπ M).hom (liftFixed f hf p M v)) =
      (coindπ M).hom (liftFixed f hf p M v) := by
  rw [liftFixed_proj]
  exact (mem_invariants_iff f j hjf p (coindQuot M) v.val).mp v.2 n

private def fixedCocycle (v : (invQ f hf (coindQuot M)).V) : contZ1 (TopRep.res (j : N →* G) M) :=
  connectCocycle j p M hM (liftFixed f hf p M v) (liftFixed_invariant f hf j hjf p M v)

private def fixedCocycleLinear : (invQ f hf (coindQuot M)).V →L[ℚ_[p]]
    contZ1 (TopRep.res (j : N →* G) M) where
  toFun := fixedCocycle f hf j hjf p M hM
  map_add' v w := by
    apply Subtype.ext
    funext n
    change connectFun j p M (liftFixed f hf p M (v + w)) n =
      connectFun j p M (liftFixed f hf p M v) n + connectFun j p M (liftFixed f hf p M w) n
    simp only [connectFun, map_add, ContinuousMap.sub_apply, ContinuousMap.add_apply]
    abel
  map_smul' a v := by
    apply Subtype.ext
    funext n
    change connectFun j p M (liftFixed f hf p M (a • v)) n =
      a • connectFun j p M (liftFixed f hf p M v) n
    simp only [connectFun, map_smul, ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_sub]
  cont := by
    apply continuous_induced_rng.2
    apply continuous_pi
    intro n
    change Continuous fun v ↦ connectFun j p M (liftFixed f hf p M v) n
    exact (continuous_connectFun j p M hM).comp
      ((liftFixed f hf p M).continuous.prodMk continuous_const)

omit [T2Space G] [TotallyDisconnectedSpace G] [IsTopologicalGroup Q] [CompactSpace N] in
private theorem fixedCocycle_class (v : (invQ f hf (coindQuot M)).V) (F : M.coind₁.V)
    (h : (coindπ M).hom F = (v : (coindQuot M).V))
    (hF : ∀ n : N, (coindQuot M).ρ (j n) ((coindπ M).hom F) = (coindπ M).hom F) :
    cocycleClass (continuous_res j p M hM) (fixedCocycle f hf j hjf p M hM v) =
      cocycleClass (continuous_res j p M hM) (connectCocycle j p M hM F hF) :=
  connectCocycle_same_class j p M hM _ F _ hF ((liftFixed_proj f hf p M v).trans h.symm)

omit [T2Space G] [TotallyDisconnectedSpace G] [CompactSpace N] in
private theorem connectCocycle_conj (F : M.coind₁.V)
    (hF : ∀ n : N, (coindQuot M).ρ (j n) ((coindπ M).hom F) = (coindπ M).hom F)
    (g : G) (α : N →ₜ* N) (hα : ∀ n, j (α n) = g⁻¹ * j n * g)
    (hFg : ∀ n : N, (coindQuot M).ρ (j n) ((coindπ M).hom (M.coind₁.ρ g F)) =
      (coindπ M).hom (M.coind₁.ρ g F)) :
    cocycleClass (continuous_res j p M hM) (connectCocycle j p M hM (M.coind₁.ρ g F) hFg) =
      (conjAction j M g α hα 1).hom
        (cocycleClass (continuous_res j p M hM) (connectCocycle j p M hM F hF)) := by
  rw [conjAction, map_cocycleClass α _ _ (continuous_res j p M hM)]
  congr 1
  apply Subtype.ext
  funext n
  apply (isEmbedding_coindι M).injective
  change (coindι M).hom (connectFun j p M (M.coind₁.ρ g F) n) =
    (coindι M).hom (M.ρ g (connectFun j p M F (α n)))
  rw [TopRep.hom_comm_apply, const_connectFun j p M _ hFg, const_connectFun j p M F hF,
    map_sub, ← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul, hα]
  group

variable [FiniteDimensional ℚ_[p] M.V] [T2Space M.V]
  (W : TopRep.{0} ℚ_[p] Q) [FiniteDimensional ℚ_[p] W.V]
  (e : continuousCohomology 1 (TopRep.res (j : N →* G) M) ≃ₗ[ℚ_[p]] W.V)

private def comparisonLinear : (invQ f hf (coindQuot M)).V →L[ℚ_[p]] W.V := by
  letI : FiniteDimensional ℚ_[p] (continuousCohomology 1 (TopRep.res (j : N →* G) M)) :=
    Module.Finite.of_injective e.toLinearMap e.injective
  let hX := continuous_res j p M hM
  letI := finiteDimensional_contZ1 hX
  letI : T2Space (contZ1 (TopRep.res (j : N →* G) M)) := inferInstance
  exact (e.toLinearMap.comp (cocycleClassₗ hX)).toContinuousLinearMap.comp
    (fixedCocycleLinear f hf j hjf p M hM)

omit [T2Space G] [TotallyDisconnectedSpace G] [IsTopologicalGroup Q] [CompactSpace N] in
private theorem comparisonLinear_apply (v : (invQ f hf (coindQuot M)).V) :
    comparisonLinear f hf j hjf p M hM W e v =
      e (cocycleClass (continuous_res j p M hM) (fixedCocycle f hf j hjf p M hM v)) := rfl

private def comparison (hj : Function.Injective j)
    (he : ∀ (g : G) (α : N →ₜ* N) (hα : ∀ n, j (α n) = g⁻¹ * j n * g)
      (x : continuousCohomology 1 (TopRep.res (j : N →* G) M)),
      e ((conjAction j M g α hα 1).hom x) = W.ρ (f g) (e x)) :
    (invQ f hf (coindQuot M)) ⟶ W :=
  TopRep.ofHom
    { toContinuousLinearMap := comparisonLinear f hf j hjf p M hM W e
      isIntertwining' q := by
        obtain ⟨g, rfl⟩ := hf q
        ext v
        change comparisonLinear f hf j hjf p M hM W e ((invQ f hf (coindQuot M)).ρ (f g) v) =
          W.ρ (f g) (comparisonLinear f hf j hjf p M hM W e v)
        let v' := (invQ f hf (coindQuot M)).ρ (f g) v
        let hX := continuous_res j p M hM
        change e (cocycleClass hX (fixedCocycle f hf j hjf p M hM v')) =
          W.ρ (f g) (e (cocycleClass hX (fixedCocycle f hf j hjf p M hM v)))
        let F := liftFixed f hf p M v
        have h : (coindπ M).hom (M.coind₁.ρ g F) = v'.val := by
          rw [TopRep.hom_comm_apply, invRep_apply, liftFixed_proj]
        have hFg (n : N) : (coindQuot M).ρ (j n) ((coindπ M).hom (M.coind₁.ρ g F)) =
            (coindπ M).hom (M.coind₁.ρ g F) := by
          rw [h]
          exact (mem_invariants_iff f j hjf p (coindQuot M) v'.val).mp v'.2 n
        let hj' := (Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
          j.continuous hj j.continuous.isClosedMap).isEmbedding
        let α := conjKer hj' hjf g
        have hα : ∀ n, j (α n) = g⁻¹ * j n * g := conjKer_spec hj' hjf g
        have hF := liftFixed_invariant f hf j hjf p M v
        rw [fixedCocycle_class f hf j hjf p M hM v' _ h hFg,
          connectCocycle_conj j p M hM F hF g α hα hFg, he,
          ← fixedCocycle_class f hf j hjf p M hM v F (liftFixed_proj f hf p M v) hF] }

omit [IsTopologicalGroup Q] in
include hM hjf in
private theorem comparisonLinear_surjective (hj : Function.Injective j) :
    Function.Surjective (comparisonLinear f hf j hjf p M hM W e) := by
  intro w
  let hX := continuous_res j p M hM
  obtain ⟨c, hc⟩ := cocycleClass_surjective hX (e.symm w)
  let Y := TopRep.res (j : N →* G) M.coind₁
  let hY : Continuous fun x : N × Y.V ↦ Y.ρ x.1 x.2 :=
    (continuous_coind₁_action M hM).comp
      ((j.continuous.comp continuous_fst).prodMk continuous_snd)
  let a := (TopRep.resFunctor (j : N →* G)).map (coindι M)
  let c' : contZ1 Y := ⟨_, comp_mem_contZ1 (ContinuousMonoidHom.id N) a c⟩
  have hc' : cocycleClass hY c' = 0 :=
    (subsingleton_continuousCohomology_res_coind₁ j hj M hM 0).elim _ _
  obtain ⟨F, hF⟩ := coboundary_of_cocycleClass_eq_zero hY c' hc'
  have hF' (n : N) :
      (coindι M).hom (c.val n) = M.coind₁.ρ (j n) F - F := hF n
  have hfix (n : N) : (coindQuot M).ρ (j n) ((coindπ M).hom F) = (coindπ M).hom F := by
    have h := (exact_coindι M).apply_apply_eq_zero ((c : N → (TopRep.res (j : N →* G) M).V) n)
    rw [hF' n, map_sub, TopRep.hom_comm_apply] at h
    exact sub_eq_zero.mp h
  let v : (invQ f hf (coindQuot M)).V :=
    ⟨(coindπ M).hom F, (mem_invariants_iff f j hjf p (coindQuot M) _).mpr hfix⟩
  have hc_eq : connectCocycle j p M hM F hfix = c := by
    apply Subtype.ext
    funext n
    exact congrArg (fun t : C(G, M.V) ↦ t 1) (hF' n).symm
  exact ⟨v, by rw [comparisonLinear_apply, fixedCocycle_class f hf j hjf p M hM v F rfl hfix,
    hc_eq, hc, e.apply_symm_apply]⟩

omit [T2Space G] [TotallyDisconnectedSpace G] [IsTopologicalGroup Q] [CompactSpace N] in
private theorem comparisonLinear_coindπ (u : (invQ f hf M.coind₁).V) :
    comparisonLinear f hf j hjf p M hM W e ((invQMap f hf (coindπ M)).hom u) = 0 := by
  let F : M.coind₁.V := u.val
  have hinv := (mem_invariants_iff f j hjf p M.coind₁ F).mp u.2
  have hF (n : N) : (coindQuot M).ρ (j n) ((coindπ M).hom F) = (coindπ M).hom F := by
    rw [← TopRep.hom_comm_apply, hinv n]
  have hz : connectCocycle j p M hM F hF = 0 := by
    apply Subtype.ext
    funext n
    change (M.coind₁.ρ (j n) F - F) 1 = 0
    rw [hinv n, sub_self]
    rfl
  rw [comparisonLinear_apply, fixedCocycle_class f hf j hjf p M hM _ F rfl hF,
    hz, map_zero, map_zero]

omit [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] [IsTopologicalGroup Q]
  [IsTopologicalGroup N] [CompactSpace N] [FiniteDimensional ℚ_[p] M.V] [T2Space M.V] in
include hjf in
private theorem liftFixed_sub_constant (v : (invQ f hf (coindQuot M)).V) (a : M.V)
    (ha : ∀ n : N, M.ρ (j n) a - a = connectFun j p M (liftFixed f hf p M v) n) :
    liftFixed f hf p M v - (coindι M).hom a ∈
      (M.coind₁.ρ.restrict (f : G →* Q).ker.subtype).invariants := by
  apply (mem_invariants_iff f j hjf p M.coind₁ _).mpr
  intro n
  let F := liftFixed f hf p M v
  have h := (const_connectFun j p M F (liftFixed_invariant f hf j hjf p M v) n).symm
  rw [← ha n, map_sub, TopRep.hom_comm_apply, sub_eq_sub_iff_add_eq_add] at h
  rw [map_sub, sub_eq_sub_iff_add_eq_add]
  exact h.trans (add_comm _ _)

omit [T2Space G] [TotallyDisconnectedSpace G] [IsTopologicalGroup Q] [CompactSpace N] in
private theorem exists_comparisonLinear_lift :
    ∃ r : (comparisonLinear f hf j hjf p M hM W e).ker →L[ℚ_[p]] (invQ f hf M.coind₁).V,
      ∀ v, (invQMap f hf (coindπ M)).hom (r v) = v.val := by
  let hX := continuous_res j p M hM
  let b : M.V →L[ℚ_[p]] contZ1 (TopRep.res (j : N →* G) M) :=
    (coboundaryₗ hX).toContinuousLinearMap
  let D := (comparisonLinear f hf j hjf p M hM W e).ker
  let z := (fixedCocycleLinear f hf j hjf p M hM).comp D.subtypeL
  have : T2Space (contZ1 (TopRep.res (j : N →* G) M)) := inferInstance
  have hz (v : D) : z v ∈ b.range := by
    have hv : comparisonLinear f hf j hjf p M hM W e v.val = 0 := v.2
    rw [comparisonLinear_apply, ← map_zero e] at hv
    have hv' : cocycleClass hX (fixedCocycle f hf j hjf p M hM v.val) = 0 := e.injective hv
    obtain ⟨t, ht⟩ := coboundary_of_cocycleClass_eq_zero hX _ hv'
    exact ⟨t, Subtype.ext (funext fun n ↦ (ht n).symm)⟩
  let b₀ : M.V →L[ℚ_[p]] b.range := b.rangeRestrict
  have hb₀ : b₀.range = ⊤ := LinearMap.range_rangeRestrict b.toLinearMap
  obtain ⟨s, hs⟩ := ContinuousLinearMap.exists_rightInverse_of_surjective
    (𝕜 := ℚ_[p]) (E := M.V) (F := b.range) b₀ hb₀
  let t := s.comp (z.codRestrict _ hz)
  have ht (v : D) : b (t v) = z v := by
    have h := DFunLike.congr_fun hs ⟨z v, hz v⟩
    exact congrArg Subtype.val h
  let F := (liftFixed f hf p M).comp D.subtypeL - (coindι M).hom.toContinuousLinearMap.comp t
  have hF (v : D) : F v ∈ (M.coind₁.ρ.restrict (f : G →* Q).ker.subtype).invariants := by
    apply liftFixed_sub_constant f hf j hjf p M v.val (t v)
    intro n
    exact congrArg (fun c : contZ1 (TopRep.res (j : N →* G) M) ↦ c.val n) (ht v)
  refine ⟨F.codRestrict _ hF, fun v ↦ Subtype.ext ?_⟩
  change (coindπ M).hom (liftFixed f hf p M v.val - (coindι M).hom (t v)) =
    (v.val : (coindQuot M).V)
  rw [map_sub, (exact_coindι M).apply_apply_eq_zero, sub_zero, liftFixed_proj]

variable [T2Space W.V]

omit [IsTopologicalGroup Q] in
include hM hjf in
/-- The connecting map from the fixed coinduced quotient to `W ≃ H¹(N, M)` is equivariant for the
quotient action. It is onto, and its kernel is the image of the fixed coinduced module. Both
surjections admit continuous linear sections on the underlying vector spaces. -/
theorem exists_invQ_coindQuot_comparison (hj : Function.Injective j)
    (he : ∀ (g : G) (α : N →ₜ* N) (hα : ∀ n, j (α n) = g⁻¹ * j n * g)
      (x : continuousCohomology 1 (TopRep.res (j : N →* G) M)),
      e ((conjAction j M g α hα 1).hom x) = W.ρ (f g) (e x))
    : ∃ (d : (invQ f hf (coindQuot M)) ⟶ W) (s : W.V →L[ℚ_[p]] (invQ f hf (coindQuot M)).V)
      (r : d.hom.toContinuousLinearMap.ker →L[ℚ_[p]] (invQ f hf M.coind₁).V),
      Function.RightInverse s d.hom ∧ Function.Exact (invQMap f hf (coindπ M)).hom d.hom ∧
        ∀ v, (invQMap f hf (coindπ M)).hom (r v) = v.val := by
  let d := comparison f hf j hjf p M hM W e hj he
  have hs := comparisonLinear_surjective f hf j hjf p M hM W e hj
  obtain ⟨s, hs⟩ := d.hom.toContinuousLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hs)
  obtain ⟨r, hr⟩ := exists_comparisonLinear_lift f hf j hjf p M hM W e
  refine ⟨d, s, r, fun w ↦ DFunLike.congr_fun hs w, ?_, hr⟩
  intro v
  exact ⟨fun h ↦ ⟨r ⟨v, h⟩, hr ⟨v, h⟩⟩, fun ⟨u, hu⟩ ↦
    hu ▸ comparisonLinear_coindπ f hf j hjf p M hM W e u⟩

end Connecting

end SectionConjecture.Standard

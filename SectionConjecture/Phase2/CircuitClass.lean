import SectionConjecture.PartI.PointSectionSurj
import SectionConjecture.Phase2.DecompositionDensity
import SectionConjecture.Phase2.NodeValueGenerator
import SectionConjecture.Standard.VerticalDegrees

/-!
# A Kummer function from a subdivided circuit

For §4, `lem:stable-edge-root`, of *The p-adic section conjecture*
(6 October 2026). Given a model with the chosen irrational point on a
subdivided circuit, construct a function with divisible horizontal orders
whose value at the chosen point is not an ℓ-th power. The line bundles
are allowed to come from a model over a smaller valuation ring.
-/

namespace SectionConjecture.Phase2

open AlgebraicGeometry CategoryTheory
open Standard.PicardDivisibility

variable {ι : Type} [Fintype ι] {X : Scheme.{0}} [IsIntegral X]

/-- At an interior point only the two incident components contribute to the
value of a product section. The difference of their multiplicities detects
the class in the value group. -/
private theorem detect_product {C Γ : Type} [Field C] [IsAlgClosed C]
    [Algebra C X.functionField] [LinearOrderedCommGroupWithZero Γ]
    {v : Valuation X.functionField Γ} {u w : X.functionField}
    (hu : DeepLevels.IsValueGenerator C v u) {δ : C} (hδ : δ ≠ 0)
    (huw : u * w = algebraMap C X.functionField δ)
    (σ : ι → X.Raw) (x : X) {i j : ι} (hij : i ≠ j)
    (hi : v (Scheme.toFrac x (σ i x)) = v u) (hj : v (Scheme.toFrac x (σ j x)) = v w)
    (hother : ∀ k, k ≠ i → k ≠ j → v (Scheme.toFrac x (σ k x)) = 1)
    {ℓ : ℕ} (hℓ : ℓ.Prime) (a : ι → ℕ) (ha : (ℓ : ℤ) ∣ ((a i : ℤ) - a j - 1)) :
    ∀ b, v (Scheme.toFrac x ((∏ k, σ k ^ a k) x)) ≠ v b ^ ℓ := by
  classical
  have e : v (Scheme.toFrac x ((∏ k, σ k ^ a k) x)) = v u ^ a i * v w ^ a j := by
    rw [Finset.prod_apply, map_prod, map_prod]
    simp only [Pi.pow_apply, map_pow]
    rw [← Finset.prod_subset (Finset.subset_univ ({i, j} : Finset ι)) (by
      intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      rw [hother k hk.1 hk.2, one_pow]), Finset.prod_pair hij, hi, hj]
  have eq := hu.node_pow_iff (w := w) hδ (by rw [← map_mul, huw]) e hℓ.pos
  intro b hb
  have hd : (ℓ : ℤ) ∣ 1 := by
    simpa using dvd_sub (eq.mp ⟨b, hb⟩) ha
  exact hℓ.ne_one (Nat.eq_one_of_dvd_one (by exact_mod_cast hd))

variable {k F : Type} [Field k] [Field F] [Algebra k F]

local notation "K₀" => IntermediateField.adjoin F (Kbar k F : Set (Ω F))

/-- The nonseparating construction of §4, `lem:stable-edge-root`, given
the model and node chart. A subdivided circuit has length divisible by ℓ,
and the new vertices have no extra neighbours. The given local equations
cut out the two branches at the chosen node up to units.

The field map `φ` identifies the function field of the model with `D`.
The base ring maps to the algebraic constants. Thus all valuations over
places of the original curve see the base parameter as a unit. -/
theorem exists_detected_class_of_circuit_model
    (D : IntermediateField K₀ (Ω F)) (φ : X.functionField →+* Ω F)
    (hφ : Set.range φ = D) [Algebra (Kbar k F) X.functionField]
    {R κ : Type} [CommRing R] [OAI.NumberTheory.Transcendence.StrictHenselian R]
    [Field κ] [IsAlgClosed κ] (ρ : R →+* κ) [IsLocalHom ρ]
    (f : X ⟶ Spec (.of R)) [IsProper f] (r : R →+* Ω F)
    (hr : Spec.map (CommRingCat.ofHom φ) ≫ X.fromSpecStalk (genericPoint X) ≫ f =
      Spec.map (CommRingCat.ofHom r))
    (hrk : ∀ b, r b ∈ Kbar k F) (π : R) (hπ : f.spCoord π ≠ 0) (hπ' : r π ≠ 0)
    {X₀ : Scheme.{0}} {i : X₀ ⟶ X} {f₀ : X₀ ⟶ Spec (.of κ)}
    (h : IsPullback i f₀ f (Spec.map (CommRingCat.ofHom ρ)))
    {Y : ι → Scheme.{0}} (c : ∀ j, Y j ⟶ X₀)
    [∀ j, IsClosedImmersion (c j)] (hc : ∀ x, ∃ j, x ∈ Set.range (c j))
    (hf : ∀ j k, j ≠ k → (Set.range (c j) ∩ Set.range (c k)).Finite)
    [∀ j, Smooth (c j ≫ f₀)] [∀ j, IsProjective (c j ≫ f₀)]
    [∀ j, ConnectedSpace (Y j)] (hd : ∀ j, Order.krullDim (Y j) = 1)
    {L : ι → X.Line} {σ : ι → X.Raw} (hσ : ∀ j, (L j).Reg (σ j))
    (hprod : ∃ t : X.Rawˣ, ∏ j, σ j = f.spCoord π * t.val)
    (N : ι → Finset ι) (hsym : ∀ j k, k ∈ N j → j ∈ N k)
    (h1 : ∀ j, ∀ k ∈ N j,
      ((c j).picMap (i.picMap (X.pic (L k)))).degree (c j ≫ f₀) = 1)
    (h0 : ∀ j, ∀ k ∉ N j, k ≠ j →
      ((c j).picMap (i.picMap (X.pic (L k)))).degree (c j ≫ f₀) = 0)
    {ℓ n : ℕ} [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : R))
    (hn : ℓ ∣ n) (e : ZMod n ↪ ι) (hne : ∀ z : ZMod n, z + 1 ≠ z - 1)
    (hsucc : ∀ z, e (z + 1) ∈ N (e z))
    (hsub : ∀ z, ZMod.castHom hn (ZMod ℓ) z ≠ 0 →
      ∀ j ∈ N (e z), j = e (z + 1) ∨ j = e (z - 1))
    {U : ValuationSubring (Ω F)} (hU : IsCoatom U) (x : X)
    (hx : ∀ a, φ (Scheme.toFrac x a) ∈ U)
    {u w : X.functionField} {δ : Kbar k F} (hδ : δ ≠ 0)
    (huw : u * w = algebraMap (Kbar k F) X.functionField δ)
    (hgen : ∀ a : X.Os x, ∃ (d : Kbar k F) (b t : X.Os x), Scheme.toFrac x a =
      algebraMap (Kbar k F) X.functionField d + u * Scheme.toFrac x b + w * Scheme.toFrac x t)
    (hu : Transcendental (Kbar k F) u)
    (hu' : U.valuation (φ u) < 1) (hw' : U.valuation (φ w) < 1)
    {O : ValuationSubring (Kbar k F)} {ϖ : Kbar k F} {t : ℝ}
    (hT : DeepLevels.HasTorsionValues O ϖ) (hϖ : ϖ⁻¹ ∉ O)
    (ht : 0 < t) (hti : Irrational t)
    (hl : DeepLevels.AtLevel O ϖ u t (U.valuation.comap φ))
    (z : ZMod n)
    (hz : U.valuation (φ (Scheme.toFrac x (σ (e z) x))) = U.valuation (φ w))
    (hz' : U.valuation (φ (Scheme.toFrac x (σ (e (z + 1)) x))) = U.valuation (φ u))
    (hother : ∀ j, j ≠ e (z + 1) → j ≠ e z →
      U.valuation (φ (Scheme.toFrac x (σ j x))) = 1) :
    ∃ g ∈ D, (∀ (P : Place k F) (V : ValuationSubring (Ω F)), LiesOver k F V P →
      ∃ b ∈ D, V.valuation g = V.valuation b ^ ℓ) ∧
      ∀ b ∈ D, U.valuation g ≠ U.valuation b ^ ℓ := by
  let : IsAlgClosed (Kbar k F) := IsAlgClosure.isAlgClosed k
  have : MulArchimedean U.ValueGroup := mulArchimedean_valueGroup_of_isCoatom U hU
  have : ∀ j, IsProper (c j ≫ f₀) := fun _ ↦ IsProjective.isProper _
  obtain ⟨a, hreg, hvert, hdeg, ha⟩ := exists_vertical_section_of_circuit
    f π hπ i f₀ c hd hσ hprod N hsym h1 h0 hn e hne hsucc hsub
  have hcoord := hl.isValueGenerator_of_node (A := X.presheaf.stalk x) (w := w) hT hϖ hu ht hti
    hu' hw' ⟨δ, huw⟩ (fun b ↦ (U.valuation_le_one_iff _).mpr (hx b)) hgen
  have hij : e (z + 1) ≠ e z := by
    intro h'
    have he := e.injective h'
    exact hne z (he.trans ((eq_sub_iff_add_eq).mpr he))
  have hdet := detect_product hcoord hδ huw σ x hij hz' hz hother Fact.out a (ha z)
  obtain ⟨g, hg, hgu⟩ := exists_detected_function ρ f h c hc hf hd hℓ hreg hdeg φ r hr
    π hvert U x hx hdet
  have hmem (y) : φ y ∈ D := by
    change φ y ∈ (D : Set (Ω F))
    rw [← hφ]
    exact Set.mem_range_self y
  refine ⟨φ g, hmem g, ?_, ?_⟩
  · intro P V hV
    have hv (b : R) : r b ∈ V := coe_mem_of_liesOver hV ⟨_, hrk b⟩
    have hvπ : r π ∉ V.nonunits := by
      rw [V.mem_nonunits_iff_or]
      exact fun h ↦ (h.resolve_left hπ') (coe_mem_of_liesOver hV ⟨_, inv_mem (hrk π)⟩)
    obtain ⟨b, hb⟩ := hg V hv hvπ
    exact ⟨φ b, hmem b, hb⟩
  · intro b hb
    have hbr : b ∈ Set.range φ := by rw [hφ]; exact hb
    obtain ⟨b, rfl⟩ := hbr
    exact hgu b

end SectionConjecture.Phase2

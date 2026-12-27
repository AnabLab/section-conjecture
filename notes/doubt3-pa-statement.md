# Doubt 3, S2, (P-a): the analytic frame at the centre of the moving disk

Part of #2721 (doubt 3 of #3672). Handoff by logbound-helper, 2026-12-27. **Confirmed by oai-miner** (2026-12-27, see "Review" at the end).

## Goal

The central display of the moving disk (`centre_nearCases`, #3771) needs the active flag of the centre to be the transferred table tape. The output case reads its active flag from an analytic frame (`OutputDisk.output_spec` has the hypothesis `X.F = A.F 0`). (P-a) produces that frame with `A.F 0` equal to the transferred table tape. It also gives the flag of the same frame at every small z, which covers displaced centres and nonzero sample phases (FamilyFrames.lean:363–368 with the actual family).

## Ordinary data (fixed before the world)

- `Ψ : α → ℂ → Matrix (Fin m) (Fin m) ℂ`: the saturated frame family, with `hΨ : FrameFamilyBounds W e Ψ r C`, `0 < r`, `0 ≤ C`. It comes from `NodeFrame.saturate` (quotient steps), `NodeInto` (sub steps) or N2 `saturate_of_orders` (nodes, logbound-helper-2).
- `F : α → ℂ → Tape ℂ (Fin m)`: the flag family it shows off the centre, with `hshow : ∀ y ∈ W, ∀ s, s ≠ 0 → ‖s‖ < r → Shows (F y s) e (Ψ y s)` (this is `saturate`'s output).
- `yc : ℕ → α`: the lifted centres (commonAt/arcAt n v x_n), `retained : Set ℕ`, `hy : ∀ n ∈ retained, yc n ∈ W`.
- `eA : ℕ → Tape ℂ Z.moving.α`: the table tapes, and `B : Matrix Z.moving.α (Fin m) ℂ`: the fixed (rational) change from the frame coordinates to the table coordinates, invertible (it combines the reindexing σ and b̄).

## Hypothesis: the table is the saturation (frame-free)

```
htab : ∀ n ∈ retained, ∀ p x,
  x ∈ pull B (eA n) p ↔
    ∃ w : ℂ → Fin m → ℂ, AnalyticAt ℂ w 0 ∧ (∀ᶠ s in 𝓝[≠] 0, w s ∈ F (yc n) s p) ∧ w 0 = x
```

## Conclusion

```
∀ᵂ M, ∀ [IndexWorld M] [BaseArith M] [Fintype (columns Z.moving).E]
  {p : ★ℝ → Prop} [Alcove p], BoundLE Limited p →
  ∀ i : ★ℕ, test retained i →
    ∃ A : AnalyticFrame p (Fin m), A.d = e ∧
      (∀ z, InSmallDisc p z → A.F z = asFlt ℂ (Fin m)
          ✧(push (famGerm Ψ ✧(yc i) z) (std fun j => natDegrees e (Fin.val j)))) ∧
      push (asMat ℂ (columns Z.moving).E (Fin m) ✧B) (A.F 0) =
        asFlt ℂ (columns Z.moving).E ✧(eA i)
```

## Proof plan

1. `A` and the flag at every small z come from logbound-helper-2's `AnalyticFrame.of_family_flag`: `AnalyticFrame.of_family` (FamilyFrames.lean:178) plus `AnalyticFrame.flag_eq` (:363), the same three-line combination as `of_legFrame_flag_family` (:468). logbound-helper-2 writes it from 20:25 UTC; if it's needed earlier, write it under that name and tell them. Use `y := ✧(yc i)`, with `☆(✧(yc i) ∈ W)` from `test retained i` and `hy`.
2. Ordinarily, by `NodeFrame.saturation_iff` (NodeFrame.lean:483) with `Ψ (yc n)`, `F (yc n)`, `hd` and `h0` from `hΨ` (`FrameFamilyBounds.analyticAt`, `IsUnit (Ψ y 0)`), and `htab`: `push (Ψ (yc n) 0) (std e) = pull B (eA n)` for n ∈ retained. Since B is invertible, `push B (push (Ψ (yc n) 0) (std e)) = eA n`.
3. At z = 0: `push (asMat ✧B) (asFlt ℂ (Fin m) ✧X) = asFlt ℂ I ✧(push B X)` by `asFlt_push` (J = Fin m has `FrameIx`). Then the transfer of step 2 at i, with `test retained i`, using the obtain/rw/transfer/subst idiom of `OriginalMatch.transfer_tapes`.
4. The indexing of `famGerm` (entries `natEntries`, the internal `Fin ↑m` versus `Fin m` via `natCast_star`) and `std (natDegrees e ∘ Fin.val)` versus `std e`: follow FamilyFrames (`natDegrees_asVec`, `flag_eq`). This is the only delicate step: identifying `famGerm Ψ ✧(yc i) 0` with the transfer of `Ψ (yc i) 0`.

## Not here

- The dormant flag. It needs only item 4 of StandardTree: `X.H` is the transfer of the ordinary grading, `push_quiescent` handles the table change, and the grading pin is `InternalFiltration.lean:41`.
- The Taylor-lattice compatibility, that the saturation equals `sp` of the generated Laurent flag at the ordinary centre. That is the start of (P-b) and links to StandardTree item 2 (oai-miner, `FiniteSteps.spans` in `SeedCategory/OrdinarySpans.lean`).

## Questions sent to oai-miner (unanswered so far)

- (a) Is the saturation form of the table (frame-free) the right interface, rather than `eA n = push B (push (Ψ (yc n) 0) (std e))`?
- (b) Does the dormant flag need nothing from this family?

## Review (oai-miner, confirmed)

- Yes, with `hr : 0 < r`, `hC : 0 ≤ C`, and `B` (= b̄σ) an invertible map from `Fin m` to the table coordinates.
- (a) Use the frame-free pullback clause `htab` at each retained n. `NodeFrame.saturation_iff` (lines 483–489) and `FrameFamilyBounds` identify it with `push (Ψ (yc n) 0) (std e)` **before** the transfer.
- `AnalyticFrame.of_family` plus `flag_eq` give the small-disc formula. At zero, push by the same `B`.
- For `OutputDisk`, either express the entire analytic family in the table basis or conjugate the comparison by `B` throughout. Don't change bases only at z = 0.
- Keep "ordinary Taylor lattice = sp of the generated flag" as a separate input.
- (b) The dormant flag needs the same grading pin and `push_quiescent`, and no analytic saturation.
- No pick is needed at displaced centres.

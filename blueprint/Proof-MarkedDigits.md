# Which digit operations preserve a marked reading?

The question occurs twice in the comparison for a varying endpoint. A generator changes the labels on the Tate lines, and the analysis of a shear compares two operations on the low and high digits. There is a finite obstruction to interchanging these arguments. The construction in [the scalar calculation](../manuscript/trrank.tex#L100-L125) and [the calibration](../manuscript/trcal.tex#L194-L234) avoids it. The [lattice calculation](Proof-ColdQuotient.md) explains how to transport the measured subgroups as well.

Use $r=\log K$ for the logarithm of the physical scale. All assertions of vanishing error below are in normalized distance. Count both real words for one complex channel, with the imaginary sign in the character pairing on the **whole** words, as in [M, 2191–2205](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/build/main.tex#L2191-L2205).

## A test that fails for a large change of generator

Consider one real cyclic label $y+2^L z$ with $L$ low and $H$ high bits. Put the lower bits at one top and the upper bits at a top one unit hotter. Set $d=\max(L,H)$ and $s=\min(L,H)$. The wire unit $1+2^d a$ with $a$ odd has inverse $1-2^d a$ modulo $2^{L+H}$. On labels its contragredient changes precisely the block of $s$ most significant bits of $z$ by the rule

$$
z_s\longmapsto z_s-a y_s\pmod {2^s},
$$

where $y_s$ denotes the $s$ lowest bits of $y$. The old and new high blocks are independent and uniform. Indeed the pair is an invertible linear change of $(y_s,z_s)$ over $\mathbb Z/2^s$. Holding either hot block fixed, the other can be used as its cold complement by a conditional permutation. In these common product coordinates the two readings interchange the tops on this pair. The [template rules](../manuscript/pometric.tex#L14-L45) give squared distance

$$
\frac{2s\log 2}{r}.
$$

It can stay bounded away from zero. Restricting the unit to be $\chi^R$ with $R$ fixed and positive does not fix this. For large $d$, take $\chi=1+2^{d-v_2(R)}$. An odd power preserves the valuation of the difference from one. Each squaring raises it by one since the valuation starts at least two.

This example tests an inference from the shape of a unit alone. It says nothing about which generators occur at selected embeddings. It shows why [S, 8292–8296](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L8292-L8296) requires the actual arithmetic marking.

There is a useful smaller class of changes. For a bounded number of equal-length words with a common cut and an integral matrix $A$ invertible over $\mathbb Z$, the high statistic changes to

$$
z'=Az+\left\lfloor Ay/2^L\right\rfloor\pmod {2^H}.
$$

Each component of the floor has at most $2\|A\|_\infty+2$ values for the maximum row-sum norm. Apply the same argument to $A^{-1}$. If both norms are $K^{o(1)}$, the two conditional entropies are $o(r)$. Heating from a common uniform top gives vanishing normalized error by [A, the common-start estimate](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex#L7750-L7764). Even for a sign the two changes need not coincide exactly. Negation takes the word $0001$ to $1111$, whereas negating its two two-bit pieces gives $0011$.

## Where the scalar lines come from

Read [the shifted polynomial system](../manuscript/trperiod.tex#L1234-L1259) together with [the scalar inputs and outputs](../manuscript/trrank.tex#L45-L115). With $m_0=200R+E$, the initial scalar factors before any logarithm transport are as follows.

| Factor | Ordinary degree $j$ | Tate index $a$ | Marker |
|---|---|---|---|
| $D_{S,\mu}$ on the long list | $0,\ldots,R-1$ | $R+j$ | $m_0+200j$ |
| $I$ on the long list and $C,X,N$ where used | $0$ | $R$ | $m_0$ |
| Each output | $0,\ldots,2R-2$ | $j$ | $200j$ |

Only the output constants have index zero. They have trivial generator action. For each positive index, [S, the Legendre calculation](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L8297-L8393) supplies a marked Tate line from $(\operatorname{Sym}^{2a}H^1)(a)$. In its two-dimensional input let $\xi,\psi$ be the characters of the image and quotient of the nilpotent operator. Conjugating the operator and using the pairing give $\xi/\psi=\chi$ and $\xi\psi=\chi^{-1}$. Hence $\psi^{2a}\chi^a=\chi^{-a}$. Use the primitive generator in the saturated weight subquotient, with the fixed lattice adjustment. The ambiguity in $\psi$ has disappeared.

The active generator change thus acts by $\chi^{-a}$ on wires and $\chi^a$ on labels. The coordinates of a fixed wire change by the inverse action. This matches [S, the convention](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L8243-L8258). For marker $m$, prepare the natural state with marker $a$ on the equal-width preimage band, whose upper endpoint tends to $J_{\rm band}-m+a$. Choose room for all these bands before fixing the cusp depth. The shift in [S, 8412–8426](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L8412-L8426) just identifies the ordered digits of equal widths. On $2^\ell\mathbb Z_2/2^{\ell+b}\mathbb Z_2$ multiplication by a unit is multiplication modulo $2^b$ in the indicated coordinates. Extracting high bits from a word with arbitrary lower bits still present would be a different operation.

Make the separate shifts **before** mixing the different degrees. At the identity the map from arithmetic to geometric coordinates is now $S_\chi P(Z)=\chi^{-D_0}P(\chi^{-1}Z)$ on a block of offset $D_0$. The common generator and the same coordinate roots at a junction give the same affine change on both copies of $D$, with the twist of index $R$ included. This is the use of the [junction computation](../manuscript/pojunction.tex#L34-L153). A common translation of all markers on the moving diagram by $m_0-R$ commutes with its finite linear changes. One can start [generation](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/build/main.tex#L4399-L4441) on the already twisted transverse system, since the twist translates the indices and preserves transversality. This leaves the external generators in the comparison calculation of type $(0,0)$.

## Why the initial conjugation preserves the calibration

At each fixed displaced point take the ordered integral generators of [M, 6261–6284](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/build/main.tex#L6261-L6284). Reserve the corresponding external coordinates in the same order. A shear on wires has the form $(v,w)\mapsto(v+B w,w)$, and on labels $(m,e)\mapsto(m,e-B^*m)$. Changing the main frame changes the matrix of the displayed generators. It does not require any basis change of the external coordinates.

If $b_v$ is the main change at a vertex, the Taylor step on a path becomes $b_{v'}T_{vv'}b_v^{-1}$. Adjacent changes cancel, including at the return. This uses equivariance of the finite differentiated matrices and truncations, without inverting a rectangular step. Both loop matrices and the doubled shear word therefore transform by the same initial conjugation. See [the basis changes](../manuscript/basischange.tex#L34-L68) and [the two sectors](../manuscript/trcal.tex#L194-L234).

Write $J$ for the central translation and $T$ for the cap width. In the point $E$ of the calibration, the external tops are $J,J+T$, the main coordinates are at a uniform origin and the mode coordinates are untouched. The initial conjugation fixes $E$ exactly, however large the main marking. In particular $d(E,U_\gamma E)^2$ is independent of $\gamma$. This conclusion does not extend to the eventual marked scalar state, nor does the proof need such an extension.

## Two estimates involving carries

First work in a bounded geometric chart at an auxiliary section. Use the actual external scalar assignment. The generator shear respects both flags on the sum, and both it and its inverse are bounded there. The [flag rule](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/build/main.tex#L2314-L2362) and [pushforward calculation](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/build/main.tex#L2400-L2413) give vanishing displacement, also on the smaller band. Translate and [recenter both factors](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex#L14025-L14054) within the prescribed caps. A large main marking transports this distance estimate by isometry. It need not itself have a bounded integral representative.

Only now replace the external factor by its step, as in [M, 7991–8018](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/build/main.tex#L7991-L8018). To apply [A, 14199–14215](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex#L14199-L14215) with the two translated tops choose $U\ge J+T$ with $J\ge0$. In both intervals the step controls a fresh origin by a tap at zero. The two subtractions $P=Y-X$ on whole and split coordinates differ by a borrow in each real word. Starting with $P[0,0]$ gives the same point, since the change is a conditional permutation of a fresh origin controlled by $X$. Heat the fresh statistic to $U$ in the two descriptions. With $m$ real words, each statistic determines the other up to at most $2^m$ possibilities. The common-start estimate gives a discrepancy at most

$$
2U\sqrt{m\log 2/r}.
$$

Grouping replicas multiplies the entropies and their normalization by the same number. The subsequent common negative flow is contractive. In the split description the product rule gives the desired two tops with finite bottom. This is a **one-sided estimate** between the genuine capped assignment and the product in its own split law. A cap on the pulled-back step for the old law is unnecessary. Compare [the one-sided and two-sided inequalities](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/ResidueLength/StepComparison.lean#L22-L80).

At the ideal shear a different argument determines the length in [M, 8187–8226](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/build/main.tex#L8187-L8226). The new external label is the old one plus $A_1m'$ for uniform main label $m'$. The integral generator matrix has nonzero determinant with bounded valuation in the fixed charts. By the adjugate identity its image contains $2^b$ times the whole external module for a fixed $b$. Conditional on the entire old label the new one is uniform on a coset of that image. Dropping $b$ low bits per coordinate leaves every retained pattern with the same number of completions in that coset. Thus the retained new reading is independent of the old one. This holds jointly for both temperatures. Dropping the same bits in both readings costs $O((J+T)\sqrt{m b\log 2/r})$ in distance, also along the segments by convexity. In product coordinates the two retained segments at fraction $s$ have squared distance twice $s^2$ times the retained squared length. In particular, the ideal shear can have a large displacement.

Finally the [arithmetic approximation](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/build/main.tex#L8228-L8333) uses the calibrated diagonal and the common finite meshes. The mesh error and the interpolation error are estimates at infinity, with the number of occurrences fixed before the accuracy multiplier is chosen in [the joint construction](../manuscript/pojoin.tex#L43-L116). At a matched finite place use the full finite permutations on identically marked inputs, including the same roots and ancillary registers. Neither of the two asymptotic estimates authorizes an approximate replacement of a finite gate there.

This verifies the use of the cited comparison and seed results at these changes of coordinates. It leaves the simultaneous realization and cost bounds for the entire arithmetic list as separate obligations.

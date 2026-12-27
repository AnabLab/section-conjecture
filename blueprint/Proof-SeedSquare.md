# Recovering the moving seed from first moments

[All checks](ProofChecks.md) · [Disk and windows](Proof-ComplexWindow.md) · [The comparison square](../manuscript/trcal.tex#L192-L347) · [The statements in M](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/build/main.tex#L7955-L7962)

25 December 2026 · §§19–21 and Appendix A

**Result.** The diagonal of the doubled operator recovers the seed with the stated mean-square accuracy, uniformly in the number of internal markings. Two features of the proof matter. Only the arithmetic comparison points require uniformly small quadratic tails. On the punctured line the inequality is first for a conditioned exit distribution, and one needs the direction of comparison which bounds Haar measure by that distribution.

This checks the deduction from the variation, calibration, annular and finite realization results in the pinned papers. It includes the checks needed to apply them to each occurrence. The arithmetic determination of the corresponding marked matrices and the scalar transport to the final point are separate steps.

## 1. What one can prescribe

Use signal units throughout the metric argument, with the same positive divisor for both directed volume increments, thresholds and distances. A fixed change for the cap width rescales every distance by the same number. Write $r=\log k$. At an occurrence let $o$ have the main and external origin with passive reference, $E$ the external digit reading on this background, and $B$ the same reading with the realized seed on the main and associated passive registers. Put

$$
 a=d(o,E),\qquad D_0=d(E,B),\qquad V=UE,\qquad \Delta=d(E,V)^2.
$$

Here $U$ is the doubled loop. The external system has one complex wire per complex main wire. Both real copies use the same integral shear. Keep this pairing separate from the two sectors of the loop formula.

* [The chosen paths](../manuscript/trmark.tex#L163-L186) transport a basis at a fixed positive line coordinate $c$. Transporting the whole list preserves its independence. On the compact subcharts the integral determinants belong to a fixed finite nonzero set. Shrink the subcharts about the distinguished lifts to preserve the margin at $c$ in both directions of each step. At the sampling radius the required separation is between adjacent vertices and from punctures. Limiting distinctness gives a fixed margin except at a cusp, where the prescribed radius is $\exp(-Ck)$. These are precisely the two different conditions on [the paths in M](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/build/main.tex#L7143-L7172).
* Write $L_\pm=d_0m_\pm\log(2)/r$ for the lower and upper digit counts in the units of [the seed profile](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/build/main.tex#L7885-L7953), with $d_0$ the number of real wires. Before translation the cold-to-seed square is $T^2L_++o(1)$ and the corresponding length is $TL_++o(1)$. Translating by $J$ adds $2JTL_++J^2(L_-+L_+)+o(1)$ to the square. Thus $D_0^2=J^2L_-+(J+T)^2L_++o(1)=a^2+o(1)$, including if $a\to0$. The count bound gives $a=O(1)$. Since the external readings are centered,
  $d(o,B)^2=a^2+D_0^2$ even if a chosen finite representative on the main registers has a small center error. This uses the product of the external representative with the **whole** main and passive representative.
* Each loop step has the rectangular form in [the marking rule](../manuscript/trmark.tex#L269-L305). The left and right frame factors use the same frame at a shared vertex. A change there gives inverse permutations on the two adjacent matrices. They pass through the two truncations and the return translation, and conjugate the inserted arithmetic shear. At the initial vertex the result is conjugation on the main labels in both sectors. The [four-factor product](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/build/main.tex#L7254-L7269) is invertible with determinant one even for singular truncated transports. Conjugation fixes $E$ and preserves distance. Therefore $\Delta$ is identical for all these markings, including changes of cusp determination. This is an identity before applying any residue. Large entries of an arbitrary marking do not enter the integral determinant test.

## 2. The energy and placement of the quantifiers

The pure variations have fixed ranks, grid range and bounded number of punctures. The [variation bound in A](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex#L13471-L13492) is $o(r/k)$ times the hyperbolic area, which is bounded. The raw conversion contributes $k^2/2$. The hyperbolic Lipschitz bound is $\exp(O(k))$. The preceding separation gives [the hole bound H6](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex#L14830-L14869) with one sufficiently large fixed exponent in the hole radius. All energies on a cover are divided by its degree. Include the ordered tuple of **all** lifted hole values in the comparison. For a disconnected frame cover one can start on one component and use equivariance on the others as in [M](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/build/main.tex#L7291-L7311).

After fixing the grids, bound these energies by $E_kkr/2$ with $E_k\downarrow0$. This uniformity is justified by the uniform rank, area, grid and separation bounds. Equivalently a sequence violating the bound along a subsequence still satisfies the hypotheses of H6. The charts are finite and their pertinent closures are compact. Use the remaining $E_kkr/2$ for finite realization. Choose a retained dyadic $\eta_k\downarrow0$ sufficiently slowly, with $E_k/\eta_k\to0$. Any other finite list of rates tending to zero can be included in this choice. For example, round up a slowly decreasing majorant of the square root of the maximum of their tail suprema. At each scale the choices can be capped by any fixed small positive upper bound for all sufficiently large $k$.

At $\eta_k\sqrt r\le\lambda D<2\eta_k\sqrt r$ and $R_*=k\sqrt r$, [H7](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex#L14851-L14869) bounds the normalized leak per input mode by

$$
 C\left(\frac{E_kkr}{R_*\lambda D}+\frac{k\lambda D}{R_*}\right)
 \le C(E_k/\eta_k+2\eta_k).
$$

At the auxiliary sections the Hodge shear preserves the two flags. Carry out its comparison **before** replacing the external assignment by the reading. Both operands can then be translated and recentered together on their common caps. The bounded borrow loss from changing the cyclic law is $O(r^{-1/2})$ in distance. It is added outside the energy quotient, by [M, the permutation steps](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/build/main.tex#L7991-L8018). This order avoids a hypothesis of a cap for a split digit reading in the original additive law. Subadditivity in the loop and equality of volumes give vanishing first absolute moments for the displacements of $o$ and $B$.

Choose $\eta_k$ before selecting the phase nets. [M, continuity](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/build/main.tex#L7557-L7582) gives a modulus at fixed $k,\eta_k$ uniform in the replica number. This uses the common small rank of the positive Taylor orders in the normalized coordinate. An exponential bound on matrix norms alone would give no such mesh. Put all net tests and the indicated energies in the finite list with their own tolerances. Double in the centered completion and choose representatives afresh at the final replica number as in [M](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/build/main.tex#L7711-L7784). The assertion holds at every sufficiently large dyadic replica number. Only then construct $U$. This is the reason a fine net or large frame cover can increase the required replica without multiplying the error.

## 3. What the first moment really proves

For a directed comparison let $F_{xy}(v)$ be its call function, the expectation of $(X-v)_+$ in the relative law. In these units $2\int_0^\infty(F_{xy}+F_{yx})=d(x,y)^2$. Immediate passage from first to second moments fails even for centered laws. For example assign mass $1/(2m^2)$ at each of $\pm m$ and the rest at zero. The first absolute moment tends to zero and the second moment equals one.

For $o,E$ and their images one has uniform quadratic tails by [M, the two controlled operands](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/build/main.tex#L8062-L8078). Indeed the origin bound involves a logarithm of size at most $O((1+Ck)\lambda D/R_*)$ after the cloud limit, and the template amplitudes stay bounded. Common passive factors can be cancelled. Thus $d(o,Uo)=o(1)$ by truncating the second moment of this displacement. Isometry gives $d(o,V)=a+o(1)$.

For $x=B,UB$ consider
$$
 G(x)=d(x,V)^2-d(x,o)^2.
$$
Over thresholds $[0,h]$, changing $x=B$ to $UB$ changes the integral for $G$ by at most a fixed multiple of $h$ times the first absolute displacement moment, by the triangle inequality for directed increments at threshold zero on the changed leg. For $v\ge h$ and $0<\gamma<1/2$ apply the same triangle inequality with the threshold divided between the two legs:
$$
 F_{xV}(v)-F_{xo}(v)
 \le F_{xo}((1-\gamma)v)-F_{xo}(v)+F_{oV}(\gamma v).
$$
The first difference on the right is nonnegative. Its integral on the whole positive axis is $\gamma/(1-\gamma)$ times the integral of $F_{xo}$. This is $O(\gamma)$ since distances from $B$ and $UB$ to both reference points are bounded. The second term integrates on this tail to at most
$$
 \gamma^{-1}\int_{\gamma h}^\infty(F_{oV}+F_{Vo}).
$$
Use the same argument with $o,V$ interchanged for the opposite sign, and reverse both comparisons for the other direction. Thus at fixed $\gamma$ one can take $h$ large and then let the displacement moment tend to zero for this $h$. Finally send $\gamma$ to zero. The only tail to be made uniformly small is that for $o,V$.

Consequently $G(B)=G(UB)+o(1)$, and
$$
 d(B,V)^2=D_0^2+o(1)
$$
since $d(UB,V)=D_0$ and $d(UB,o)=d(B,o)+o(1)$. Apply the CAT(0) quadrilateral inequality to $o,E,B,V$. Subtracting $a^2+D_0^2$ for the other diagonal gives $\Delta\le a^2+D_0^2+o(1)=2a^2+o(1)$. This is [the upper estimate in M](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/build/main.tex#L8079-L8119). Its left side is independent of the geometric representative, so the arithmetic modulus extends it to every phase. In particular it does not require a continuous choice of realized seeds.

## 4. The lower estimate with the same angular law

Fix a sampling angle $u$ and take the line annulus $\exp(-Ck)<|w|<c'$ with $0<c<c'$ as above. The starting point $c$ and outer circle can be held fixed for all $u$ in this comparison.

At $c$ the closed disk of radius four about the step end in normalized coordinates lies in a flat chart. Cauchy's inequality on that chart gives a bound $C_k\exp(C_2D)$ on the continued section for unit input. Truncating through $C_1D$ terms on radius two gains $2^{-C_1D}$. Returning to the initial Taylor basis costs at most another exponential in $D$ with fixed exponent. Thus one $C_1$ suffices for exponential accuracy, since $C_k$ is independent of $D$ and representation multiplicity. This is [the short-step estimate](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/build/main.tex#L7271-L7289). At the outer circle the scaled log bound is $O(\eta_k/k)$ after the cloud limit, since the logarithmic radius is fixed. The reading along the radial interpolation is centered. These are the accuracy, growth and volume hypotheses of [the annular calculation in A](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex#L15753-L15866).

Let $\nu$ be exit law at the inner circle conditioned on reaching it. Its probability weight is
$$
 h=\frac{\log(c'/c)}{Ck+\log c'}\asymp 1/k.
$$
In the two directed call estimates the threshold at $c$ is $hs+(1-h)b$, with $b=O(\eta_k/k)$. Integration of both signs gives
$$
 \|(|X_c|-(1-h)b)_+\|_2^2\le h^2\mathbb E_\nu\Delta .
$$
The tangent comparison gives $\|X_c\|_2\ge h\,d_{\rm ideal,tan}$. Thus the lost distance after division by $h$ is at most $b/h=O(\eta_k)$. A mere $o(1)$ outer error would be insufficient.

In a Betti marking the shear adds a linear function of the main characters to the external characters. Its image contains the multiples of $2^b$ for $b$ bounded by the 2-adic valuation of the fixed determinant. Here $b$ denotes the digit count only. Conditional on the old external label, every allowed string of the bottom $b$ bits in its resulting coset admits every choice of higher bits with the same multiplicity. Drop these bits per coordinate, or all the bits of a shorter coordinate. The retained new reading is uniform independently of the old one. The two retained readings thus lie on independent factors, also when their two temperatures differ across a digit cut. The lengths agree and both are centered. The discarded distance $O(r^{-1/2})$ also bounds the tangent error, by contraction along segments from the origin. The direct sum of the two sectors then gives $d_{\rm ideal,tan}\ge\sqrt{2}a-o(1)$ by [M](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/build/main.tex#L8186-L8220).

The angular law in that calculation is the law of the actual cloud diagonal. For each fixed threshold a violating sequence of phases for uniform convergence would have a phase ultralimit, contradicting the varying-phase clause of continuity. Integrate first over a bounded interval of thresholds on a finite mesh, then use quadratic tails for the diagonal. Inertia only changes the main labels on the origin. The conditioned measure on the base circle can therefore be lifted uniformly over the root sheets. For any arc, its unconditioned exit probability is a positive harmonic function of the starting point, or identically zero. Its average on $|w|=c$ is $h$ times the angular fraction of the arc. Harnack on a fixed subannulus gives
$$
 \text{Haar}\le K\nu
$$
for a fixed $K$ independent of $k,u$. This direction also holds after the uniform lift. The same $\nu$ works at every $u$, as required by [`Lower`](../SectionConjecture/LogBound/SeedEstimates/Average.lean#L33-L45).

For $X=2a^2-\Delta$, the annular lower estimate gives $\mathbb E_\nu X\le o(1)$. The pointwise upper estimate on the diagonal gives $X_-\le o(1)$. Hence $\mathbb E_{\rm Haar}|X|\le K(\mathbb E_\nu X+2\mathbb E_\nu X_-)=o(1)$. Integrate over $u$. This is [the absolute deficit](../manuscript/trcal.tex#L289-L311) used in preparation.


## 5. One recovery estimate for all markings

Take fixed $Z\ge2$, $b=1/Z$, and let $E'$ have the external temperatures multiplied by $Z$. Thus $E=[o,E']_b$. The CAT(0) inequality first gives
$$
 b d(V,E')^2\ge\Delta-(1-b)d(V,o)^2+b(1-b)Z^2 a^2.
$$
Substitute this into the negative term in the CAT(0) bound on the other segment. Since $d(B,E')^2=D_0^2+(Z-1)^2a^2$,
$$
\begin{aligned}
 d(B,[V,E']_b)^2
 &\le (1-b)d(B,V)^2+b d(B,E')^2-b(1-b)d(V,E')^2\\
 &\le (1+(1-b)^2)a^2-(1-b)\Delta+o(1)\\
 &\le b^2a^2+(1-b)|2a^2-\Delta|+o(1).
\end{aligned}
$$
The two terms $b(Z-1)^2$ and $b(1-b)^2Z^2$ cancel. The order of choice matters because the error here is for fixed $Z$.

At a net point the right hand side works for every marking. For arbitrary angles apply the estimate at a nearest net point, using the modulus of the arithmetic diagonal and full expression and the disk mesh. For the true geometric comparison pull the entire diagram back to the same integral Betti frames first. Residues use the same subspaces and only the bounded number of cyclic generators matters in the carry estimate. The last permutation puts the output in the nominated frame. Hence the disk to which we compare is common. The sum of the square roots of the last bounds, over seed occurrences, controls the **maximum** of the resulting errors at the given angles. Use product isometry in each argument and convexity along geodesics. The $L^2$ norm of each summand is at most $a/Z+o(1)$. Choose $Z$ for the bounded sum of the amplitudes in the tree with room for disk, mesh and clipping errors, as in [the uniform estimate](../manuscript/trcal.tex#L349-L389). Neither the number of angles in the mesh nor the size of the marking fibre multiplies the final error.

**For formalization.** [`SeedEstimates.mesh`](../SectionConjecture/LogBound/SeedEstimates/Average.lean#L66-L80) only needs side estimates on a finite net. In [`CalibratedSides.tests`](../SectionConjecture/LogBound/CalibratedSides/Tests.lean#L54-L75) one may supply the comparisons phase by phase, then impose the finite intersection for a chosen net. With fixed amplitude bound $A$ and density constant $K$, choose the side accuracy $\epsilon\le1$ so $24(6+5K)(A+1)\epsilon$ is at most the square of the error budget. The [rate](../SectionConjecture/LogBound/CalibratedSides/Rates.lean#L26-L50) enters the earlier slow choice of $\eta_k$. The [flatness field](../SectionConjecture/LogBound/CalibratedSides/Application.lean#L29-L39) follows from determinant one by [`Mov.flat_of_det`](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/OperatorBounds/ElementaryActions.lean#L47-L54). Identifying the actual marked loop with a [`Pair`](../SectionConjecture/LogBound/CalibratedSides/Loops.lean#L37-L57), including the path lifts and the external reading, remains a separate formal construction.

There are two further checks on that formal construction.

1. [`Last.dist_le`](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/HodgeBounds/ShortTrails.lean#L88-L93) asks for a fixed bound **before** division by $\sqrt{\log k}$. A statement $o(\sqrt{\log k})$ would not imply it. For the auxiliary Hodge vectors use [`Plays.hit` and the localized shear estimate](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/HodgeBounds/ProfileMarks.lean#L58-L115) in the prescribed grid. The factor is bounded in terms of the fixed rank and cap width times the polarization gauge. Compute that gauge for the finite list of vectors in the Betti charts, where it is bounded, and apply [`gauge_change`](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/HodgeBounds/ArchChart.lean#L68-L92) for changes of trivialization. This bound comes before replacing the external assignment by the split reading.
2. [`Leg`](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/HodgeBounds/Lane.lean#L38-L48) needs one cover for all replicas at the particular step. Fix the scale, the sampled chart and phase and one connected component over the line through the chosen lift. Restrict the **whole** rectangular frame to this component. Restriction keeps the identity $FF'=1$ and equivariance for its stabilizer. It does not mean dropping coefficients outside the stabilizer from the group algebra. At fixed level every term acts by repetition of a permutation. Thus both the pole divisor and compact operator bounds in [the frame requirement](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/HodgeBounds/Lift/FamilyTaylor.lean#L23-L34) can be independent of the number of replicas, even though the representative matrices have different sizes.

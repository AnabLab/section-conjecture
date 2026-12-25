# One calibrated disk and one set of windows

[All mathematical checks](ProofChecks.md) · [Errata](../manuscript/ERRATA.md)

25 December 2026 · §§19–21 and Appendix A · trwindow, arrayrot, trcal, fxstart, addendum with A-1 and A-3

**Question.** Do the estimates for varying centres, many lifts and all markings use the same finite representatives and the same sampling index? Yes, under the preparation and realization results of [A], [M] and [S]. This check concerns the complex calculation. The arithmetic control of the same formulas at the finite place requires separate arguments.

## A family of disks with uniform bounds

Fix the diagram and compact subcharts of the [geometric spread](Proof-ArcFlags.md). The pole orders in the Laurent calculation are fixed. On the circle of radius $\exp(-S)$, $S=k^s$, a bound by a fixed negative power of the radius is $\exp(O(S))$. It applies to the inverse frames too. At the central value use regular frames. Freeze the dormant Hodge flag in the disk variable at the centre of each disk. It can vary with $k$. Its displacement on the circle is $O(\exp(-S))$, and the tempered-frame calculation for the weight pieces is uniform over the compact subcharts. Freezing it at a single limiting point for the sequence would require a convergence rate which is not given.

In the family version of the disk construction, the finite jet bounds, dimensions and uniform dormant frame bounds are exactly the data used in [M] 2243–2248, 2426–2451, 2469–2472, 4932–4955 and 6150–6172. The constant flag in each application is constant in the disk variable. The result is a $W$ disk on $|\sigma|\le\exp(-4S/5)$. On $|\sigma|\le\exp(-C' k)$, derivative bounds on the compact charts and the active tolerance give vanishing oscillation for large fixed $C'$. Recentering preserves the disk by [M] 6986–7011. This use concerns the central geometric values, without invoking an arithmetic conclusion for a nongeneric specialization.

Use one Hodge grid for the moving and constant systems. The repeated-flag rule of [S] 8070–8089 identifies the common object before the dormant changes. Take the cusp depth constant large enough for both fixed seed families and only then choose the further separation bounds. At the auxiliary vertex the spanning columns give a full-rank integral matrix with determinant in a fixed finite nonzero set in integral Betti charts. Its image contains a fixed power of two times the target. The same test applies to the dual. This controls the discarded low digits at the diagonal. A high-level marking may have large entries. Perform this argument in the underlying integral diagram with the same change at both uses of each vertex. Returning to marked coordinates conjugates permutations. The bounds for cyclic sections depend on the number of cyclic factors, which remains bounded. The size of an arbitrary finite frame change need not be subpower.

## Common amplitude and common representatives

The variation estimate [A] 13469–13495 applies uniformly for the grid range and rank bounds. Hyperbolic areas are bounded. Endpoints and punctures have separation at least $\exp(-Ck)$ and the Lipschitz bound is $\exp(Ck)$, with one $C$. Apply [A] 14833–14876 to bound the normalized hole energy per cover degree by $o(k\log k)$. To obtain a uniform bound choose a violating sequence on any bad subsequence, filling the other indices with admissible data. That sequence satisfies the same hypotheses, contradicting the estimate. This is the place where uniform separation and the fixed ranks matter.

Let $E_k\to0$ majorize the normalized errors for all these choices, with room for finite-realization error. With $r_*=\log k$ choose a slowly decreasing dyadic amplitude $\varepsilon_k$ so $E_k/\varepsilon_k\to0$, as in A-1. For example round up a suitable slowly decreasing majorant of $\sqrt{\sup_{l\ge k}E_l}$ and $1/\sqrt{\log k}$, retaining the allowed schedules. Then $\varepsilon_k\log k\to\infty$ as well. For $\lambda D_*$ between $\varepsilon_k\sqrt{r_*}$ and twice this, the normalized leak is $O(E_k/\varepsilon_k+\varepsilon_k)+o(1)$. The permutation and carry errors enter additively. Do not use this mode count in place of the separate Taylor count $\lambda D_{\rm Tay}\asymp R_*k^{-9}$.

The following strengthening is useful for formalization. A bound on the distance to one quotient reference would not imply a bound on distance to the intended centre. Include the centre $y$ of the recentered disk as a shared operand and include the test $d(G_{\rm geom}(0),y)=0$. By [M] 7711–7719, 7769–7777 and 7785–7797, distances of disk values to this fixed finite list can be realized uniformly on the closed disk by comparison from a boundary mesh. The centre of the resulting disk is within the realization tolerance of the chosen representative $y_n$. Clip the geometric disk once. The two cap tests control tails uniformly, which a bound on second moments alone would not do ([M] 7799–7881). The whole disk moves by at most the boundary clipping error. Thus

$$
 d(G_n(0),y_n)\le \delta_{\rm realization}+\delta_{\rm clip}+o(1).
$$

The clipping width $L_0$ depends on the format, recentering interval and allowance. It is uniform in the disk, scale, replica and thermal data. This proves the needed point comparison. The arithmetic boundary points remain unclipped.

For each $k$, take the union of all required meshes, including all marked lifts, the exact reference templates, the hole energies and the [scalar endpoint comparisons](Proof-ScalarJunction.md). The reference temperatures range in compact boxes. Mesh changes cost at most their maximum temperature displacement times $\sqrt{\log|A|/\log k}$. One representative is used for every occurrence of the same factor. Doubling takes place in the centred completion. Choose fresh representatives at the final replica as in [S] 9291–9312. Tensoring a finite representative with itself would also double its errors. There are finitely many tests at this $k$. They raise the successful-replica threshold, which is allowed by the [selection argument](Proof-Selection.md).

The realized geometric point on each of the moving and scalar factors may occupy its active and passive coordinates jointly. Realize its distances to the reference padded by $P_M\otimes P_S$ and the same extra origins (trcal 153–189). For comparison between products, vary one factor at a time by separate isometry and use the triangle inequality, then Minkowski. This works on the coupled root circle since the projections give the required marginals. Adding squares for arbitrary realized factors would contradict A-3. For a centred ancillary template $F$ the averaging device of trwindow 145–159 is legitimate. On $u$ separate slots each is displaced by $d(F,O)/u$, giving total distance $d(F,O)/\sqrt u$ by the centred formula. Choose $u$ at fixed accuracy.

## Why the number of markings is harmless

For the application to selection the mean of the squared errors is bounded by the maximum of their integrals. The stronger order of the supremum in trcal 69–76 has an additional proof. Fix one occurrence, with the same ordered external label list for every marking. In the doubled loop each intermediate frame change cancels. The remaining conjugation fixes the external reading $E$, and hence $\Delta(u,w)=d(E,U_\gamma E)^2$ is **pointwise** independent of the marking. This calculation precedes the later choices of cyclic sections. At the auxiliary vertex the determinant bound loses only a bounded number of low bits. The two surviving external readings give the tangent squared distance $2a^2+o(1)$ for $a=d(o,E)$. The annular comparison of [M] 8129–8241 and trcal 290–313 gives the integral bound for $|2a^2-\Delta|$.

With $Z\ge2$, the squared error of the interpolated replacement is bounded by

$$
 a^2/Z^2+(1-1/Z)|2a^2-\Delta(u,w)|+o(1).
$$

Indeed apply the squared-distance inequality to the segment from $U_\gamma E$ to $E(Z)$ at fraction $1/Z$. Bound its negative chord term by applying the same inequality to $E$ at fraction $1/Z$ on the segment from $o$ to $E(Z)$. Substitution gives trcal 317–328. Use [M] 7569–7582 for the phase nets, with fixed $k$ and a common modulus after the cloud limit for bounded prescriptions. Sum the square roots over the fixed occurrences in the tree. The same bound applies before taking the maximum over markings. Residue errors are uniform and the geometric disk is shared. Now integrate. This proves the stronger assertion by a pointwise majorant. A uniform bound on individual norms alone would only imply the weaker order of quantifiers.

## The same windows at both places

For fixed $k,n$, round $HR_*/(\lambda S)$ and $\vartheta R_*/(\lambda k)$ up to powers of two $N_*,m_*$. The input data are shared across lifts. Their ratio $P$ lies between half and twice $(H/\vartheta)k^{1-s}$ and is constant on an ultrafilter-large set at fixed $k,n$. In particular it is bounded in the cloud limit. The dependence on $k$ must still be charged in the selection estimates.

Form each leaf product at **one** sampling angle, then take the direct array. A tensor of two separately sampled arrays would introduce two independent indices. For any sequence of positions use compactness and the sequential conclusion of [M] 7580–7582 to identify the ultralimit. For an input in the completion approximate it within $h$ by one presentation and repeat that presentation. There are $O_{k,n}(\sqrt{B_{\rm clk}})$ blocks and the temperature data are fixed in the array index. The array lemma [M] 8427–8507 applies with error $h$. Isometry for the action on the repeated input costs another $h$. Send $h$ to zero. Uniform continuity gives convergence of the squared-distance sums to the circle integral uniformly in the initial rotation. The induced map carries segments to segments by the ratios of all intermediate distances.

The unitary Fourier change fixes the repeated origin index. At the odd place its matrix and inverse have integral entries since the length is dyadic. Conjugation changes each frequency power into a shift with that coefficient, without a field extension growing with the number of samples. Only the resulting arithmetic matrix is used at $p$. No interpolation of a disk at that place is needed.

To take a window, kill the preceding frequencies and retain the next $m_*$. For a join, killing the earlier coordinates separately before addition gives an admissible subpresentation of the restricted join. Sum the directed log increments along the flag, subtract the corresponding additive identity for the first operand, reverse the operands and integrate. This yields

$$
 P^{-1}\sum_i d(I_i X,I_i Y)^2\le d(X,Y)^2.
$$

The product interchange with a constant second factor uses the bounded ratio $P$, [M] 8507–8515 at infinity and [S] 4598–4684 at $p$. A gate on the other registers commutes with this operation when it acts identically on each frequency. The frequency-acting gates have already been used to make the array.

Apply [M] 8627–8646 to the clipped disk with its one common order interval and small inner oscillation. The constants are uniform in the disk, starting angle and replica. Add the boundary error, the inner oscillation, the centre error and the recovery tolerance. This gives $3\epsilon_1+\epsilon_2+o(1)$ in root mean square. Applying the final scalar isometries and their calibration adds $\epsilon_3+o(1)$. With the finite reference net the Appendix A bound is $6\delta+o(1)$ when the component allowances are $\delta$. For interior windows the two directed integrated increments have opposite monotonicities, so their sum at $i$ is bounded by the mean times $\max(P/(i+1),P/(P-i))$. This explains the factor $\kappa^{-1/2}$ away from the ends. The selection only uses the mean bound. Individual arithmetic windows can depend on the starting phase.

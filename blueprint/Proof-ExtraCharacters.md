# Keeping the extra characters of the polynomial model

The representation used in [`RegisterMatch.Parameters`](../SectionConjecture/LogBound/RegisterMatch/Parameters.lean#L27-L82) has a convenient enlargement. It encodes several polynomial inputs as one and keeps an extra degree at the output. [The calculation on ordinary steps](Proof-OrdinaryRun.md#4-which-variables-are-repeated) verifies the invariant submodule on wires. There is a further question for the measured comparisons. A surjection from the enlarged labels to the original labels does not allow us to discard a factor of a joint state. We give the metric argument, checking the two places separately.

## Finite characters and the lower anchor

Fix $R>1$, $L=2R-1$ and a band of $b$ bits. In the [enlarged input](../SectionConjecture/LogBound/PolynomialCopies/Shape.lean#L21-L59) take $Z_i=V_i-Y_*$, with each added variable selecting the **same argument and root** as $Y_*$. The homogeneous integral change to the $Z_i$ splits the input into summands $Z^\alpha P_\alpha(Y)$ over the whole ring $\mathbb Z/2^b$. Keep the summands with $|\alpha|=1$, all scalar slots and both outputs through degree $L-1$. Denote the resulting direct summand by $U$ and the complementary summands by $C$.

The first Hasse derivative in $V_i$ followed by the common selection gives $P_{\mathbf e_i}$. Its order is $R-1+1=R$. The selected summand has input degree at most $R-1$ after differentiation, so the sheet effect has degree at most $2R-2$. The scalar effects have degree at most $R-1$. A common translation fixes the $Z_i$ and a generator change scales each by $\chi$, giving $\chi^R$ with the offset. Translation cannot raise the output degree. These statements hold for the generators and their inverses. See [the two effect calculations](../SectionConjecture/LogBound/PolynomialCopies/Effects.lean#L26-L50), [the return group](../SectionConjecture/LogBound/PolynomialCopies/Returns.lean#L27-L56) and [the change on the wires](../SectionConjecture/LogBound/RegisterMatch/Change.lean#L71-L94).

Write $X=\widehat U$ and $Z=\widehat C$ in this splitting. The relevant action on wires and the corresponding action on labels are

$$
\begin{pmatrix} A&B\\0&D\end{pmatrix},
\qquad
(x,z)\longmapsto(A^{-t}x,D^{-t}z-D^{-t}B^tA^{-t}x).
$$

An example of the off-diagonal block is the lower-degree tail of a translated output of degree $L$. The projection to $x$ intertwines the true actions at every position, as in [`Modes.changed`](../SectionConjecture/LogBound/EndpointFlags/Read.lean#L40-L68). On strings the same action occurs on every position. This is a statement about each group element. A linear combination of permutation matrices can mix the extra coordinates with the original ones.

Use the common recentering interval $[-J,U_{\rm top}-J]$ in units of the physical scale. Before translating by $J$, put the **entire** factor $Z$ at the bottom anchor $c_Z$ of temperature $-J$. For a capped geometric state $v$ on the original labels let

$$
\iota(v)=v\otimes c_Z.
$$

This is isometric by the product rule. For the triangular permutation $\widetilde g(x,z)=(g x,h z+\ell x)$ just computed, one has $\widetilde g\,\iota(v)=\iota(gv)$. In fact $h$ preserves $c_Z$. To implement the cross term take a fresh $X$-anchor $t$ at the same temperature. Apply in order

$$
t\gets t+x,\qquad z\gets z+\ell t,\qquad
t\gets t-x,\qquad z\gets z-\ell t .
$$

The first and third operations preserve the product by the lower cap. The others preserve equal-temperature anchors. The composite restores $t$ and adds $\ell x$ to $z$. Cancel the fresh factor by separate product isometry. This is the [lower-cap control in A](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex#L7939-L7997). It works for the entire controlling label, even in a joint state with other registers, provided the required lower cap holds on it. In applying it to scalar endpoint fields we can use the scalar factor alone, then tensor the other factors.

By [A, the shift and recentering rule](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/build/main.tex#L14025-L14052) this added anchor becomes the origin. The ordinary cold factor at temperature zero would instead become a top at $J$. For log size $c\log K$ the latter changes the squared distance from the origin by $cJ^2$ in the corresponding normalized units. This distinction is explicit in [S, 9421–9424](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L9421-L9424).

## At infinity

1. Take the capped field after restricting the ordinary scalar system to the band in [S, 9168–9194](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L9168-L9194). Pass to a common finite cover trivializing the enlarged action. Pull back the field and apply $\iota$ pointwise. The equivariance just proved is the descent condition. Local distances and energy densities agree, and the additional degree cancels under degree normalization. One can lift the small-field cutoffs toward invariant data at the cusps, using convexity of the common caps. This argument works for either orientation. After the shift, recentering does not increase transport energy.

2. Use the **full** finite frame of [S, 9573–9626](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L9573-L9626), including every shear and translation on the enlarged labels. Repeated selectors have introduced no new arguments. At fixed $K$ the group on letters, pole orders and compact norm bounds can be fixed before the multiplicities. This follows by writing the frame as a sum over the finite group with permutation terms of operator norm one, as in [S, 9199–9214](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L9199-L9214). The number of bits per letter stays $O(\log K)$ for the fixed format. Previously introduced modes remain passive. Place all lifted holes and both cap tests in the [joint realization](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L9291-L9323), taking fresh representatives after choosing the replica level.

3. The transport bound applies to these endpoint data. The raw energy $O(K^{-20}R_*^2)$ and $\lambda D_{\rm Tay}\asymp R_*K^{-9}$ give the two losses
   $$
   \frac{O(K^{-20}R_*^2)}{\lambda D_{\rm Tay}R_*}=O(K^{-11}),
   \qquad
   \frac{\lambda K^4D_{\rm Tay}}{R_*}=O(K^{-5}).
   $$
   This is [S, 9216–9236](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L9216-L9236) with the Taylor slot count. For the second moment [S, 9421–9486](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L9421-L9486) needs the two cap tests and small transport energy. The reference quotient need not be invariant under individual shared steps. We transport the point here and compare to the specified reference at the end.

4. Pad the initial seed program by the identity on additional origins. Use the fixed character splitting in the permutation to nominated coordinates. At a step $T_i$, with actual input $v_{i-1}$ and extended geometric endpoints $y_{i-1},y_i$, use
   $$
   d(T_i v_{i-1},y_i)
   \le d(v_{i-1},y_{i-1})+d(T_i y_{i-1},y_i).
   $$
   This also works for the finite representatives to the requested accuracy. Use separate adjacent targets with a comparison when the code changes. The number of steps is fixed before the tolerance per step. Thus the **comparison points** admit the product description throughout. All arithmetic images are retained in full, regardless of their dependence on $z$.

The moving and stationary seeds at a leaf use the same sampling position. Take their product before forming the Fourier array. The [leaf and final matrices](../SectionConjecture/LogBound/FullRows/Leaf.lean#L49-L87) use identity padding. In $D_e J_e b_{e,\gamma}$ the permutation acts first, as in the definition of `lastGate`. These last operations repeat identically across the frequencies, so they commute with taking the window as in [the displayed family](../manuscript/trlist.tex#L63-L94). There is no factorization requirement on an individual window.

## At the finite receiver

For the actual final correction we need to extend [the tap proof](../manuscript/pogate.tex#L8-L60) slightly. The permutation of the unheated extra characters can depend on the heated label. It need not be a fixed permutation on a passive factor.

Absorb the moving labels into $x$. Denote by $q$ the modes, including every retained passive position. For a descending flag with restrictions $\pi_i$ the actual generator, up to the common volume shift, has factors

$$
\sum_{x,z,q} e_{x,z,q}^{\rm hub}
\otimes e_{x,z,q}^{0}
\otimes e_x^{J}
\otimes\bigotimes_{i\ge1}e_{\pi_i(x)}^{J+iu}.
$$

The tap at zero recovers the entire label. The first positive tap recovers just the ordinary register, including the coordinates that were cold before the central shift. Higher taps use restrictions of that character. See [the schedule](../SectionConjecture/LogBound/TapCoordinates/Schedule.lean#L33-L63), [the flag](../SectionConjecture/LogBound/EndpointFlags/Flag.lean#L52-L66) and [the frequency reordering](../SectionConjecture/LogBound/PhysicalWindows/Reference.lean#L72-L107). In fixed product coordinates this is exactly the old reference with origins on the new factors. For a complex coordinate split the paired character in the signed pairing first, before any digit cuts. The same group element acts on both strings. Summing independently on the two copies would add spurious cross terms.

On the full hub let a term of the gate be $P_{\widetilde g}\otimes B_g$, where $\widetilde g$ acts on $(x,z)$ as above, and $g$ induces $g_i$ on every $\pi_i$. Reindex the sum by the bijection $\widetilde g$ and transpose the mode action. The result is the original tensor acted on only on the cloud positions by

$$
P_{\widetilde g^{-1}}\otimes B_g^{\,t}
\ \text{at zero},\qquad
P_{g^{-1}}\ \text{at }J,\qquad
P_{g_i^{-1}}\ \text{at }J+iu .
$$

The first of these uses the entire inverse, including the term depending on $x$. For the four conserved readings, [the final-gate computation](../manuscript/pogate.tex#L62-L126) supplies the permutations on the ordinary taps. The inverse has the same properties. The mode matrices are integral because the argument works in the group algebra of the enlarged action, with $N$ a power of two, $p$ odd, both endpoints units, and the marked extra monomials strictly small. The resulting sums have a bounded number of group elements at fixed $K$ since the action repeats diagonally on strings. The join with the reference costs at most the cloud width times the log of one plus this count, tending to zero at fixed $K,n$. Apply the argument in both directions. Both first moments vanish in the cloud limit, which gives equality of the four distances for any receiving state.

Here the shared product ends at $w_0=2$, as in [erratum A-7](../manuscript/ERRATA.md#L102-L108). Keep the actual final correction for the fifth reading $H$. In particular the tap calculation does not say the gate itself is trivial on states. It also gives no assertion that the unheated characters are a separate tensor factor of the receiving point.

This verifies the enlargement under the original energy estimates and the stated endpoint, integrality and marked-frame hypotheses. The choice of one paid family meeting all these hypotheses still belongs to the global construction.

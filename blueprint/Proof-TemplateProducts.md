# How does one wire product supply the two actual inputs of Lemma 22.1?

[§22.1](../manuscript/trmean.tex#L21-L89) and [W1–W4](../manuscript/Addendum-Sections-covers-and-abelian-logarithms.tex#L1194-L1223) use **a product of templates at each leaf**. The product may change with the leaf. One common product of ordinary wires is obtained in a subsequent construction. These two quantifiers matter in [#2100](https://github.com/AnabLab/section-conjecture/issues/2100) and [#2101](https://github.com/AnabLab/section-conjecture/issues/2101).

The first three sections check the operands and the argument in the text. Sections 4–6 give a specialization to the binary registers in Lean. It uses the same shear permutation at the two places. It allows zero error in W1 and gives a separate error for W4.

## 1. The reference at the receiver

Fix a request, a test and a marking. Use [the terminal flag for H and the source flag otherwise](../SectionConjecture/LogBound/PhysicalWindows/Reference.lean#L72-L96). Take the actual [schedule](../SectionConjecture/LogBound/TapCoordinates/Schedule.lean#L32-L52) with base zero, levels $0,\ldots,b$, sites $(m+lu)z_i$, and $m,u\ge0$. Here $b=2(n+4)$, $u=kTt$ in the notation of [the reference lemma](../SectionConjecture/LogBound/MarkedWindows/Full.lean#L112-L132), and $z_i$ is the step at cloud index $i$. The multiplier $m$ is the common shift of the tops. It is independent of the number of modes.

Write $F_0=A\supseteq F_1\supseteq\cdots\supseteq F_b$ for the [subgroups being tested](../SectionConjecture/LogBound/Flags/Registers.lean#L123-L157) and append $F_{b+1}=0$. At each string position a label is a character of $A$. The restriction $\widehat F_r\to\widehat F_{r+1}$ is onto by extension of finite abelian characters. Its kernel is $B_r=\widehat{F_r/F_{r+1}}$. Choose set sections, writing each character as the lift of its restriction times a kernel character. Recursion gives a **bijection** with $\prod_{r=0}^b B_r$, with
$$
 \chi|_{F_l}=\chi'|_{F_l}
 \quad\Longleftrightarrow\quad
 b_r(\chi)=b_r(\chi')\ \text{for all }r\ge l .
$$
Indeed the same recursion starting at $l$ reconstructs the restriction. Additivity of the chosen sections is unnecessary. Use the coordinate change on the whole characters, with the signed pairing already fixed, then group the digits at index $r$ over the string positions $J_i$. A [constant fibre of the label map](../SectionConjecture/LogBound/TapDistances/Fibres.lean#L21-L37), old and terminal modes and the belt give the remaining coordinates.

At a site $a$ the full tests impose equality of the whole label if $a=0$ and equality on $F_l$ for every $l$ whose site is $a$. See [the taps](../SectionConjecture/LogBound/EndpointFlags/Flag.lean#L52-L65) and [their repetitions](../SectionConjecture/LogBound/TapWindows/Labels.lean#L31-L47). In these coordinates this says exactly the following.

* The digit $B_r^{J_i}$ agrees at zero and at every $(m+lu)z_i$ with $0\le l\le r$.
* All remaining coordinates agree at zero.

Coincident sites impose the conjunction of the corresponding tests. Each digit is now a separate [shared label with first and last sites $0,m+ru$](../SectionConjecture/LogBound/TapTemplates/Steps.lean#L25-L76), in temperature units. Apply the shared-label law **after** this factorization. In particular there is no deletion of intermediate tests on a general joint state. The binary digits satisfy the odd-prime condition and have finite rate by the [page bound](../SectionConjecture/LogBound/ArcCharts/Bundle.lean#L60-L70). On unused coordinates the [origin proof](../SectionConjecture/LogBound/TapTemplates/Pairs.lean#L86-L99) needs no such growth condition.

Combine the [products and row changes](../SectionConjecture/LogBound/TapTemplates/Pairs.lean#L39-L67) and apply [`TapPrices.point`](../SectionConjecture/LogBound/TapPrices/Realize.lean#L49-L62). This proves membership in the required component as well as equality with the centered realization. It excludes the fallback case in the definition of [`Row.target`](../SectionConjecture/LogBound/MarkedWindows/Inputs.lean#L73-L78). With $P_j$ the conversion from digit coordinates to physical coordinates the target is precisely
$$
 (1_{\rm belt}\otimes P_j)
 \left(O_{\rm belt}\otimes
    \left(\bigotimes_{r=0}^b R_{B_r^J}(0,m+ru)\right)\otimes O\right).
$$

By [`Program.right`](../SectionConjecture/LogBound/MarkedWindows/Program.lean#L94-L125) choose the transfer to be the identity and the last reference gate to be $P_j$. The input of the right program is then the displayed product before conversion. The [present-only convention](Proof-LastGates.md) gives the same reading because this conversion is independent of frequency and commutes with the three projections. If the two gates are kept separate their product in the order transfer times last must be $P_j$.

## 2. Where the moving input is fixed

Distribute products through geodesics by separate isometry, using the **same** sample index in every factor of a leaf. For a sampled matrix $U_l$ the gate on the full array is the [Fourier conjugate of the block diagonal matrix](../manuscript/arrayrot.tex#L21-L75). The inverse Fourier transform fixes the repeated input at infinity. At the receiver use the full-array formula itself. No sampled identity there is needed.

Write $E_e$ for the two finite geodesic trees before the last gates, $U_{rl}$ for the leaf gates on full arrays and $x_{rl}$ for the repeated template products. Here $r$ indexes rows, $l$ indexes leaves, and $e$ selects the operand. Use disjoint leaf names if necessary. The value to be realized is
$$
 A_{re}=E_e\big((U_{rl}x_{rl})_l\big).
$$

* At the receiver take **one** seed per marked row, equal to the prescribed reset on $A_{r0}$. The inverse reset in [`Program.left`](../SectionConjecture/LogBound/MarkedWindows/Program.lean#L94-L102) cancels it. The reference has the exact form $A_{r1}$ by §1. The reset remains common to all tests using that seed. For H this uses the separate identification of the internal array through the full continuation fibre.
* At infinity [`Terms.x`](../SectionConjecture/LogBound/PassiveWindows/Terms.lean#L42-L80) is the arithmetic array in sample coordinates, and `Terms.y` is the active reference in digit order. Thus `moving` takes the Fourier transform and `target` repeats the reference. The full-array equality `Terms.full` must use the same sample expression in `Factors.x`, the same stationary arithmetic scalar in `Factors.a`, and the passive product and ordering in `Terms.s` and `Terms.j`. It then follows by associating the factors and applying that ordering to the full belt. [The passive embedding](../SectionConjecture/LogBound/PassiveWindows/Embedding.lean#L26-L58) commutes with taking a window. By contrast [`Factors.y` and `Factors.b`](../SectionConjecture/LogBound/FinitePanels/Factors.lean#L30-L61) realize the geometric center. They have their own error estimates and can use the active and passive coordinates jointly, as specified in [§21](../manuscript/trwindow.tex#L135-L161).

This identifies W1 exactly for the arithmetic operands constructed in this way. It does not imply any of the geometric approximation, gate norm, or continuation estimates.

## 3. The common product as written

For a single positive width $u$, [S, lines 7039–7063](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L7039-L7063) keeps the two bases of linear forms fixed throughout the chord. The ordered top lists are $(0,4u),(2u,0)$ and the bottom lists $(0,4u),(0,2u)$. Averaging gives $(u,2u)$ and $(0,3u)$. The lowest bottom form $x$ is independent of the highest top form, respectively $y,x+y,y$ in the first endpoint, second endpoint and midpoint. In those adapted coordinates the endpoints are products of ordinary wires and the midpoint is $R(0,u)\otimes R(3u,2u)$. The condition on the field element different from zero and one is available for binary powers of order at least four. Smaller alphabets have zero rate if uniformly bounded on the retained set. A zero-width template is already a wire.

Now [concatenate the lists of all endpoints](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-p-adic-Schanuel-conjecture-December-11-2026/build/main.tex#L7065-L7089). For each endpoint, pad by the other lists on extra digits. A pair of padded endpoints has equal active size, hence equal total extra size. Order the extra digits and cut at the union of the breakpoints for the two endpoints. Within each resulting interval of digits the extra endpoints are two ordinary wires in the same coordinates. Their midpoint is the wire at the average. All the endpoints are now permutations of a single product, with a bounded number of temperature groups. The additional centered products can be diluted by placements as in §5. This is the argument of [trmean, lines 67–88](../manuscript/trmean.tex#L67-L88). It does not require one width across the leaves.

## 4. A binary construction for the recentered operands

This version of W3 keeps just two initial temperatures. Here are the hypotheses.

1. Before each leaf gate the active input, up to a permutation, consists of templates $R_{X_j}(0,u_j)$ and origins. The $X_j$ are finite-rate binary registers. The recentered anchors have this form by [M, lines 6820–6837](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/build/main.tex#L6820-L6837) and [the quotient construction](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/build/main.tex#L6949-L6969). [External extensions](../manuscript/trcal.tex#L313-L319) multiply the tops. The reference was checked in §1.
2. There is a common binary register $X$ that can be split into the digit registers of each leaf, padding by unused digits at $u_j=0$. Use an identification $X\simeq\prod_j X_j$ for that leaf. The identifications can vary. Keep nonbinary modes as separate origins. Their dimensions do not enter the temperature bound.
3. The lists of temperatures and the fractions are common to the markings for the chosen instruction, as in [trmark, lines 296–316](../manuscript/trmark.tex#L296-L316). Insert trivial factors of size one if necessary. Use the [same raw sites at the two places](../manuscript/trmark.tex#L68-L83). Changing the local price changes no site.

Choose $T>0$ at least twice the largest $u_j$ over both trees. Write $Q_X(t)=R_X(t,t)$. Start every leaf with
$$
 G^0=Q_X(0)\otimes Q_X(T).
$$
Split both wires by the digit identification and pair corresponding factors. Put $p_j=u_j/T\in[0,1/2]$. For each $j$ let $S_j$ act only on the pair of copies of $X_j$, by $(x,y)\mapsto(x,x+y)$ in binary coordinates. This is the same permutation as $(x,x-y)$ in [the valued law](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/FlagTests/Width.lean#L249-L260). Use a bit chart on the digit alphabet for this operation. It need not preserve the group law originally used to label the flag.

Starting at $z_0=G^0$ in these coordinates, form $z_j=[z_{j-1},S_jz_{j-1}]_{p_j}$ for $1\le j\le g$. At step $j$ that pair is still $Q_{X_j}(0)\otimes Q_{X_j}(T)$. The chord replaces it by
$$
 R_{X_j}(0,u_j)\otimes F_j .
$$

* At infinity use [`System.shear_chord`](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Schanuel/GHZ/System.lean#L93-L97). The extra factor is the Walsh image of $R_{X_j}(T-u_j,T)$. The Walsh action fixes the origin by [`run_wing_cellO`](../SectionConjecture/LogBound/TemplateWires/Complex.lean#L31-L39).
* At the receiver use [`FlagTemplateLaws.hale`](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/FlagTests/TemplateLaws.lean#L109-L115) with $a=0$ and $b=d=T$. The extra factor is the signed flag with endpoints $T,T-u_j$.

Every other factor stays fixed by separate isometry. This proves the formula by induction. Expanding the recursion, every leaf is a composition of the indicated permutations on $G^0$. This follows by [transporting the chord tree through each isometry](../SectionConjecture/LogBound/PlacementMean/Substitution.lean#L36-L53). The Walsh action occurs only in identifying the result of a chord. No arithmetic gate needs to apply it.

Both extra factors have squared distance $c_j(T^2+(T-u_j)^2)/2$ from the origin for digit rate $c_j$. At infinity use [the template metric and balance](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Schanuel/GHZ/System.lean#L46-L66), at the receiver [the signed metric and zero volume](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/FlagTests/TemplateLaws.lean#L63-L78). Hence for $F=\bigotimes_j F_j$,
$$
 d(F,O)^2=\sum_j d(F_j,O)^2\le T^2 c_X,\qquad c_X=\sum_j c_j .
$$
This calculation uses the centered product law, including on the second, reversed factor. It also covers $u_j=0$ and $c_j=0$.

## 5. The register, the error, and its cost

Use $m_0=2^h$ extra slots of shape $X$. Start with the second wire in the first of them, and origins in all others. This is [`both X 0 T h`](../SectionConjecture/LogBound/ValuedProducts/Padding.lean#L53-L78) in abbreviated notation. On each placement use the expanded tree of §4, with the extra output in one slot and the active output always in the same place. The balanced mean moves each extra slot to fraction $1/m_0$ on $[O,F]$. Thus [`PlacementMean.squared`](../SectionConjecture/LogBound/PlacementMean/Expansion.lean#L65-L90) gives
$$
 d(\text{expanded input},\text{desired input with origins})^2
   =d(F,O)^2/m_0\le c_X T^2/2^h.
$$
The [permutation lemma](../SectionConjecture/LogBound/PlacementMean/Ports.lean#L81-L89) applies to this entire tree. Use $U_{rl}$ after the permutation at each endpoint, extended by identity on the extra slots. The expanded terms are therefore copies of one wire product with only permutations added to the given gates. The original leaf gate is an isometry. Convexity along the original tree bounds the error at its root by the largest leaf error. A leaf with $g$ groups uses at most $2^g 2^h$ endpoints in the expansion. Count the tree of block gates just once, even when there are many samples.

**Uniform choices.** The [size estimate in W3–W4](../manuscript/Addendum-Sections-covers-and-abelian-logarithms.tex#L1217) gives bounded $c_X/\log k$ in the paper's cloud units before the new placements. The heated temperatures, including the fixed extensions, are $O(k)$. In raw signal units choose a bound $L>0$ on $T\sqrt{c_X}/R$ before choosing $h$. In this formula use the actual signal denominator at each place, absorbing the fixed cap and replica factors into $L$. For any $e>0$ take $2^h\ge (L/e)^2$. The raw placement error is at most $eR$. The same $h$ works on every marking. For the rate apply [the valued bound](../SectionConjecture/LogBound/ValuedProducts/Template.lean#L122-L131) and [the complex bound](../SectionConjecture/LogBound/ArchProducts/Template.lean#L90-L99) with $a=0$, $t=T/2$, positive bounds $d=R$, $e'=LR$ and $C\ge1+L$. Added origins cost zero. Each direction of the gate estimate is unchanged by composition with a permutation. A separate clipping letter acts as the literal identity.

**Space for the slots.** The original mode register alone need not have enough room. Here is an exact enlargement of the receiver data. Before appending the actual rack apply [`FrequencySlots.marked`](../SectionConjecture/LogBound/FrequencySlots/Marked.lean#L46-L82) with any positive integer $D$ at each cloud index. It retains the page and endpoints, adds a label in $\mathrm{Fin}(D)$, and the character ignores this label. The extra step is [stationary](../SectionConjecture/LogBound/FrequencySlots/Still.lean#L26-L69). The equality `total_eq` uses $|2|_p=1$ at the final stationary coordinate and gives **zero** increment in cost even for large $D$. Use that equality before estimating the other steps. The [two relative products](../SectionConjecture/LogBound/ScalarGates/RelativeBlocksRun.lean#L82-L95) and the final two Taylor steps act trivially on this label. It is a passive enlargement, so there is no new analytic Taylor estimate.

For instance, let $A$ be the size of the original binary label alphabet, $O_0$ the old modes, and $O_1$ any additional origin alphabet. Choose enough bits in $X$ to include the original labels as well as the requirements of every leaf. Then
$$
 D=(|X|/A)|X|^{m_0}|O_1|,\qquad
 D A |O_0|=|X|^{1+m_0}|O_0||O_1|.
$$
Use the same size convention on the two sides. A digit that is inactive in the true operand has temperature zero there. In particular the new slots are tested only at zero in §1. The elementary common input heats one of them before the placement mean. Adding those registers multiplies the logarithmic size by at most a format constant. No register is indexed by all the markings.

Fix one bijection from this product to the physical register before the receiver tuple. Use it for the wire rows, all endpoint permutations and the final gates, tensoring by the identity on the belt. It leaves the port layout in the original order. The identification preserves the origin, products and both directed calls against the origin by simultaneous relabeling. For the latter, each volume of the relabeled pair has a common determinant correction, which cancels in the call. Thus both `Plays` and the rate transfer. The proof needs this transport even though the two registers have equal cardinality.

## 6. Statements for the assembly

A suitable interface for the moving operand in `LeafRows`, with local arguments suppressed, is

```lean
point : ∀ γ j, L → (row γ j).full
array_eq : ∀ γ j, array γ j =
  (E false).value fun l => (U γ j l).act (point γ j l)
seed_eq : ∀ γ j, (row γ j).seed =
  ((reset γ j).passive (belt P (row γ j).m)).act (array γ j)
```

Supply the digit decompositions of `point` and their permutations. The right-hand identity follows from §1 for the chosen last gate. The tree shapes and temperature lists precede the point-dependent gate entries. Use [`substitute`](../SectionConjecture/LogBound/PlacementMean/Substitution.lean#L26-L57) with one expansion per leaf. A single repeated midpoint program at fixed $a,t$ cannot itself specify a product of unequal widths.

There are two ways to use the [receiver](../SectionConjecture/LogBound/MarkedWindows/TemplateCosts.lean#L145-L176) and [complex](../SectionConjecture/LogBound/PassiveWindows/TemplateCosts.lean) estimates.

1. To retain $\eta_1=0$, let the argument `x₀ r` in the three hypotheses `hT`, `hx`, `hy` depend on $l$ as well. The same perturbation proof uses only the two values $A_{re}$. Sections 1 and 2 give the exact inputs. Section 5 gives `hT` with $\varepsilon\le eR$.
2. With the existing single-point signatures take $x_0$ to be the repeated common wire input. In the intermediate expression use the expanded tree and the expanded gates themselves. Then `hT` has error zero and the two mean-square inequalities use $\eta_1=e$. This follows by summing the squares of the pointwise estimate in §5. The true seed and reference are unchanged.

Both give the same allowance $\zeta+e$ after the join and meet approximation. These deductions leave the formal construction of the register transports, the geometric input, and the identification of each letter with the evaluated or frozen gate of its marked row. The transfer to H and the uniform height estimates for these actual gates remain separate obligations.

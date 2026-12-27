# How can the window comparison use the original disk scale?

[Proof checks](ProofChecks.md) · [Reading units](Proof-ReceiverUnits.md) · [Complex preparation](Proof-ComplexWindow.md) · [Book, #2110](https://github.com/AnabLab/section-conjecture/issues/2110) · [Measured correction, #2069](https://github.com/AnabLab/section-conjecture/issues/2069)

25 December 2026 · §§19, 21 and 23.8, Appendix A

**Result.** Keep the paired disk, mode count and Fourier board in their native units. For this choice [`PassiveWindows.close`](../SectionConjecture/LogBound/PassiveWindows/Batch.lean#L88-L103) applies to an auxiliary distance list divided by $2R$, where the actual measured leaf uses $R$. Scaling back costs twice the allowance of the corresponding book group. The other three error terms are unchanged when initially estimated in $R$ units. There is no change to the arithmetic thresholds or the receiver.

This proves an implication for actual charts and programs meeting the hypotheses below. It also gives explicit, uniform smallness choices. Existence of those geometric and arithmetic inputs remains required.

## 1. Check the two divisions

At retained scale $K=w^2$ with $w>1$, put $S_n=(\sqrt2)^n K\sqrt{\log K}$. Write $m$ for the replica index on the price reports and $R=S_m$. The choices of [`GoodLeaf`](../SectionConjecture/LogBound/CatalogueLevels/MeasuredLeaf.lean#L115-L125) and [the anchor calculation](../SectionConjecture/LogBound/RaySizes/Signal.lean#L23-L49) give

$$
 u_{\rm Sig}(w,m+4,w/2)=R=u_{\rm Sig}(K,m+3,1/2),\qquad
 S_{m+3}=2\sqrt2 R .
$$

The first count uses both real slots, the second the paired alphabet. Both have the same increment $Kt/2$. The factor $1/2$ is the cap width in [trmark 68–83](../manuscript/trmark.tex#L68-L83). The normalized anchor uses $t^2/\log w$ times the single-copy energy, equivalently $t^2/\log K$ times the doubled energy.

At paired exponent $m+3$, [`Install.signal`](../SectionConjecture/LogBound/BoundaryCosts/Transfer.lean#L47-L57) and [`Tate.signal`](../SectionConjecture/LogBound/BoundaryCosts/Tate.lean#L46-L56) give `Chart.R` $=S_{m+3}$. The denominator in [`panel`](../SectionConjecture/LogBound/ProductDisks/Chart.lean#L118-L132) and [`Grouped.read`](../SectionConjecture/LogBound/ProductDisks/Book.lean#L33-L46) is therefore

$$
 R_{\rm pan}=S_{m+3}/\sqrt2=2R.
$$

The hypothesis `hR` in `close` is an equality. Using the actual measured $R$ in that invocation would require $R=2R$. Decreasing a tolerance cannot prove this equality. The earlier [half-signal option](Proof-ReceiverUnits.md#complex-windows-and-accuracy) changes the chart parameter, strip coefficient and mesh parameters together. Here all of them can stay as supplied by the native realization.

## 2. Change units only in the auxiliary estimate

Fix a group with $M$ markings, $P$ windows and one ordering, a good rotation $z$, the supplied factors, terms and calibrated references $b_j$. Let $D$ be the desired repeated list of original distances in measured units. In [`PassiveWindows.endpoints`](../SectionConjecture/LogBound/PassiveWindows/Batch.lean#L39-L54) write $d_s$ for its vector of distances when the positive divisor is $s$. The exact identity is

$$
             d_{2R}=\tfrac12 d_R .
$$

Indeed [`WindowPrice.operands`](../SectionConjecture/LogBound/WindowPrice/List.lean#L30-L38) keeps the same local spaces and points. The [two projections](../SectionConjecture/LogBound/WindowErrors/Second.lean#L30-L39) do not depend on $s$. Only the division in [`Points.distances`](../SectionConjecture/LogBound/OperandTests/Endpoints.lean#L34-L39) changes. The same statement holds for the auxiliary geometric distance and scalar error. No new choice of representatives, rotations or window order is involved.

Suppose the four bounds, with $a,b,c\ge0$, are

* $\sum_j \mathrm{cost}_j(z)^2\le M(aR)^2$ for the full programs,
* $\operatorname{rms}(q.\mathrm{read}(z))<\alpha$ in the book,
* $\operatorname{rms}\big(\operatorname{dist}(p_j.b,b_j)/R\big)\le b$ in the specified repeated order,
* $\operatorname{rms}\big(\mathrm{geometric}_j(b_j)/R-D\big)\le c$ in that order.

Apply `close` with the following parameters.

| Parameter | Auxiliary value |
|---|---|
| divisor | $2R$ |
| target list | $D/2$ |
| full-program allowance | $a/2$ |
| book allowance | $\alpha$ |
| scalar and realization allowances | $b/2,\ c/2$ |

The full-program right side is unchanged because $(a/2)(2R)=aR$. The last two hypotheses follow from homogeneity of the root mean square. The book hypothesis is the original one. The conclusion, multiplied by two, is

$$
       \operatorname{rms}(d_R-D)<a+2\alpha+b+c .
$$

This is also visible in [`FinitePanels.batch`](../SectionConjecture/LogBound/FinitePanels/Batch.lean#L45-L66). It uses `hR` exactly when dividing the distance from the interpolating point to the fixed reference. The full-register cost is averaged over markings, and the remaining error over the actual windows.

Use [`PassiveWindows.second`](../SectionConjecture/LogBound/PassiveWindows/Batch.lean#L67-L75) at the original $R$ for the two full-array compilation errors. In [`Measures.of_sources`](../SectionConjecture/LogBound/RecoveredTables/Sources.lean#L39-L71) take the source endpoints at $R$ as both source points and targets. This makes the pointwise target condition reflexive. The inequality above supplies the separate comparison with $D$. Never form new catalogue entries with strikes $2Rq$ using this auxiliary estimate.

## 3. A uniform choice for the whole book

The following choices work together. Let $\delta>0$ be the outer comparison tolerance. First bound the distance of the original geometric points from cold by $D_0$. Use [the first cap estimate in the choice of depth](../manuscript/pojoin.tex#L43-L58). It concerns the fixed systems and bands before the interval is enlarged for the accuracy of the arithmetic approximation. Carrying a marking acts on the reference and the point together. The cap estimate concerns all lifts, including ones later excluded by the ordinary minor test.

Let $s$ be the level count, $b_0=2(s+4)$, and $N$ a common order exponent relative to $w$. These come from the [format](../SectionConjecture/LogBound/Realization/Format.lean#L39-L66), the two [bands](../SectionConjecture/LogBound/JointPlan/Centres/Regular.lean#L46-L60) and the already fixed short-digit tolerance. In particular the alphabet has order at most $w^N$ eventually. The [energy estimate](../SectionConjecture/LogBound/RaySizes/Bounds.lean#L24-L46) bounds the squared speed of each ray by $N b_0^2$. Equivalently, bound each subgroup logarithm by $N\log w$ and sum the odd numbers through $2b_0-1$. This works also on the translated rows. Thus $B=D_0+b_0t\sqrt N$ bounds each original distance and its root mean square. The formula uses the unextended measured registers. The same passive state on both operands adds zero distance.

Put

$$
 \sigma_0=\delta/100,\qquad \beta=\sigma_0/2,\qquad
 e=\min\{1,\beta^2/(1+2B)\},
$$

so that for all $\sigma=\sigma_0+\eta$ with $\eta>0$ we have $e(e+2B)\le\beta^2\le(\sigma-\beta)^2$, as needed in [`ReplicaLeaf`](../SectionConjecture/LogBound/CatalogueLevels/MeasuredLeaf.lean#L41-L61). Thus these choices can precede [the extra tolerance](../SectionConjecture/LogBound/CatalogueLevels/MeasuredLeaf.lean#L221-L225).

Take $a=b=c=e/4$ in §2 and $\alpha=e/8$ for each group. This makes the total error strictly less than $e$. Fix a positive format bound $q_0$ for the number of groups that need to be tested together. Choose

$$
       u=\frac{\alpha}{10\sqrt{q_0}},\qquad
       0<\varepsilon_{\rm regime}\le u .
$$

Request per-chart estimates at $u$ in panel units, making the preparatory tolerances smaller to absorb vanishing errors. Give each group boundary, inner and centre bounds $2u,2u,u$. Then [`Book.Fits`](../SectionConjecture/LogBound/ProductDisks/Book.lean#L92-L101) holds label by label, since $u+\varepsilon_{\rm regime}\le 2u$. In [`Book.small`](../SectionConjecture/LogBound/ProductDisks/Book.lean#L50-L59) the sum is at most

$$
       q_0 (5u/\alpha)^2=\tfrac14<\tfrac12.
$$

The index in this sum is a **group**. A group includes all its markings and windows. The number of markings over a lift can grow. One can take a group for each request and test when the two orders and all strikes share the unstruck terms, with $q_0=5\,|\operatorname{Request}(h,d)|$. When two tests have precisely the same moving and scalar panel data and differ only in a calibrated reference, one may reuse the same group. Any additional genuinely different panels selected for simultaneous use count toward $q_0$. The mere existence of a finite list depending on the scale would not prove a uniform bound.

## 4. What the arithmetic construction must supply

1. Use one physical mesh for each group. The positive number of windows and the bijection to marking-window pairs must be the ones used by the arithmetic list. The two boards and both distance calculations must use consistent mode counts. The auxiliary change in §2 never changes a mode.
2. Supply the disk, strip, geometry and [`Built` expression](../SectionConjecture/LogBound/ProductDisks/Chart.lean#L34-L75) of each chart at the common regime. An isometric embedding alone is insufficient to prove the disk condition. The moving and scalar bounds at the chosen accuracy have the form [`Paid`](../SectionConjecture/LogBound/BoundaryCosts/Charts.lean#L51-L65). The pullback of the boundary estimate uses [the actual pair of angles](../SectionConjecture/LogBound/BoundaryCosts/Angles.lean#L38-L56). Use the scalar estimate on its own marginal. The [addendum](../manuscript/Addendum-Sections-covers-and-abelian-logarithms.tex#L622-L660) gives uniformity over markings for the specified preparation. It bounds the rim in angular mean square and the near and centre quantities pointwise. It does not assert a pointwise bound at each boundary angle.
3. Choose the regime error before its Fourier thresholds. Retain the same physical representative and the same $D$ for all the comparisons that share it. In the arithmetic order use the arc repetition for $H$ and the common repetition for the other four tests. Each must have the required population weights. The bijection at the finite place may vary with the request, as in [trlist 65–94](../manuscript/trlist.tex#L65-L94).
4. Apply §2 on each good phase with the specified points and the actual program, scalar and reference bounds. The good-phase hypothesis supplies the strict book inequality, by [`Book.good`](../SectionConjecture/LogBound/ProductDisks/Book.lean#L83-L89). No union bound over individual windows or second draw of the phase is used. The construction of the terms, the three remaining bounds, and the two signed readings at the receiver are separate from this change of units.

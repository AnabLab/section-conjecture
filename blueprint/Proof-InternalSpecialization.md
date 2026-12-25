# Which two negative rows agree at the receiver?

[All mathematical checks](ProofChecks.md) · [Full marking fibres](Proof-MarkedFibres.md) · [Complex mean](Proof-InternalTrace.md) · [Price estimates](Proof-RowEstimates.md)

25 December 2026 · §§20–23 · trmark 126–150, trmean 197–274, trchoice 43–88, 166–190 and 322–348

**Conclusion.** Use the common internal test for the negative receiver entry of $H$. The arc calculation gives its actual value after specialization, up to a permutation of the full list. The common test supplies the supremum. The two facts require different proofs. Copying the entire positive arc test into the common internal test would also copy an unaffordable depth in the estimates below.

## 1. The identity in the paper

Fix a request, an embedding giving its record, a cloud index, an order of the operands and a directed threshold. Write $z$ for the remaining shared variables, including the displacement $\Delta$. At the selected place the two base arguments are
$$
 x_b=Q_\varpi+\xi_A(\Delta),\qquad
 x_a=Q_a(t,\mathbf e)+\xi_A(\Delta).
$$
The choice of the small division and the deep errors gives $Q_a(t_*,\mathbf e_*)=Q_\varpi$ exactly. See [the arc calculation](Proof-ArcFlags.md). This choice precedes variation in $\Delta$. Consequently the two maps of the displacement disk agree, including their germs. In an implementation by series one can specialize the time and errors on the subring where evaluation converges. Substitution of nonzero constants into an unrestricted formal series ring would need a separate justification.

Over the split neighbourhood, match all lifts and then all vertex frames by continuation, using the same cusp root. On each component the lift is determined by its base map and its value at the centre. This gives a bijection $\rho$ on the full marking lists which can depend on the embedding. The assignment is constant as the remaining coordinates vary within the chosen charts. Extend it by the identity on the window index. Use the same matched frame in **every** occurrence of the moving point in a row.

In the negative row the last gates and the present permutation are absent. Expressing a shear in the matched frame gives the same matrix. Any prescribed cyclic choices use identical coordinates. The stationary seeds, reference instructions, pivot positions, projections, fills, shifts and rounding are common. Thus for every admissible shared tuple,
$$
 T^-_{a,i}(t_*,\mathbf e_*,z)=T^-_{b,\rho(i)}(z)
$$
in the matched coordinates. Apply the same price at the two entries and take the uniform mean over all lifts, markings and windows. This gives $u^-_{a,p}=u^-_{b,p}$. The argument also works in the reversed order with its own directed strike. It uses no equivariance of an arbitrary rule choosing representatives of a quotient.

## 2. What is maximized

The identity above holds throughout the *shared* parameter domain with the two specializations held fixed. For example, on a circle $|t|_p=r>|\theta|_p$ the function $t-\theta$ has constant norm $r$, although its value at $t=\theta$ is zero. Even the full rank row $(1,c(t-\theta))$ has max norm $1$ at $\theta$ and $|c|_p r>1$ on that circle if $|c|_p>1/r$. This example tests the logical inference from a slice to a whole circle. It makes no claim about the value of a particular volume functional.

[Five.tests and Five.Reads](../SectionConjecture/LogBound/SignedSamples/Five.lean) register the positive cap, positive complex test, trace loss, common internal complex test and common internal receiver test. There is exactly one negative receiver test. For that common row use the following two identities at the same hub address.

* The value in [Match.Reads](../SectionConjecture/LogBound/SignedSamples/Pair.lean) comes from [FrostTest.values](../SectionConjecture/LogBound/PriceRows/Receiver.lean). By [values_eq](../SectionConjecture/LogBound/ReceiverRows/Frost.lean) this is the limit of the best values at the hub.
* The actual entry is the limit for that row at the lowered tuple of selected units. Apply [compiled_minus_eq_marked](../SectionConjecture/LogBound/FullRows/CompiledMarked.lean) with the common frozen gate evaluations, exact scores and the actual port order. For the arc entry first apply the identity of §1. Use [throughPoint_lower](../SectionConjecture/LogBound/FullRows/HubRoot.lean) on the shared axes.

These are the two fields of [Signed.Matched](../SectionConjecture/LogBound/Signed/Hub.lean). The common unit selection makes the difference tend to zero along the cloud. Equality of the best and actual values at each cloud index is unnecessary. A second supremum varying $t$ and $\mathbf e$ independently would have no justification from §1.

## 3. Why the budgets must be computed separately

The positive arc calculation includes the two additional transports. Their ramp slope can be charged at $k^{1-a_-/2+o(1)}$ in trchoice 73–88. The time depth is $S_t=c_* k^a$ and remains so through trchoice 166–170. Simply replacing the last two matrices by identities leaves the old numerical budget in [blockBudget](../SectionConjecture/LogBound/FullRows/Suite.lean).

There is a test for this error even if the assigned slope $v$ in time is zero. [Growth.axes](../SectionConjecture/LogBound/PriceBounds/Caps.lean) requires [Accepts](../SectionConjecture/LogBound/PriceBounds/Slopes.lean). Its witnesses have $Y>0$, $v+1\le GX$, $Y\le GS_t$ and $X/Y\le q$. For positive depths this implies
$$
 \frac{v+1}{S_t}\le G^2 q .
$$
Here $G$ is at most polylogarithmic by [Size](../SectionConjecture/LogBound/PriceBounds/Size.lean). With the [common rate](../SectionConjecture/LogBound/CostedLists/Heights.lean), the expression in parentheses in the common bound of trchoice 258–263, the right hand side is $o(k^{-a})$. Indeed the conditioning factor there is at least one up to a fixed constant and $1-\alpha>100a_+$ by trchoice 175–176. Even the term $1/S_t$ is too large. The extra $1$ comes from convolution.

The common internal row depends on $Q_\varpi$ directly. Omit the arc time and error axes there. A fixed coefficient such as $\theta$ remains a coefficient. If an implementation uses an enlarged set of axes for typing, unused axes need independent admissible depths and a fresh cost calculation. Share the unstruck programs, scores, finite instructions, windows and identified leaf evaluations. Keep the analytic parameters and bounds for the common and arc calculations separate.

## 4. What is compared at infinity

Evaluate the arc negative row from the **arc** positive instructions with the last operations removed. Use the common negative row at the common point. The trace witness controls the positive part of the difference of the two *means*. It does not supply entrywise equality between those two complex calculations.

[Same](../SectionConjecture/LogBound/SignedSamples/Numbering.lean) divides the first list by its first argument and the second by its second argument. At a successful observation [Loss.Reads](../SectionConjecture/LogBound/SignedSamples/Loss.lean) requires activity and identifies the source minus and internal lists, in that order, with the arc and common readings after normalization. Match.Reads identifies the latter internal list with the common complex test. The almost-everywhere assertion in [Aligned](../SectionConjecture/LogBound/ScoredTrace/Charts.lean) pays for the integrated estimate. Supply the displayed list identifications on the actual retained observations as well.

Finally write $A=u^+_{a,p}$, $B=u^+_{a,\infty}$, $C=u^-_{a,\infty}$, $D=u^-_{b,\infty}$, $F=u^-_{b,p}$. Substitution from §1 gives
$$
 (A-F)-(B-C)
 = (A-E^+)+(E^+-B)+(C-D)+(D-F).
$$
Upper bound the first and third summands by their positive parts and the other two by their absolute values. This is precisely the direction needed in trchoice. The [positive receiver entry](../SectionConjecture/LogBound/SignedSamples/Lead.lean) is a cap. No positive receiver matching is invoked for $H$.

The remaining Lean construction must provide the actual disks, convergent specializations, continuation on the full fibres, and common scoring and placement data for the compiled programs. The row identities named above have hypotheses about these data.

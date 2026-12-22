Sections, covers and abelian logarithms
Research draft, 21 December 2026

Proposed proof for critical review. Theorem 5.1 uses classical inputs. The global deduction uses OpenAI/math as indicated in Section 1 and a new logarithm bound (L). The proposed proof of this bound in Parts II and III needs review, especially the simultaneous comparison of Sections 19 to 23. The new deductions have not been independently verified.

To typeset the paper use pdflatex traced.tex three times in this directory. It uses standard TeX Live packages and the bibliography is included in the TeX files. Use the same procedure for the short guide indextraced.tex. No Lean tools are used.
Optional finite examples in verify/ can be run directly with python3.
The tests do not verify the geometric or analytic estimates.
The finite tests used for the new constructions include the following.
check_fivepositive.py and check_syncframe.py cover the flags of Sections 15–17 and the joint Taylor action in Sections 18 and 21. The latter uses check_integral.py. Earlier variants are in check_paired.py, check_twoaxis.py, check_onesource.py and check_threeread.py.
check_affineorbit.py checks the count in Section 12, check_radial.py verifies finite formulas in Appendix C, and check_fulltrace.py concerns the averaging order in Section 22.
check_junction2.py verifies the coalescing polynomial and the order of contact in Section 18.
check_jets.py, check_relative.py, check_divisionmean.py and check_cyclotomic.py test substitutions, jet ranks, the trace scale, and compatibility of scalar markings.
check_frames.py, check_jointarray.py, check_four.py, check_integral.py, check_rows.py, check_hermite.py, and check_angles.py concern finite calculations used in the comparison or its variants.
check_splitdefect.py tests finite models of Section 4.
The remaining examples include checks of supplementary arguments and earlier versions. The finite checks are optional and illustrate particular algebraic steps. None of the results depends on these computations.

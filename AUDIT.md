# Release audit

The verification script builds the module from source with warnings treated as errors, replays the compiled module, checks the normalized formulation, then compares the example results. Its expected logs and inputs are covered by SHA256SUMS.

## Mathematical checks

- The theorem allows repetitions and the empty family. The nonempty hypothesis is on the ground set.
- Complementation maps distinct original members containing a point to distinct enlarged-family members avoiding it. The inequality goes in the direction needed for an upper bound.
- Input pairing uses increasing membership. The singleton coefficient is nonpositive under the chosen Walsh convention.
- No common point is lost by deleting an absent coordinate. The restricted section is still three-wise intersecting. Its normalized coefficients on the smaller cube are x+y. The full-cube representation gives half those coefficients twice.
- The exceptional pair is (a,−m). Its contribution is a²(a+m)². The mixed quadratic sum equals −m/2 and the mixed cubic sum vanishes.
- For the nontrivial sign case in the pair inequality, opposite signs imply m+x+y ≥ 0. Thus a positive product xy(m+x+y) forces both xy and m+x+y positive.
- The polynomial bound uses a>0 only after separating the empty case. The paper differentiates on the closed interval and the Lean proof factors the residual instead.
- The conclusion gives an all-dimensions upper bound. The sharp conjectural coefficient 1/16 remains beyond it.

## Limits

The statement audit imports the proof. Kernel replay uses the same Lean toolchain. The Python checks are finite examples. None replaces independent review of the mathematics, literature or attribution. This package makes no world-priority claim.

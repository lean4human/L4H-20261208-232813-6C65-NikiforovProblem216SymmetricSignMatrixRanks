# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Ranks of symmetric sign matrices with equal nonzero singular values (Nikiforov’s Problem 2.16)

## Original statement

    For which positive integers $k$ is $S_k$ nonempty? Here $S_k$ is the class of finite real symmetric matrices with entries in $\{-1,1\}$ and exactly $k$ nonzero singular values, all equal.
    
    Give a criterion that determines membership in the set of admissible ranks for every $k\ge 1$. The Lean target asks for a computable Boolean rule whose answer is true exactly at the ranks for which such a matrix exists.

## Source or original work

    Vladimir Nikiforov, Extrema of graph eigenvalues, arXiv:1502.00359v1 (2 February 2015). §2.4, Problem 2.16, printed and PDF p. 8. The same question appears in §3.2, Problem 3.8 of arXiv:1510.02850v2, p. 25.

## Definitions and assumptions

    The matrix order $n$ may be any finite integer $n\ge k$, and diagonal entries are subject to the same sign condition as all other entries. Singular values are the nonnegative square roots of the eigenvalues of $A^{\mathsf T}A$, counted with multiplicity. The rank condition counts the nonzero singular values. The squared Frobenius norm is $n^2$, so their common value is $n/\sqrt{k}$, as in Proposition 2.14.

# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Catalan enumeration for Zhao’s stack avoiding 13-2 and 31-2

## Original statement

    Let $\sigma_1=\underline{13}2$ and $\sigma_2=\underline{31}2$. Write $\operatorname{Sort}_n(\mathrm{SC}_{\sigma_1,\sigma_2})$ for the sorting class of the right-greedy stack-sorting map that avoids both patterns. Zhao conjectures that for every positive integer $n$,
    $$
    \bigl|\operatorname{Sort}_n(\mathrm{SC}_{\sigma_1,\sigma_2})\bigr|
    = C_n = \frac{1}{n+1}\binom{2n}{n}.
    $$
    Table 4 identifies $C_n$ with the Catalan numbers (OEIS A000108). The conjecture starts at $n=1$. For $n=1,2,3,4$, the values are $1,2,5,14$.

## Source or original work

    William Zhao, Stack-sorting with stacks avoiding vincular patterns, arXiv:2410.17057v1 (2024), Section 5, Table 4 and the following conjecture sentence, page 21.

## Definitions and assumptions

    The input is a permutation of $\{1,\ldots,n\}$. Read the input left to right and the stack from top to bottom. An occurrence of either forbidden pattern is a triple of entries in the indicated relative order whose first two positions are adjacent. For each next input entry, push it as soon as the resulting stack avoids both patterns. If the push is forbidden, pop the top entry to the output and retry with the same input entry. After consuming the input, pop the remaining stack to the output. The sorting class consists of inputs whose output avoids classical $231$, meaning that there are no output positions $i<j<k$ with $\pi_k<\pi_i<\pi_j$.

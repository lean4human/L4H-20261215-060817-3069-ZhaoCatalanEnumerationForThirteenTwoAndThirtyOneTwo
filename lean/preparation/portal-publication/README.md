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

## Source attribution

Authors: William Zhao

Location: Section 5, printed and PDF page 21, Table 4, A000108 row, third pair on the second printed line, and the conjecture sentence immediately below.

William Zhao posed the vincular enumeration. Zhao, Lemma 2.2, identifies the two stack restrictions with classical 132 and 312 avoidance. Baril, Cerbai, Khalil and Vajnovszki, Theorem 2, and Berlow, Corollary 1.7, give the Catalan enumeration for the resulting classical stack for every positive length.

Previous manuscript commit: `f568c25d996e1888df3958aed561d4a8689892c7`

## 中文题名

Zhao 的 13-2 与 31-2 规避栈的卡特兰枚举猜想

## 中文题面

令 $\sigma_1=\underline{13}2$、$\sigma_2=\underline{31}2$。记 $\operatorname{Sort}_n(\mathrm{SC}_{\sigma_1,\sigma_2})$ 为同时规避这两个模式的右贪心栈排序映射的排序类。Zhao 猜想，对每个正整数 $n$，
$$
\bigl|\operatorname{Sort}_n(\mathrm{SC}_{\sigma_1,\sigma_2})\bigr|
= C_n = \frac{1}{n+1}\binom{2n}{n}.
$$
表 4 将 $C_n$ 与 OEIS A000108 的卡特兰数对应起来。猜想从 $n=1$ 开始，$n=1,2,3,4$ 时的值依次为 $1,2,5,14$。

## 中文假设

输入是 $\{1,\ldots,n\}$ 的一个排列，按从左到右的顺序读取，栈按从顶到底读取。禁用模式的出现是指三个元素的相对大小次序与该模式相同，且这三个元素中的前两位在栈中相邻。若压入下一个输入元素后栈仍同时规避这两种模式，就立即压入。若不能压入，就将栈顶弹到输出，并用同一个输入元素重试。读完输入后，依次将栈中剩余元素弹到输出。排序类由输出规避经典模式 $231$ 的输入组成，即输出中不存在满足 $\pi_k<\pi_i<\pi_j$ 的位置 $i<j<k$。

## 中文来源说明

William Zhao，《Stack-sorting with stacks avoiding vincular patterns》，arXiv:2410.17057v1（2024），第 5 节第 21 页，表 4 及表后的猜想原句。

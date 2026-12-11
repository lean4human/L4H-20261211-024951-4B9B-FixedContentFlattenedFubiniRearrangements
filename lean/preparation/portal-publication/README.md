# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Fixed-content rearrangements of flattened Fubini rankings

## Original statement

    Fix a reduced content $c=(c_1,\ldots,c_m)$ admitting a flattened Fubini ranking with strict ascent runs and strictly increasing run leaders. A run is a maximal contiguous block with adjacent entries increasing under the chosen comparison. Its leader is its first entry. Count distinct rank tuples with this content in each of the three other conventions. These have weakly increasing leaders for strict runs, strictly increasing leaders for weak runs, or weakly increasing leaders for weak runs. For each convention, also count tuples with exactly $k$ runs of its chosen kind.
    
    Let $G_k(c,p)$ be the following row count for a given convention, where $p$ is either absent or a pair consisting of the previous run's leader and last letter. For $k=0$, the value is one if every remaining multiplicity is zero, and zero otherwise. For $k>0$, choose a nonzero vector $r$ with $0\le r_i\le c_i$. Its row is the word in increasing letter order with $r_i$ copies of letter $i$. For strict runs, require $r_i\le1$ for every $i$. Write $a,b$ for the row's first and last letters. When $p=(a_0,b_0)$ is present, require that $a_0,a$ satisfy the chosen leader comparison and that $b_0\ge a$ for strict runs or $b_0>a$ for weak runs. Sum $G_{k-1}(c-r,(a,b))$ over these choices.
    
    Show that the count with exactly $k$ runs is $G_k(c,\varnothing)$, where $\varnothing$ denotes the absent previous row. The total is $\sum_{k=0}^{n}G_k(c,\varnothing)$ for $n=\sum_i c_i$. A tuple may belong to more than one convention.

## Source or original work

    Kenny Barrese, Jennifer Elder, Pamela E. Harris, and Anthony Simpson, Enumerating flat Fubini rankings, Art Discrete Applied Mathematics, accepted manuscript (2026). Section 6, item (7), page 23. DOI 10.26493/2590-9770.1883.9e1.

## Definitions and assumptions

    Let $m\ge 1$. The reduced content lists the positive multiplicities in increasing order of rank. Theorem 4.2 characterizes the eligible contents by $1\le c_i\le i$ for $1\le i\le m$. Letter $i$ represents the Fubini rank $1+\sum_{j<i}c_j$. This increasing relabeling preserves all comparisons and the number of distinct tuples. A strict run continues at $x<y$ and a weak run continues at $x\le y$.

# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Sikora’s Question 9.5 on the painting threshold of a balanced complete bipartite join

## Original statement

    For every positive integer $m$, let $T(m)$ be the least nonnegative integer $k$ such that $\chi_P(K_{m,m}\vee K_k)=k+2$, where $\chi_P$ is the paint number. Determine the order of growth of $T(m)$. In particular, establish that $T(m)=\Theta(m)$.
    
    More explicitly, the minimum is attained for every $m\ge 1$, and there are positive integers $A,B,N$ such that $m\le A\,T(m)$ and $T(m)\le Bm$ for every $m\ge N$.

## Source or original work

    Witold Sikora, An Alon–Tarsi Analogue of Ohba’s Theorem, arXiv:2611.37757v1, 27 November 2026, §9, Question 9.5, p. 21. The introduction defines graph join and identifies the paint number as the online list-colouring parameter. Version 2 retains the question on p. 24.

## Definitions and assumptions

    The graph $K_{m,m}\vee K_k$ consists of two independent parts of size $m$ and a clique of size $k$, with every edge between different parts and every edge from the clique to the bipartite graph. The empty graph is allowed as $K_0$. Its chromatic number is $k+2$ for $m\ge 1$.
    
    With initial token budget $n$, every vertex starts unpainted with $n$ tokens. In each round Lister marks a nonempty set of unpainted vertices and removes one token from each marked vertex. Painter permanently paints any independent subset of the marked vertices, including the empty subset. Painter loses if an unpainted vertex has no tokens after the reply, and wins when all vertices are painted. The paint number $\chi_P$ is the least uniform initial budget for which Painter has a winning strategy.

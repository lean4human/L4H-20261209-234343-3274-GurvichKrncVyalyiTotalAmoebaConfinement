# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Gurvich–Krnc–Vyalyi Conjecture 1 on total confinement of amoebas

## Original statement

    Let $H$ be a finite simple tree, $m\colon V(H)\to\mathbb{N}$ a vertex multiplicity function, and $\ell\in\mathbb{N}$ an extension length. Set $A=(H,m)$ and $k=\sum_{v\in V(H)}m(v)$. If the maximum degree satisfies $\Delta(H)>k+2$, then $A$ is totally confined for $\ell$-growth. That is, every finite tree $T$ containing a copy of $A$ embeds in a finite tree $S$ that contains a copy of $A$ and in which every copy of $A$ is dead.

## Source or original work

    Vladimir Gurvich, Matjaž Krnc, and Mikhail Vyalyi, Growing Trees and Amoebas’ Replications, arXiv:2401.07484v2 (2025), DOI 10.1007/s00025-025-02421-6. §3.1, Conjecture 1, printed and PDF p. 11, immediately after Corollary 12. The definitions of growth, deadness and total confinement are in §2, pp. 3–5.

## Definitions and assumptions

    The number of roots $k$ counts multiplicity. The natural numbers include zero for both $m(v)$ and $\ell$.
    
    A copy of $A$ in a tree $G$ consists of a subtree isomorphic to $H$ with the multiplicities transported by the isomorphism. At each vertex of this copy, attach the prescribed number of paths of $\ell$ edges, identifying one endpoint of each path with that vertex. All other path vertices are distinct from each other and lie outside the copy, so the arms are realized simultaneously.
    
    An $\ell$-growth of a specified copy in $G$ is a finite tree containing $G$ and such an extension of that same copy, with the smallest total edge count among all such trees. A copy is dead if every minimizing growth coincides with $G$ under its containing map.

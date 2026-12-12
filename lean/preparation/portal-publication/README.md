# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Totally colored irregular hosts for disconnected patterns (Dovzhenok, Problem 1(2))

## Original statement

    Let $\mathcal C$ be any nonempty palette and let $(F,\phi)$ be any totally $\mathcal C$-colored finite simple undirected graph. Suppose $|V(F)|\ge 3$, $F$ is disconnected, and $|E(F)|\ge 2$. For a totally $\mathcal C$-colored finite simple undirected host $(G,\chi)$, let $d_{G,\chi}(v;F,\phi)$ count the subgraphs of $G$ that contain $v$ and, with the inherited coloring, are color-isomorphic to $(F,\phi)$. Call the host $(F,\phi)$-irregular if these counts are pairwise distinct over its vertices.
    
    Must there exist infinitely many such $(F,\phi)$-irregular hosts, pairwise non-isomorphic as totally colored graphs?

## Source or original work

    Tatiana Dovzhenok, preprint on irregular graphs with colors on all vertices and edges, arXiv:2612.05704v1, December 3, 2026. See Section Four, page eight, the second item of Problem One, and Section One, page two, for the definitions.

## Definitions and assumptions

    A total coloring assigns a color to each vertex and each edge and may be arbitrary. A subgraph consists of a vertex subset and any subset of host edges with both endpoints in that vertex subset. Each qualifying subgraph is counted once. A color isomorphism is a graph isomorphism preserving all vertex and edge colors. The pattern and hosts use the common palette $\mathcal C$.

## Source attribution

Authors: Tatiana Dovzhenok

Location: Section Four, page eight, Problem One, second item. The pattern is disconnected and undirected and has at least two edges. The opening sentence specifies the minimum order and the infinite family.

Tatiana Dovzhenok posed the question in the second item of Problem One. Trureturing contributors formalized a refutation of the universal sufficient condition using a totally colored matching of two edges.

Previous manuscript commit: `69b2274e4e664762ae66599bef51d1f4e33a29d8`

## 中文题面

设 $\mathcal C$ 为任意非空调色板，$(F,\phi)$ 为任意赋有 $\mathcal C$ 全着色的有限无向简单图。假设 $|V(F)|\ge 3$，$F$ 不连通且 $|E(F)|\ge 2$。对赋有 $\mathcal C$ 全着色的有限无向简单宿主图 $(G,\chi)$，令 $d_{G,\chi}(v;F,\phi)$ 为包含 $v$ 且在继承宿主着色后与 $(F,\phi)$ 着色同构的子图数。若宿主各顶点的这一计数两两不同，则称其为 $(F,\phi)$-不规则图。

是否必有无穷多个这样的 $(F,\phi)$-不规则宿主，作为全着色图两两不同构？

## 中文来源说明

Tatiana Dovzhenok 关于全着色不规则图的预印本，arXiv:2612.05704v1，二〇二六年十二月三日。原题见第四节第八页问题一第二项，定义见第一节第二页。

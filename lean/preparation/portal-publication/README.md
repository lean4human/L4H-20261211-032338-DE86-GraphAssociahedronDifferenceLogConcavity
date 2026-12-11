# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    González D’León–Wachs Conjecture 4.16 on log-concavity of the graph associahedron difference

## Original statement

    Let $G$ be any finite simple graph with $n$ vertices and $k$ connected components. Write
    $$
    D_G(t)=(-1)^{n-k}\mu_G(t)-h_{P_G}(t)=\sum_{i=0}^{n-k} a_i t^i.
    $$
    Conjecture 4.16 asserts that $a_i>0$ for every $0\le i\le n-k$ and that $a_i^2\ge a_{i-1}a_{i+1}$ for every $1\le i\le n-k-1$.
    
    The printed quantifier includes forests. Already for the single-vertex graph, $\mu_G(t)=h_{P_G}(t)=1$, so $a_0=0$. This refutes the strict-positivity clause as printed. The zero coefficient vector satisfies the log-concavity inequalities.

## Source or original work

    Rafael S. González D’León and Michelle L. Wachs, Weighted Bond Posets and a New Chromatic Symmetric Function, arXiv:2608.08692v1 (2026), DOI 10.48550/arXiv.2608.08692. Conjecture 4.16 in Section 4 on page 28. The definition of log-concavity is equation (7.5) on page 55.

## Definitions and assumptions

    The weighted bond poset $W\Pi_G$ consists of vertex partitions into nonempty blocks that induce connected subgraphs. Each block $B$ carries an integer weight between $0$ and $|B|-1$. One weighted partition lies below another if the underlying partition refines the latter and the following holds for every upper block. If that block is the union of $\ell$ lower blocks, its weight minus the sum of the lower weights belongs to $\{0,\ldots,\ell-1\}$. The minimum $\hat 0$ is the partition into singletons of weight zero. With $w(\pi)$ the total block weight,
    $$
    \mu_G(t)=\sum_{\pi\in\operatorname{Max}(W\Pi_G)} \mu_{W\Pi_G}(\hat 0,\pi)t^{w(\pi)}.
    $$
    Here $\mu_{W\Pi_G}$ is the incidence Möbius function. The maximal elements are precisely the weighted partitions whose blocks are the connected components.
    
    The graph associahedron $P_G$ is the Minkowski sum of the coordinate simplices $\operatorname{conv}\{e_v:v\in B\}$ over the nonempty vertex sets $B$ that induce connected subgraphs. Its dimension is $n-k$, and if $f_i$ counts its nonempty faces of dimension $i$, then
    $$
    h_{P_G}(t)=\sum_{i=0}^{n-k} f_i(t-1)^i.
    $$

## Source attribution

Authors: Rafael S. González D’León, Michelle L. Wachs

Location: Conjecture 4.16 in Section 4 on page 28. The definition of log-concavity is equation (7.5) on page 55.

Registration kind: `written-result`

González D’León and Wachs stated Conjecture 4.16 and the path-graph equality giving the singleton disproof. They credit N. Avila, S. A. Carrillo and Rafael S. González D’León for coefficientwise nonnegativity and equality for all forests.

Previous manuscript commit: `a54ef488b1299e08dc59a1c0733e863effef7a7b`

## 中文题面

设 $G$ 为任意具有 $n$ 个顶点和 $k$ 个连通分量的有限简单图。记
$$
D_G(t)=(-1)^{n-k}\mu_G(t)-h_{P_G}(t)=\sum_{i=0}^{n-k} a_i t^i.
$$
猜想 4.16 断言，对每个 $0\le i\le n-k$ 都有 $a_i>0$，并且对每个 $1\le i\le n-k-1$ 都有 $a_i^2\ge a_{i-1}a_{i+1}$。

原文的量词包含森林。仅有一个顶点时，$\mu_G(t)=h_{P_G}(t)=1$，故 $a_0=0$，反驳原文的严格正性断言。全零系数列满足对数凹不等式。

# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Classification of sharp cyclic labelings of graphs of power-of-two order

## Original statement

    Classify the sharp cyclic labelings of simple graphs of power-of-two order by a structural criterion on the labeled adjacency matrix. For each graph and each fixed labeling from the assumptions, show that the criterion below is equivalent both to sharpness and to the spectral edge-energy equality
    $$
    E_{\mathrm{edge}}(G,\pi)=N^2\operatorname{tr}(A^4).
    $$
    
    For $N=2$, the criterion is that the labeled graph is $K_2$.
    
    For $N\ge 4$, put $M=N/2$ and use $e(u)=2u$ and $o(u)=2u+1$ for $u\in\mathbb Z_M$. These are even and odd labels in $\mathbb Z_N$. The criterion requires four step sets $U,V,X,Y\subseteq\mathbb Z_M$. The sets $U$ and $V$ are closed under negation and omit zero. Every member of $X$ has parity different from every member of $Y$, with parity taken modulo two. Writing $1_S$ for the indicator of a set $S$, the four adjacency blocks must satisfy
    $$
    \begin{aligned}
    A_{e(u),e(v)}&=1_U(u-v),&
    A_{o(u),o(v)}&=1_V(u-v),\\
    A_{e(u),o(v)}&=1_X(u-v)+1_Y(u+v),&
    A_{o(u),e(v)}&=1_X(v-u)+1_Y(v+u)
    \end{aligned}
    $$
    for all $u,v\in\mathbb Z_M$.
    
    Define $\chi_m(t)=\exp(2\pi i t/m)$ for $t\in\mathbb Z_m$ and any integer representative of $t$. At each $k\in\mathbb Z_M$ let
    $$
    \widehat S(k)=\sum_{t\in S}\chi_M(-kt),
    \qquad
    (a,b,x,y)=(\widehat U(k),\widehat V(k),\widehat X(k),\widehat Y(k)).
    $$
    If $k\ne-k$ and $y\ne 0$, require $a=b=x=0$. In every other case, take $\widetilde k$ to be the representative of $k$ in $\{0,\ldots,M-1\}$, considered as a label in $\mathbb Z_N$, and set
    $$
    z=\chi_N(\widetilde k)
    \begin{cases}
    x+y,& k=-k,\\
    x,& k\ne-k.
    \end{cases}
    $$
    Require either $a=b$ and $\operatorname{Im}z=0$, or $a+b=0$ and $\operatorname{Re}z=0$. The same four sets must pass the test for every $k$.

## Source or original work

    Vishal Gupta, Sam Ferguson, Alex Iosevich, Joshua Iosevich, Haoyuan Tian, Ben Song. Additive energy and Fourier complexity of graphs. arXiv:2610.31807v1, 2026. Question Twelve dot One, the subquestion on powers of two.

## Definitions and assumptions

    Let $N=2^r$ with $r\ge 1$. Let $G$ be a simple graph with $N$ vertices and $s>0$ undirected edges. Fix an arbitrary bijection $\pi\colon\mathbb Z_N\to V(G)$, where $\mathbb Z_N=\mathbb Z/N\mathbb Z$. Write $A_{uv}=1$ if $\pi(u)$ is adjacent to $\pi(v)$ and $A_{uv}=0$ otherwise.
    
    For the normalized two-dimensional Fourier transform of the labeled adjacency, write
    $$
    B_{mn}=\frac{1}{N}\sum_{u,v\in\mathbb Z_N}A_{uv}\exp\!\left(-\frac{2\pi i(mu+nv)}{N}\right).
    $$
    The Fourier ratio and graph energy are
    $$
    \operatorname{FR}(G,\pi)=
    \frac{\displaystyle\sum_{m,n\in\mathbb Z_N}|B_{mn}|}
    {\displaystyle\sqrt{\sum_{m,n\in\mathbb Z_N}|B_{mn}|^2}},
    \qquad
    \mathcal E(G)=\sum_{j=1}^{N}|\lambda_j(A)|,
    $$
    with the adjacency eigenvalues counted with multiplicity. The fixed labeling $\pi$ is sharp if $\operatorname{FR}(G,\pi)=\mathcal E(G)/\sqrt{2s}$. A graph admits a sharp cyclic labeling exactly when some bijection satisfies the fixed-label criterion.
    
    Let $D_\pi=\{(u,v)\in\mathbb Z_N^2:A_{uv}=1\}$, containing both orientations of each edge. The edge energy $E_{\mathrm{edge}}(G,\pi)$ is the number of ordered quadruples $(d_1,d_2,d_3,d_4)\in D_\pi^4$ such that $d_1+d_2=d_3+d_4$ in $\mathbb Z_N^2$.

# Almost regularity of dense spanning-tree maximizers

## 1. Statement and prior scope

Given $n,m$, a simple graph $G$ with $n$ vertices and $m$ edges is **tree-optimal** if its number $\tau(G)$ of spanning trees is maximal among all such simple graphs. Write $d=2m/n$ and let $d_i$ denote vertex degrees.

**Theorem.**

* For every fixed $p>0$, all tree-optimal graphs with $d\ge pn$ have $\max_i d_i-\min_i d_i=O_p(1)$.
* For every fixed $p>1/\sqrt2$ there exists $n_0(p)$ such that for all $n\ge n_0(p)$ and every $m$ with $d\ge pn$, **every** tree-optimal graph is almost regular:
$$
                               \max_i d_i-\min_i d_i\le1 .
$$

This includes ties and all integer edge counts in the stated range. There is no padding or divisibility condition. We do not claim the threshold is sharp or give an effective cutoff.

The nondegenerate almost-regularity question is whether **every** tree-optimal simple graph, for $m\ge n$, must have all degrees differing by at most one. For the attribution to [F. T. Boesch, *On unreliability polynomials and graph connectivity in reliable network synthesis*, J. Graph Theory 10 (1986), 339–352](https://doi.org/10.1002/jgt.3190100311), see the explicit statement immediately before [Romero–Petingi, Proposition 7, p. 4](https://arxiv.org/pdf/2610.36127#page=4) and their reference [4]. The necessary-condition formulation also appears in [Petingi–Rodríguez, *On the conjecture that among all graphs on n nodes and e edges, one with maximum number of spanning trees must be almost-regular*](https://www.researchgate.net/publication/2615285_On_the_Conjecture_That_Among_All_Graphs_on_N_Nodes_and_E_Edges_One_With_Maximum_Number_of_Spanning_Trees_Must_Be_Almost-Regular). The sparse qualification is essential in stating the question: at $m=n-1$ every tree is a maximizer, including stars, and below $n-1$ all spanning-tree counts are zero. This is not the conjecture that uniformly most reliable graphs always exist, or that tree-optimal graphs maximize edge connectivity.

The earlier [Petingi–Rodríguez characterization, Theorems 15–18](https://www.sciencedirect.com/science/article/pii/S0012365X01000954/pdf#page=13), includes all-maximizer almost regularity in fixed-core padding families. This asymptotic result, in the form of Romero–Petingi Proposition 7, fixes an almost-regular complement core with degrees $a-1,a$, adds disjoint copies of $K_a,K_{a+1}$ before complementation, and takes the resulting order sufficiently large relative to the core. In that formulation the density tends to one. The present result is uniform over a fixed positive-width interval of densities. Earlier results also exhibit complete almost-regular multipartite graphs as maximizers for their particular edge counts. The present theorem treats almost regularity, not the separate problem of minimizing induced three-vertex paths among almost-regular complement graphs, nor characterization of the actual maximizers. It does not cover the full range of Boesch's question.

## 2. Conditioning the Laplacian and the first exchange bound

Throughout §2 take any fixed $p>0$ with $d\ge pn$, and let $G$ be tree-optimal. All constants can depend on $p$ but not on $n,m,G$. Take $n$ sufficiently large. With $N=\binom n2$ and $(a)_k$ the falling factorial, comparison with the uniformly random $m$-edge graph and Cayley's formula give
$$
        \tau(G)\ge n^{n-2}\frac{(m)_{n-1}}{(N)_{n-1}}
                    \ge n^{n-2}(m/N)^{n-1}e^{-C_p}.
 \tag{1}
$$
Indeed each labeled spanning tree occurs with the displayed probability and $\sum_{i<n}i/m=O_p(1)$, with all $i/m=O_p(1/n)$.

In particular $G$ is connected. Write $L$ for its Laplacian and $\lambda_i$, $2\le i\le n$, for the nontrivial eigenvalues, of mean $\mu=2m/(n-1)=nm/N$. The matrix-tree theorem and (1) imply
$$
       \sum_{i=2}^n\left(\lambda_i/\mu-1-\log(\lambda_i/\mu)\right)
                    =-\log\frac{n\tau(G)}{\mu^{n-1}}\le C_p.
$$
Each summand is nonnegative and diverges as its argument $\lambda_i/\mu$ tends to zero. Hence $\lambda_i\ge c_p n$ for every $i\ge2$. Testing on $\mathbf e_i-\mathbf1/n$ gives $d_i\ge c'_p n$. Here $\mathbf e_i$ are standard basis vectors and $\mathbf1$ is the all-ones vector.

Let $A$ be the zero-diagonal adjacency matrix of the **complement**, $D=\operatorname{diag}(d_i+1)$, $J=\mathbf1\mathbf1^T$ and
$$
                 M=L+J=D+A,\qquad B=M^{-1}.
$$
We have $\det M=n^2\tau(G)$ and $\|B\|_{\rm op}=O_p(n^{-1})$. The exact identity
$$
                 B=D^{-1}-D^{-1}AD^{-1}+D^{-1}ABAD^{-1}
 \tag{2}
$$
gives $B_{ij}={\bf1}_{i=j}/(d_i+1)+O_p(n^{-2})$ uniformly, since each column of $A$ has norm at most $\sqrt n$.

Choose $x,y$ with gap $s=d_x-d_y\ge2$. There is a vertex $z\notin\{x,y\}$ adjacent in $G$ to $x$ but not to $y$ (indeed there are at least $s$). Put $a=\mathbf e_x-\mathbf e_z$, $b=\mathbf e_y-\mathbf e_z$. Replacing $xz$ by $yz$ in $G$ changes $M$ to $M-aa^T+bb^T$. Its determinant divided by $\det M$ is at most one by optimality, even if the new graph is disconnected. By the two-column determinant lemma this reads
$$
             b^TBb-a^TBa\le(a^TBa)(b^TBb)-(a^TBb)^2 .
 \tag{3}
$$
The right side is $O_p(n^{-2})$. By the entry estimate, the left side is
$$
                 (d_y+1)^{-1}-(d_x+1)^{-1}+O_p(n^{-2}).
$$
Taking $x,y$ of maximum and minimum degree proves $s=O_p(1)$ and hence the first assertion.

## 3. Resolvent form of the second exchange bound

Write $t=d+1$, $\rho=(n-t)/t$ and $u_i=A\mathbf e_i$. By §2, $D=tI+O_p(1)$ in operator norm and all complement degrees are $\rho t+O_p(1)$. Put
$$
                  H=(I+A/t)^{-1},\qquad
                  K_{ij}=t^{-1}u_i^T H u_j .
$$
This inverse exists for large $n$ since $tI+A$ differs from $M$ by a bounded operator, and $M$ has smallest eigenvalue at least $c n$. Consequently $\|H\|_{\rm op}=O_p(1)$ and $\|B-t^{-1}H\|_{\rm op}=O_p(n^{-2})$ by the resolvent identity. The $K_{ij}$ are uniformly bounded. Expanding (2) entrywise gives
$$
       B_{ij}=\frac{{\bf1}_{i=j}}{t}
           +\frac{-{\bf1}_{i=j}(d_i-d)-A_{ij}+K_{ij}}{t^2}
           +O_p(n^{-3}).
 \tag{4}
$$
Indeed $u_i^T B u_j=K_{ij}+O_p(n^{-1})$ by the column norm bounds.

For the exchange of §2 the leading values of $a^TBa,b^TBb,a^TBb$ are $2/t,2/t,1/t$, respectively, with errors $O_p(n^{-2})$. Since $A_{yz}=1$ and $A_{xz}=0$, multiplying (3) by $t^2$ gives
$$
      s-1\le K_{xx}-K_{yy}+2(K_{yz}-K_{xz})+O_p(n^{-1}).
 \tag{5}
$$
We now show that the right side cannot be at least one for every such exchange when $d/n$ stays strictly above $1/\sqrt2$.

## 4. A centered average over the exclusive neighbors

Suppose otherwise along a sequence $n\to\infty$, choosing a pair $x,y$ of degree gap $s\ge2$ in every counterexample. Pass to a subsequence with $\rho\to\rho_0\le 1/p-1<\sqrt2-1$. Put
$$
 u=u_x,\quad v=u_y,\quad w=v-u,\quad
 R=\{i:w_i=1\},\quad h=|R|,\quad \alpha=h/t .
$$
Then $w$ has $h-s$ negative entries, since $\mathbf1^Tw=s$. The valid choices of $z$ in (5) are all of $R$ except possibly $x$ when $xy$ is a nonedge of $G$. Pass further to $\alpha\to\alpha_0$. If $\alpha_0=0$, the expression on the right of (5) without the error is $t^{-1} w^T H(2u_z-u-v)$, of absolute value $O_p(\sqrt{h/n})=o(1)$, a contradiction. So $h$ is of order $n$.

Average the expression in (5) over all of $R$, adding at most one bounded exceptional summand at cost $O_p(1/n)$. With $r=\mathbf1_R$ and $HA=t(I-H)$ this gives
$$
  1\le s-1\le
      -\frac{w^TH(u+v)}{t}+\frac{2w^THAr}{ht}+o(1)
      =2-\frac1h w^TH\big(2r+\alpha(u+v)\big)+o(1).
 \tag{6}
$$
Here $w^Tr=h$. The ensuing lower bound for the subtracted term is where centering matters.

Put $y_0=|w|+\alpha(u+v)$ (entrywise absolute value) and $y_1=y_0-(\mathbf1^Ty_0/n)\mathbf1$. We have
$$
 \begin{aligned}
       \|w\|^2&=2h+O_p(1),& w^T y_1&=O_p(1),\\
       \|y_1\|^2&=2h(1-\alpha^2)+O_p(1),&
       \|w+y_1\|^2&=2h(2-\alpha^2)+O_p(1).
 \end{aligned}
 \tag{7}
$$
Indeed $y_0$ equals $1+\alpha$ on the $2h-s$ exclusive coordinates and $2\alpha$ on the $\rho t-h+O_p(1)$ common ones. Thus its mean is $2\alpha+O_p(1/n)$ by $n=(1+\rho)t$. Subtracting $n$ times the squared mean from $(2h-s)(1+\alpha)^2+4\alpha^2(\rho t-h+O_p(1))$ gives the asserted variance. Moreover
$$
                    H\mathbf1=(1+\rho)^{-1}\mathbf1+O_p(n^{-1/2})
                                  \quad\text{in Euclidean norm},
$$
since $(I+A/t)\mathbf1=(1+\rho)\mathbf1+O_p(n^{-1/2})$ in that norm. Hence $w^TH\mathbf1=O_p(1)$. Because $2r=w+|w|$, the term divided by $h$ in (6) changes by $o(1)$ on replacing $2r+\alpha(u+v)$ by $w+y_1$.

Finally $\|A/t\|_{\rm op}\le\rho+O_p(1/n)$ by the maximum row sum. Therefore all eigenvalues of $H$ asymptotically lie between $1/(1+\rho_0)$ and $1/(1-\rho_0)$. Subtract the midpoint $I/(1-\rho_0^2)$; the remaining operator has norm at most $\rho_0/(1-\rho_0^2)+o(1)$. By (7) and Cauchy–Schwarz,
$$
 \liminf\frac1h w^TH(w+y_1)
       \ \ge\ \frac{2}{1-\rho_0^2}
                    \big(1-\rho_0\sqrt{2-\alpha_0^2}\big)
       \ \ge\ \frac{2(1-\sqrt2\,\rho_0)}{1-\rho_0^2}>1.
$$
The strict inequality is equivalent to $1-2\sqrt2\,\rho_0+\rho_0^2>0$, valid on $[0,\sqrt2-1)$. This contradicts (6), proving the second assertion.

# Second differences and fixed-size transfer

This note gives the fixed-size transfer used in [the inverse-dimension theorem](INVERSE.md), with notation from [the variational proof](PROOF.md) and [fixed-excess benchmark adjustments](EXCESS-TRANSFER.md). Constants may depend on the compact proportion interval and on the fixed excess.

Recall that
$$
 B(G)=\max_{\epsilon_i=\pm1}\epsilon^TG\epsilon,\qquad
 F_a(G)=e^{a(m-B(G))/2}W_a(G),\qquad
 W_a(G)=\mathbb E_{J\sim{\rm Bern}(a)}\sqrt{\det G_{JJ}}
$$
in size $m$, empty determinant one. For each $D\ge r$, $\Lambda_D^{(r)}(a)$ is the largest $F_a$ among positive semidefinite matrices of size at most $D$ and nullity at least $r$, without any scale constraint, and $\Lambda^{(r)}(a)=\sup_D\Lambda_D^{(r)}(a)$. The fixed-size problem maximizes the mean $A_k(G)$ of $\sqrt{\det G_{JJ}}$ over uniform $k$-sets in size $N$ at $B(G)=N$, subject to the same positivity and nullity constraints. Denote this maximum by $M^{(r)}_{N,k}$ as before.

**Theorem.** Uniformly for $a\in K$,
$$
 0\le\Lambda^{(r)}(a)-\Lambda_D^{(r)}(a)
        \ll_{K,r}\frac{\log(2D)}{D}.
 \tag{1}
$$
Uniformly for $k/N\in K$,
$$
 M^{(r)}_{N,k}=\Lambda^{(r)}(k/N)+O_{K,r}\!\left(\frac{\log(2N)}{N}\right).
 \tag{2}
$$
In fact the fixed-size transfer itself costs only $O_{K,r}(1/N)$. This gives an $O_{K,r}(\varepsilon^{-1}\log(2/\varepsilon))$ dimension bound at additive accuracy $\varepsilon\in(0,1)$ in the limiting variational problem; it is not an algorithmic running time bound. Comparison with the limit at a different ratio $a$ costs an additional $O_{K,r}(|k/N-a|)$ by local Lipschitz continuity.

## 1. Second differences for fixed-size transfer

Use the hypotheses of §3 of the variational proof: $G$ is positive semidefinite of size $m$, $B(G)=m$, $m-\operatorname{tr}G=O(1)$, and $\|G-I\|_{\rm F}=O(1)$. For a selected set $J$, let $w_J=\sqrt{\det G_{JJ}}$, and let $u_i$ be the residuals of columns $x_i$, $i\notin J$, orthogonal to the chosen span. Write $l_i=|x_i|$, $b_i=|u_i|$ and $b_{ih}=|u_i\wedge u_h|$. Uniformly in $J$,
$$
 \sum_{i\notin J}(l_i-b_i)=O(1),\quad
 \sum_{i\notin J}(b_i-1)^2=O(1),\quad
 \left\|(\langle u_i,u_h\rangle)_{i,h\notin J}-I\right\|_{\rm F}=O(1).
 \tag{3}
$$
Indeed (8) of the variational proof also bounded the total squared projection by a constant. The residual Gram matrix differs from $G_{J^c,J^c}$ by subtracting a positive semidefinite matrix of bounded trace. Its operator norm is bounded as well. We get
$$
                \sum_{i\ne h}(b_i b_h-b_{ih})=O(1)
 \tag{4}
$$
with both indices outside $J$. If $b_i,b_h\ge1/2$, bound each difference by $4|\langle u_i,u_h\rangle|^2$. There are only boundedly many smaller lengths. For fixed $0<b_i<1/2$ and all $h$ with $b_h\ge1/2$, bound the sum by $2b_i^{-1}\sum_h|\langle u_i,u_h\rangle|^2=O(b_i)$ using the operator norm. A zero length contributes nothing, and pairs with both lengths small cost $O(1)$.

For random uniform $j$-sets, $\mathbb E w_J^2\le1$, and $\sum_{i\notin J}(b_i-1)$ has bounded fourth moment. For the latter it suffices by (3) to use the deterministic coefficients $c_i=l_i-1$. We have $\sum c_i=O(1)$ and $\sum c_i^2=O(1)$, so all power sums through degree four are bounded. Expanding the fourth moment, each equality pattern of four indices is multiplied by a common inclusion probability at most one. Its sum of monomials over distinct indices is a bounded linear combination of products of these power sums by inclusion-exclusion.

Appending two distinct uniform remaining indices gives, for $j\le m-2$,
$$
 A_{j+2}-2A_{j+1}+A_j
 =\frac{\mathbb E w_J\sum_{i\ne h}
     [(b_i-1)(b_h-1)-(b_i b_h-b_{ih})]}
   {(m-j)(m-j-1)}
 =O((m-j)^{-2}).
 \tag{5}
$$
Indeed the first sum is the square of the sum minus the sum of squares, and (3)–(4) and Cauchy–Schwarz apply. If $J$ is dependent all terms carrying $w_J$ vanish as they should. Hence for $a=k/m\in K$, with $Y\sim{\rm Bin}(m,a)$, Taylor summation about $k$ gives
$$
 W_a(G)=\mathbb E A_Y=A_k+O(1/m).
 \tag{6}
$$
For example, subtract $(Y-k)(A_{k+1}-A_k)$, whose expectation is zero. Below $(1+\max K)m/2$ the remainder is bounded by $C((Y-k)^2+|Y-k|)/m^2$ by (5). Above it the probability is exponentially small and the expression costs at most $O(m)$.

The fixed-size optimizer and the padded variational optimizer used in §§2–4 of the variational note satisfy the stated hypotheses. The padding comparison had relative error $O(1/N)$ already. Thus, writing $a=k/N\in K$, we obtain
$$
 \Lambda_D^{(r)}(a)-O(1/N)\le M^{(r)}_{N,k}
                    \le\Lambda^{(r)}(a)+O(1/N)
                      \qquad(r\le D\le N/2).
 \tag{7}
$$


# A cyclic counterexample to packing-minima transference

Research draft; not externally reviewed.

The conjectured inequality fails at **every interior index** in every dimension $n\ge3$. One centrally symmetric rational polytope per dimension and the standard lattice suffice.

## Statement and normalization

We use [Henk–Schymura–Xue, *Packing minima and lattice points in convex bodies*, arXiv:2005.02234, p. 2](https://arxiv.org/pdf/2005.02234#page=2): the difference body is $K_c=K-K$, **without a factor $1/2$**. With $\Lambda$ a full-rank lattice, their $i$th packing minimum is
$$
 \rho_i(K,\Lambda)=
 \inf\{r>0:(rK_c+L)\cap(\Lambda\setminus L)\ne\varnothing
       \text{ for every }(n-i)\text{-dimensional linear subspace }L\}.
$$
Equivalently one can test lattice subspaces; our certificate works for all real subspaces. Write $D^\star=\{y:\langle y,x\rangle\le1\ \forall x\in D\}$ for the polar, and $\Lambda^\star$ for the dual lattice. [Conjecture 2.2, p. 8](https://arxiv.org/pdf/2005.02234#page=8) proposes
$$
             \rho_j(K,\Lambda)\,\rho_{n-j+1}(K_c^\star,\Lambda^\star)
                           \ \ge\ \frac12\qquad (1\le j\le n).
$$

**Theorem.** For every $n\ge3$ there exists an origin-symmetric rational polytope $K$ with nonempty interior such that for $\Lambda=\mathbb Z^n$ and all $2\le j\le n-1$,
$$
          \rho_j(K,\Lambda)\,\rho_{n-j+1}(K_c^\star,\Lambda^\star)
                   \le\frac12\left(\frac{2n^2}{2n^2+1}\right)^2
                   <\frac12.
$$

## The certificate

Take indices cyclically modulo $n$. Define
$$
 h=1/n,\qquad b=1+h^2/2,\qquad \gamma=1/b,\qquad
 v_i=h e_i+b e_{i+1},\qquad y_i=e_{i+1}-h e_i .
$$
Let
$$
 Q_j=\{x: |x_j|\le1-h/2,\quad |x_k|\le h\quad(k\ne j)\},\qquad
 B=\operatorname{conv}\biggl(\bigcup_j Q_j\ \cup\ \{\pm v_i:1\le i\le n\}\biggr).
$$
All boxes and points are rational. Put $K=B/2$, so $K_c=B$ and $(K_c^\star)_c=2B^\star$.

We need two elementary inclusions:
$$
                        Q_j\subset B^\star,\qquad y_i\in\gamma B^\star.
\tag{1}
$$
In fact every point in any box has squared Euclidean norm at most
$$
                (1-h/2)^2+(n-1)h^2=1-3h^2/4,
$$
so pairings between any two boxes have absolute value at most one. For every $x$ in any of the boxes,
$$
     |\langle v_i,x\rangle|\le b(1-h/2)+h^2\le1,\qquad
     |\langle y_i,x\rangle|\le 1-h/2+h^2\le1-h^2/2.
$$
The larger coefficient pairs with the larger possible coordinate bound in these estimates, and $h\le1/3$. Finally $\langle y_i,v_i\rangle=b-h^2=1-h^2/2$. For the other $v_k$ the only possible nonzero pairings are $h$ and $-hb$, each of absolute value at most $1-h^2/2$ since $n\ge3$. This proves (1), as $1-h^2/2<\gamma$.

Now take **any** linear subspace $0\ne L\ne\mathbb R^n$. We show that some standard basis vector $e_j\notin L$ lies in both $\gamma B+L$ and $\gamma B^\star+L$.

* If $L$ is spanned by a subset of the coordinate vectors, the cycle has a transition $e_i\in L$, $e_{i+1}\notin L$. Then $\gamma v_i=e_{i+1}+\gamma h e_i$ and $y_i=e_{i+1}-h e_i$ are both congruent to $e_{i+1}$ modulo $L$. They lie respectively in $\gamma B$ and $\gamma B^\star$.
* Otherwise, subtract from a suitable vector of $L$ all its components on axes contained in $L$, obtaining a nonzero vector still in $L$. Divide by a coordinate of largest absolute value to obtain $x\in L$ with $x_j=1$, $|x_k|\le1$ for every $k$, and **$e_j\notin L$**. Then
$$
                        b e_j-hx\in Q_j,
$$
  since its $j$th coordinate is $b-h=1-h+h^2/2\le1-h/2$ and the others have absolute value at most $h$. By (1), $\gamma(b e_j-hx)$ lies in both scaled bodies, and it represents $e_j$ modulo $L$.

Thus even a line arbitrarily close to a coordinate axis causes no loss of uniformity: the representative is a lattice vector outside the subspace and the scale $\gamma<1$ is fixed. As $\Lambda^\star=\Lambda$, we have simultaneously
$$
        \rho_i(K,\Lambda)\le\gamma,\qquad
        \rho_i(K_c^\star,\Lambda^\star)\le\gamma/2
                \quad (1\le i\le n-1).
$$
Applying these bounds to the complementary indices proves the theorem. $\square$

In particular in dimension three the data are $h=1/3$, $b=19/18$, the box half-widths are permutations of $(5/6,1/3,1/3)$ and the product at $j=2$ is at most $162/361<1/2$. No conclusion contradicts the endpoint identities at $j=1,n$; those would require using the zero subspace, which is deliberately excluded from the certificate.

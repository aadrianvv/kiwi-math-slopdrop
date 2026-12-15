# Local cap entropy under a polyhedral support approximation

This deterministic lemma is used in the variance fast-power argument. It only uses finitely many support vectors in a prescribed neighborhood of normals. In particular, no bound on the conditioning of any basis built from them is needed.

Let $K$ be a convex body in $\mathbb R^d$, $h$ its support function extended positively homogeneously to $\mathbb R^d$. Write
$$
                   C_K(u,H)=\{x\in K:u\cdot x\ge h(u)-H\}.
$$
Use unit normals $u$ and heights $H>0$. A **core** of a cap means the concentric half of a John ellipsoid of the cap; its volume is at least a dimensional constant times the cap volume.

**Lemma.** Fix $v\in S^{d-1}$, $0<\epsilon\le1/8$, $a>0$. Suppose that on the spherical ball $|u-v|\le8\epsilon$ the support function differs from
$$
                         g(u)=\max_{p\in\mathcal P} u\cdot p
$$
by at most $D a$, with $D\ge0$ and $\mathcal P$ a nonempty finite list of $N$ vectors of diameter at most $R$. Consider caps $C_K(u,H)$ of one common volume with $|u-v|\le\epsilon$ and $a\le H\le 2a$, having pairwise disjoint cores. Their number is at most
$$
                  C_{d,D}\big[N(1+\log(2+R/a))\big]^{C_d}.
$$

**Proof.** Assign to each normal one maximizing vector $p$ for $g$. With $p$ fixed, divide the normals by the signs (including zero) of the affine forms
$$
       u\cdot(p-w)-2^b a,\qquad w\in\mathcal P,\quad
             b=0,\ldots,\lceil\log_2(2+R/a)\rceil .
$$
There are at most $C_d(1+L)^{C_d}$ sign patterns of $L$ affine forms in $\mathbb R^d$. Indeed for the strict signs, inserting a hyperplane splits at most as many regions as the arrangement induces on the new hyperplane, giving at most $\sum_{q=0}^d\binom Lq$ by induction. For zeros, choose up to $d$ independent defining equations for the common affine intersection of the vanishing forms at a point, and use the strict-sign bound on that intersection, dropping identically zero forms.

For two normals $u,u'$ in one class (same $p$ and signs), every $w\in\mathcal P$ satisfies
$$
              u'\cdot(p-w)\le 2 u\cdot(p-w)+a
$$
by the nonnegative dyadic bins. Consequently $g(2u-u')\le (2u-u')\cdot p+a$. The vector $2u-u'$ has length between $1$ and $1+2\epsilon$, and its unit direction is within $6\epsilon$ of $v$. Homogeneity transfers the support approximation there. Thus
$$
           h(u')+h(2u-u')-2h(u)\le (1+5D)a .
$$
For any $x\in C_K(u,H)$,
$$
       h(u')-u'\cdot x
          \le 2(h(u)-u\cdot x)+h(u')+h(2u-u')-2h(u)
          \le (5+5D)a .
$$
Fixing any $u'$ in the class, every cap in it therefore lies in the cap of height $(5+5D)a$ at $u'$. By homothety about a support point, its volume is at most $(5+5D)^d$ times the common volume. The disjoint cores give the stated bound, including the choice among $N$ maximizing vectors. $\square$

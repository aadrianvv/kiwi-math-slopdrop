# A mixed-degree interval for $n+2$ forms, with improved dimensional dependence

This addendum uses the interpolation argument of the [six-variable linear-interval proof](froberg-six-eight-linear-offset.md) and the leading-index extension in the [all-dimensions note](froberg-n-plus-two-linear-offset.md). It strengthens the equal-degree bound and permits unequal degrees.

**Theorem.** Work in characteristic zero with $n\ge6$ variables, and let
$$
      100\le d_0\le \cdots\le d_{n+1},\qquad D=\sum_{i=0}^{n+1} d_i.
$$
For an integer $T$ put $a_T=3T+n-D$ and $e(a)=\lceil((11n-10)a+2)/2\rceil$. Suppose
$$
      0\le a_T\le \frac{d_0-3}{11n-6},
      \qquad T-d_{n+1}+1\ge 2e(a_T).                     \tag{1}
$$
Through degree $T$ the quotient by $n+2$ general forms of degrees $d_i$ has the Hilbert function predicted by Fröberg. The same ranks can be attained with **all but the smallest-degree form** powers of linear forms.

In particular for common degree $d\ge100$ the conclusion holds through
$$
          \left\lfloor
          \frac{(n+2)(d-1)+2+(d-3)/(11n-6)}3
          \right\rfloor .
$$
Indeed, the second condition of (1) is then automatic if $a_T\ge0$, by $2e(a_T)\le d$ and $3(T-d)=(n-1)d-n+a_T$. If $a_T<0$ only the known power range is asserted.

## 1. Signed coefficients and powers with unequal exponents

Write $a=3t+n-D$, $s_i=t-d_i$, and
$$
          E_t=[z^t]\frac{\prod_i(1-z^{d_i})}{(1-z)^n}
$$
for $0\le t\le T$. Condition (1) implies $2T\le D-d_{n+1}-n$, since $T-d_{n+1}\ge a_T$. Therefore every subset of $n+1$ generators has the signed coefficients through degree $T$, both for generic powers and for general forms. In fact for the first $n$ members of the subset, take a complete intersection with socle degree $w=\sum(d_i-1)$ over those $n$ indices. Writing $d'$ for the remaining degree in the subset, $2t\le w+d'$ is exactly the range for injectivity of multiplication into degree $t$ from degree $t-d'$ by strong Lefschetz on the monomial specialization. This gives the general statement by openness. As in the preceding note, adjoining the missing generator now gives $E_t$ as a lower bound just by dimensions.

If $t<d_{n+1}$ we already have equality for all powers by the subset just proved. For the other degrees put $\mu_i=s_i+1$, so
$$
            \sum_i\mu_i=(n-1)t+a+2 .
$$
The dual space for all powers is the linear system of degree $t$ with multiplicities $\mu_i$ at the $n+2$ points. We use [Laface–Postinghel–Santana Sánchez, Thm. 2.1 and Rem. 1.5](https://arxiv.org/pdf/2205.04184#page=7), in the $n+2$-point specialization written in [Boij–Lundqvist, Thm. 2.1](https://arxiv.org/pdf/2608.22823#page=3). Here the projective dimension is $n-1$, the points are general on a rational normal curve, and the required nonredundancy is $\mu_i\ge a+2$ for every $i$. For $a<0$ this is immediate; for $a\ge0$ we have $\mu_i\ge 2e(a)$ by (1), since $a_T-a=3(T-t)$ and $2(e(a_T)-e(a))\ge T-t$. **Effectivity** is also needed; we verify it below.

In this formula the upper binomial argument minus $n-1$ is
$$
             t+r(a-t)-\sum_{i\in I}d_i .
$$
For $r=0$ we obtain exactly $E_t$: no subsets of size at least $n$ can contribute since $D-2d_{n+1}=t+n-a+2s_{n+1}>t$. The $r=1$ contribution is zero if $a<0$ and exactly $L=\binom{a+n-1}{n-1}$ otherwise, since $a<d_0$. Higher rows vanish as $2a<t$. Thus for $a<0$ agreement already holds; for $a\ge0$, with $B$ the quotient by all powers except $v_0^{d_0}$, the map
$$
                v_0^{d_0}:B_{s_0}\longrightarrow B_t
$$
has kernel of dimension $L$.

To check effectivity for $a\le-2$, take $t$ hyperplanes, each through $n-1$ marked points, with the required incidences. This is possible since $\mu_i\le t$ and the total is at most $(n-1)t$: fill any slack with extra incidences without exceeding $t$ per point, concatenate stubs by label, and distribute cyclically. For $a=-1$, at most two $d_i$ can equal $t$, since three such would imply $D\ge3t+(n-1)d_0>3t+n+1$. Choose $n-3$ labels with $\mu_i\ge2$ and let $Q(w)$ be the product of their linear factors in a finite curve parameter. The determinant of the symmetric two-by-two matrix with entries restricting to $w^{i+j}Q(w)$, $0\le i,j\le1$, is a nonzero quadric, since its three defining linear forms are independent. This gives multiplicity at least two at the chosen labels and one at the other five. Subtract these requirements: the remainder has total $(n-1)(t-2)$ and individual counts at most $t-2$, and the same hyperplane construction applies. The $a\ge0$ proof follows next.

## 2. Cokernel family and kernel jets

Use $v_0=X_0$, the same moving-curve chart $L_u$ and nodes $\tau_i$ as in §2 of the all-dimensions note. Set
$$
     b=11a,\qquad e=e(a),\qquad M=s_0+1-3e,\qquad N=d_0-1-b .
$$
We have $e\ge28a+1>b$ and
$$
      2e+4a\le(11n-6)a+3\le d_0.
$$
Thus $N\ge e$. In addition $3(t-d_{n-1})\ge(n-1)d_0-n+a$ since $D\ge3d_{n-1}+(n-1)d_0$. This gives $t-d_{n-1}\ge3e$ for $n\ge6,d_0\ge100$ (use $(n-1)d_0-n\ge 9d_0/2$), in particular $M\ge1$.

Choose $J$ of size $n-6$ among the nonzero labels excluding the two largest degrees. Use the same shifted three-by-three Hankel determinant $\Delta_\tau$ with entries restricting to
$$
      w^{i+j+1}\prod_{q\in J}(1-\tau_q w),\qquad 0\le i,j\le2 .
$$
Its multiplicities are at least three at label zero and at $J$, at least two at the other seven labels. Its limit is the nonzero $\Delta'$ of the six-variable proof. For a product of $M+N=t-3e-b$ hyperplanes prescribe $N$ omissions of zero and the following omission caps at $i\ne0$:
$$
         \begin{cases}
           d_i-1-b & i\in J,\\
           d_i-1-b-e & i\notin J.
         \end{cases}
$$
They lie between zero and $M+N$ by $\mu_i\ge3e$ at $J$ and $\mu_i\ge2e$ elsewhere, together with $N\ge e$. Their sum minus the required $3M+2N$ is exactly $2e-a-2-(n-1)b\ge0$. Use cyclic stub distribution as before. Normalize the resulting product $B_\tau$ to tend to $Y_0^NY_1^M$. Thus
$$
       \Lambda_\tau(Z)=B_\tau\Delta_\tau^e Z
$$
for arbitrary degree-$b$ forms $Z$ gives witnesses of degree $t$ with all multiplicities $\mu_i$; this also proves the required effectivity.

For the candidate kernel elements replace the residue by
$$
       R(u)=[w^{s_0-a}]\ \prod_{i=1}^{n+1}(1-w\tau_i p_i)^{-\mu_i} L_u(w)^t.
$$
Indeed $(s_0-a+1)+\sum_{i\ne0}\mu_i=(n-1)t+2$. At each other point the residue now leaves $d_i$ undifferentiated factors, and the zero residue is divisible by $L_u(0)^{d_0+a}$. Therefore
$$
          X_0^{-d_0}[u^\alpha]R(u),\qquad |\alpha|\le a,
$$
give the desired candidates. In the collision only $t,d_0,s_0$ matter; the old formulas use these in place of $t,d,s$.

## 3. A simplex of leading indices instead of a box

In §3 of the all-dimensions argument let the least jet tuple under consideration be $(c_{n-1},\dots,c_4)$, with $C_0=\sum c_j\le a$. Replace the box of $p_j$ by
$$
             p_j=c_j+u_j,\qquad u_j\in\mathbb N,\qquad
             \sum_{j=4}^{n-1}u_j\le a.
$$
Here these are just integer indices, unrelated to the earlier chart variables. This choice is allowed to depend on the tested jet combination, since the rank test uses the entire space of degree-$b$ forms. Then $P=\sum p_j\le2a$. For the unchanged choices of $\ell,r,\rho$ one has $f=P+\ell-\rho\le11a=b$. In the lexicographic descent proving (A), only $p_j\ge c_j$ is needed for nonvanishing. The tuple (A) is still distinct for every choice of indices. For all layers used in interpolation,
$$
     1+f\le e\le O=2e+h'+P-C_0\le2e+4a\le d_0 .
$$
The remaining bounds $6a+1\le\sigma\le11a+1\le n_{\rm out}$ and $0\le v\le3a\le g$ use only $e\ge28a+1$. Thus the interpolation and degree lemma of §§4–6 of the six-variable proof apply without alteration. The number of independent images is at least
$$
           \binom{a+n-4}{n-4}(a+1)^3
             \ \ge\ \binom{a+n-1}{n-1},
$$
since each of the three successive binomial ratios is at most $a+1$. The argument of §4 of the all-dimensions note now transfers the bounds to general points. Incidence and a first-order perturbation of $v_0^{d_0}$ give an injection, hence equality in the desired degree. Intersect the finitely many nonempty open rank conditions and apply the same truncation observation to finish.

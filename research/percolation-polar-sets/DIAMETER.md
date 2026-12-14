# The diameter prefactor from conformal-radius tests

Research companion to [ONE-ARM](ONE-ARM.md). This treats the **literal diameter** in the first example of [Schramm, ICM 2006, Problem 3.1, p.531](https://www.mathunion.org/fileadmin/ICM/Proceedings/ICM2006.1/ICM2006.1.ocr.pdf#page=541). It does not treat the pivotal example.

Let $K$ consist of the sites in the critical white cluster of zero on the triangular lattice, taking $K=\{0\}$ when zero is black. Put $D=\operatorname{diam} K$ in Euclidean distance, $a=5/48$. Then
$$
  \mathbb P(D>r)=c_{\rm diam} r^{-a}
         \left(1+O\left(\left(\frac{\log\log r}{\log r}\right)^2\right)\right)
                   \quad (r\longrightarrow\infty),                 \tag{1}
$$
where $c_{\rm diam}>0$. It equals $c_*$ of ONE-ARM times a limit of explicit finite combinations of conformal radii below. The same result for a cluster of either color has double the constant. Replacing the center set by the union of tiles costs a bounded change in $r$, immaterial here.

**Proof.** Fix an even $n\ge4$ and take evenly spaced unit vectors $v_1,\ldots,v_n$, indexed cyclically. Write $X_i=\max_{z\in K} v_i\cdot z$. Almost surely $K$ is finite, and all $X_i\ge0$. Then
$$
        \cos(\pi/n)D\le W:=\max_i(X_i+X_{i+n/2})\le D.             \tag{2}
$$
For the lower bound project a diameter onto the nearest net direction.

For $J\ge2$ an integer and $t_i\in[1/J,1]$, put
$$
    P(t)=\{z:v_i\cdot z<t_i,\quad 1\le i\le n\},\qquad
    g(t)=\operatorname{crad}_0(P(t))^{-a}.
$$
Uniformly in the net and thresholds, for $r/J$ sufficiently large,
$$
   r^a\mathbb P(\exists i:X_i>rt_i)
                  =c_* g(t)+O(J^{a+\eta} r^{-\eta}),              \tag{3}
$$
where $0<\eta\le1$ is from ONE-ARM, decreased if necessary. Indeed keep the component of zero among centers satisfying every $v_i\cdot z\le rt_i$, and form the domain from their tiles. There are no holes: every violating center can move to infinity increasing the violated projection, and any other discarded component touches violating centers. The analogous enlarged domain uses $rt_i+2$ in every constraint. The probability in (3) is at most the boundary-arm probability in the first domain and at least that in the enlarged one: a boundary site of the latter has a violating neighbor for the enlarged constraints, so itself violates an original constraint. Both domains lie between $(1-CJ/r)rP(t)$ and $(1+CJ/r)rP(t)$, for an absolute $C$. For the inner inclusion follow a segment from zero in the contracted polygon by the tiles meeting it: their centers satisfy all constraints by the margin. The outer inclusion follows by bounded tile diameter. Thus the radii are $r\operatorname{crad}_0(P(t))(1+O(J/r))$ by monotonicity. Since $\operatorname{crad}_0(P(t))\ge 1/J$, ONE-ARM proves (3).

Define $B_r$ to occur if some $X_i/r>1$, or if the vector belongs to $[0,1]^n$ and the following test succeeds. Partition each coordinate into $[0,1/J],(1/J,2/J],\ldots,((J-1)/J,1]$, replace the coordinate by the left endpoint of its interval, and require that the maximum sum over opposite pairs of replaced coordinates exceed one. By (2),
$$
        \{D>b r\}\subseteq B_r\subseteq\{D>r\},
             \qquad b=(1+2/J)/\cos(\pi/n).
$$
By (3) and finite differences,
$$
   r^a\mathbb P(B_r)=k_{n,J}
           + O\big((2J)^n J^{a+\eta}r^{-\eta}\big).                 \tag{4}
$$
In fact start with $c_* g(1,\ldots,1)$, then for each successful grid cell take the rectangular inclusion-exclusion difference of $-c_* g(t)$ over its upper and positive lower endpoints, omitting subtraction for coordinates in the first interval. This gives $k_{n,J}$: the constant part of the cumulative probability cancels in every successful cell, since at least one positive lower endpoint occurs. No estimate at threshold zero was used.

The lower and upper limits $l,L$ of $r^a\mathbb P(D>r)$ are positive and finite by ONE-ARM and the radius sandwich. By (4),
$$
                    b^{-a}L\le k_{n,J}\le l .
$$
Taking $J=n^2$ and then $n\to\infty$ yields $l=L=c_{\rm diam}$ and $k_{n,n^2}=c_{\rm diam}(1+O(n^{-2}))$. Finally use (4) for $B_r$ and $B_{r/b}$ with the same even $n$ of order $c\log r/\log\log r$, for sufficiently small $c>0$. The errors are $O(r^{-\eta/2})$ and $b=1+O(n^{-2})$. This proves (1).

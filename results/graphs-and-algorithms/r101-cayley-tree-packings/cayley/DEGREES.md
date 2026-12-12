# A joint degree limit for the uniform packing

This is an optional consequence of the [positive-density expansion](../PROOF.md). Use its notation. If $p=2i/n$ tends to $p_0\in(0,1)$, the centered degrees $d_x/\sqrt n$ at any fixed number of distinct vertices converge jointly to independent normal variables of variance
$$
v(p_0)=p_0(1-p_0)/(2-p_0).
$$

We give details since they also explain the four-edge row of the coefficient table without computation. For $|F|=2K$, let $g(F)$ be the coefficient of $n^{-K}$ in $\mu_F$. Write $A(F)$ for the number of pairings of its edges in which each paired pair has a common endpoint. Then
$$
g(F)=c^K A(F),\qquad c=-p q^2/(2-p).
$$
Indeed $C_F$ has no contribution at this order, so $\nu_F$ has the same coefficient. Fix $e\in F$. For $C_{F-e}$ only $r+j=1$ contributes by (3), giving $2\sum_{f\ne e}g(F-e-f)$ from the constant inverse term. In the starred sum $r+j=2$ is required. With two marked edges $e,f$ the constant inverse gives the incidence Gram determinant $4-\mathbf1_{f\sim e}$, with adjacency meaning a common endpoint. Both availability factors must contribute $q$, since adding any edge to $F-e-f$ would force an extra power by the vanishing bound. Hence after multiplication by $qi$ these terms contribute
$$
\frac{pq}2\sum_{f\ne e}(4-\mathbf1_{f\sim e})g(F-e-f).
$$
With one marked edge the numerator is $b_e^tB b_e=4Z_e+\sum_{f\sim e}Z_f$, taking the sum over all edges other than $e$ adjacent to it. A fresh vertex gives the replacement terms in (4). An old label can contribute only if the step edge $f$ coincides with an edge of $F-e$ and the square reduces to $u=pq$, since at least one edge must be lost from $F-e$. This contributes $(pu/2)\sum_{f\sim e, f\in F} g(F-e-f)$. Combining terms gives
$$
g(F)=\frac p2\sum_{x\in e}g(F-e+S_1(x))
-\frac{p q^2}2\sum_{f\sim e, f\in F}g(F-e-f).
$$
Each admissible pairing contributes to the replacement at exactly one endpoint. The asserted formula therefore solves the recurrence, and uniqueness follows by the row sum bound $p<1$ and induction from $g(\varnothing)=1$.

For a fixed joint moment of $m$ degree factors, expand the centered degree sums. Group terms by coincidences of neighbor labels, fixing all degree centers. Suppose $h$ factors use a neighbor among those centers. Of the distinct external labels, let $s$ occur once and $t$ occur at least twice. There are $O(n^{s+t})$ choices. After reducing repeated edges at least $s$ single edges remain, so by §2 the total after normalization is
$$
O(n^{s+t-\lceil s/2\rceil-m/2}),\qquad m\ge h+s+2t.
$$
Only $h=0$, $s$ even and all repeated external labels occurring exactly twice can survive. Each double occurrence must use the same degree center and reduce to the constant $u$, since any additional edge beyond $s$ forces one more inverse power. The remaining singletons are paired by $g$ and can pair only within a center, since their external labels are distinct. Each pairing of the original factors within centers can therefore be realized by designating each pair either a double label (weight $u$) or two distinct singleton labels (weight $c$). For each designation the number of injective label choices divided by $n^{s+t}$ tends to one. The total weight per pair is $u+c=v$. These are exactly the Gaussian joint moments, giving the result by moment determinacy.

# Real stability for layered posets with overlapping matching gaps

**Proposed extension of [Wave 7.7](../../partials/wave-7-7-graded-poset-matching-gaps-real-roots/PROOF.md).** This removes the global matching hypothesis and proves a multivariate stability result. The general graded-poset real-rootedness question in [Liu–Xin–Zhang, Open Problem 1.3](https://arxiv.org/abs/2412.07164) remains open here.

Let $L_1,\ldots,L_h$ be antichains of sizes $n_i$, with $h\ge2$, endpoints of size at least two and internal levels of size at least three. Between $L_i$ and $L_{i+1}$ impose all increasing comparisons except a matching $M_i$. Levels at distance at least two are fully comparable in level order. **A vertex can occur in both neighboring matchings.** This is a graded poset since any pair at distance two has an intermediate neighbor, and each point has a neighbor in each adjacent level.

**Theorem.** The Ehrhart $h^*$-polynomial of its order polytope has only real negative zeros. This remains true for the descent enumerator with a factor $\rho_e\in[0,1]$ for each inverted omitted pair $e$. In fact its normalized refinement with a distinct variable per level, defined below, is real stable.

## 1. The refinement

Write $A_m(z)=\sum_{\pi\in S_m} z^{\operatorname{des}(\pi)}$. For $m\ge1$ put
$$
 x=1/w-w,\qquad z=-w^2,\qquad P_m(x)=A_m(z)/w^{m-1}.
$$
By the Eulerian recurrence these are monic polynomials with $P_1=1$ and
$$
 P_{m+1}=\big((m+1)xP_m-(x^2+4)P_m'\big)/2. \tag{1}
$$
Call $S\subseteq\bigcup M_i$ admissible if it is itself a matching and contains at most one pair at each boundary. Let $d_i(S)$ count its ends in $L_i$. The refinement is
$$
 F(x_1,\ldots,x_h)=
 \sum_{S\text{ admissible}}\prod_{e\in S}(-\rho_e)
 \prod_i P_{n_i-d_i(S)}(x_i). \tag{2}
$$

To see the connection, label by increasing rank. Two inversions at the same boundary would violate the other comparabilities of the two pairs. An inverted pair is consecutive because every other point of its lower level precedes its upper endpoint and every other point of its upper level follows its lower endpoint. Inversions on adjacent boundaries cannot share a vertex since distance-two levels are comparable. Conversely, for any admissible $S$, arrange each level with its endpoint from the preceding boundary first and its endpoint for the next boundary last, when present. Permute the other elements freely, concatenate and swap the prescribed pairs. This produces exactly those inversions, and the descents are the swaps and the descents within the free words. Thus the weighted descent enumerator equals $w^{\sum n_i-h}F(x,\ldots,x)$. At all weights one it is the required $h^*$ by Stanley's descent formula.

## 2. A quantitative Eulerian inequality

For $m\ge2$ write $g_m=P_m/P_{m-1}$. Strict interlacing follows directly from (1) by evaluating at consecutive roots and using the monic signs at infinity. Therefore
$$
 g_m(x)=x-\sum_r\frac{\beta_r}{x-r},\qquad \beta_r>0,
$$
where poles are real and residues are paired equally at $r,-r$ by parity. In particular $g_m$ has positive imaginary part on the upper half-plane and positive derivative on the real axis away from poles.

For $m\ge3$ let $g=g_{m-1}$ and $c=g^2-g_m g$, defined by continuity where $g=0$. We need the following strengthened real-axis bound, at every real point where $g$ is finite:
$$
 c\ge m-1. \tag{3}
$$
Indeed, the recurrence gives $2c=(x^2+4)g'-xg$. The linear part of $g$ contributes 4 to $2c$. Each pole term contributes $\beta_r(2x^2-xr+4)/(x-r)^2$. For a pair of opposite poles the average of the two factors multiplying the equal $\beta_r$ is
$$
 \frac{2x^4+4x^2+4r^2}{(x^2-r^2)^2}\ge \frac4{4+r^2}.
$$
Cross multiplication leaves a sum of nonnegative terms. At $r=0$ the individual factor is $2+4/x^2\ge1$. Consequently
$$
 2c\ge4\left(1+\sum_r\frac{\beta_r}{4+r^2}\right)
 =4\frac{g(2\mathrm i)}{2\mathrm i}=2(m-1),
$$
where the last equality follows from (1).

## 3. A real inequality for a vector of ratios

For a real list $a_1,\ldots,a_m$ let $P$ be the sum of its positive parts and $N$ the sum of its negative parts in absolute value. Assume $PN\le1$. For real $g$ and $c\ge m-1$ with $m\ge3$, set
$$
 a=P-N,\quad d=a-g,\quad E=c+gd,\qquad r_j=(d-a_j)/E.
$$
Whenever $E\ne0$, the product of the positive and negative sums of the new list $r$ is also at most one.

To prove this, simultaneous sign reversal allows $g\ge0$. There is nothing to show if all numerators have the same weak sign. Otherwise let $B_+,B_-$ be the positive and absolute negative sums of the numerators.

If $d\ge0$, at most $m-1$ terms are positive and some $a_j>d$, so
$$
 B_+\le(m-1)d+N,\qquad B_-\le P-d=g+N.
$$
Their product is at most $(m-1)(gd+PN)\le(c+gd)^2$.

If $d=-t<0$, then
$$
 B_+\le N-t=s,\qquad B_-\le P+(m-1)t.
$$
Here $0<s\le P$ since $g=P-s\ge0$. With $u=s/P$ and $z=Pt$, we have $Ps+z=PN\le1$. Thus
$$
 B_+B_-\le1-z+(m-1)uz,\qquad E\ge m-2+(1-z+uz).
$$
Squaring the last bound suffices since $2(m-2)\ge m-1$. This proves the inequality.

## 4. Propagation and stability

Restrict each variable to $x_i=b_i+v_i y$ with real $b_i$ and $v_i>0$. We show nonvanishing for $\operatorname{Im}y>0$. It suffices first to use generic offsets $b_i$ as specified below.

Write $F_i$ for (2) through level $i$. For a vertex $j$ of the last level in this prefix, let $G_{i,j}$ be the same sum with $j$ reserved for a future pair. This forbids an incoming pair at $j$ and reduces its level's Eulerian index by one. Through every level before the last we maintain that

* $F_i$ has no upper half-plane zero,
* each $G_{i,j}/F_i$ is a sum of fractions $\gamma/(y-r)$ with $r$ real and $\gamma>0$,
* for real $y$ away from poles, the product of the positive and absolute negative sums of this list is at most one.

These hold initially because all ratios are $1/g_{n_1}(x_1)$. Now take an internal level of size $m$. Let $a_j$ be zero for no incoming match at $j$, and otherwise the previous ratio at its matched neighbor multiplied by the corresponding $\rho_e$. With $a=\sum_j a_j$, the preceding sign bound still holds for the $a_j$, as this is deletion, scaling by numbers in $[0,1]$, and insertion of zeros. The recurrence from (2) is
$$
 F_i=F_{i-1}P_{m-1}(x_i)(g_m(x_i)-a),\qquad
 \frac{G_{i,j}}{F_i}=\frac{1-(a-a_j)/g}{g_m(x_i)-a}
 =\frac{d-a_j}{c+gd}, \tag{4}
$$
where $g=g_{m-1}(x_i)$ and $c,d$ are defined as above. The first formula gives nonvanishing since $g_m-a$ has positive imaginary part in the upper half-plane. Section 3 gives the new real sign bound, extending across removable singularities by continuity.

For the partial fractions put $D=g_m(x_i)-a$. This function has only simple real zeros with $D'>0$ there, by its partial fractions. Choose $b_i$ so that no pole of any incoming ratio coincides with a zero or pole of $g$. This excludes only finitely many offsets once earlier levels are fixed. At poles of the $a_j$ the pole of $D$ cancels any numerator pole in (4), since residues of the $a_j$ have the same sign. At a zero of $g$, strict interlacing gives a simple pole of $g_m$, again canceling any numerator pole. At a pole of $g$ the reciprocal $1/g$ is regular. Hence the only possible poles of the new ratios are simple zeros of $D$.

At such a zero with $g$ finite, we have $g\ne0$ and $a=g-c/g$. The numerator in the middle expression of (4) is $(c+ga_j)/g^2$, which is strictly positive. Indeed we may reverse signs so $g>0$. If $N\ge c/g$, then $P=N+g-c/g\ge g$ and $PN\ge c>1$, impossible. At a pole of $g$ the numerator is simply one. Thus all residues are positive. The ratios tend to zero at infinity, completing the induction. At the final level only the first formula in (4) is needed, valid also for $m=2$.

For arbitrary offsets take limits. The univariate polynomial in $y$ has fixed degree and nonzero leading coefficient from the empty matching, so real-rootedness persists. Every point with all coordinates in the upper half-plane occurs at $y=\mathrm i$ for some such offsets and positive slopes. This proves real stability of (2).

Finally, if $\operatorname{Im}z>0$, choose $w=\sqrt{-z}$ with positive real and negative imaginary parts. Then $1/w-w$ is in the upper half-plane. The descent enumerator cannot vanish there in the $z$ variable by the diagonal specialization established in §1. Its coefficients are real and nonnegative with constant term one, proving the theorem.

[Supplementary check](check_matching.py) uses Python and SymPy to verify (3) for $3\le m\le19$, test the sign inequality on 18,721 rational inputs and compare the weighted formula with direct linear-extension enumeration in 42 examples.

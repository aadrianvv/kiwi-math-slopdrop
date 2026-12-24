# Equivariant link restriction for quasi-simplicial central polytopes

This is a candidate lemma for the rank-two argument. It gives a direct graded inequality, not yet the full arithmetic comparison.

Let $P=-P$ be a $d$-polytope in $\mathbb R^d$, $d\ge3$, whose proper faces of dimension at most $d-2$ are simplices. Denote by $\mathcal F$ the nonsimplex facets. All facets are simplicial polytopes in their own right. Count nonempty faces including the polytope by $s$. Let $h_F(t)$ denote the ordinary simplicial $h$-polynomial of $F$, and $g_i(F)=h_i(F)-h_{i-1}(F)$ for $0\le i\le m=\lfloor(d-1)/2\rfloor$ ($h_{-1}=0$); set $g_i=0$ at higher indices. Write $g_F(t)=\sum_i g_i(F)t^i$.

For each $F$ use real variables $x_v$ on its vertices, and define
\[
 D_F=\mathbb R[\partial F]/(\,\sum_{v\in F}v x_v\,).
\]
Here $\mathbb R[\partial F]$ is the Stanley–Reisner ring (nonfaces vanish), and all components of the vector relation are imposed. For $1\le i\le m$, let $R_i$ be the rank of the following **simultaneous** map:
\[
 \Phi_i:\ \mathbb R[x_v:v\in V(P)]_i^{-}
 \ \longrightarrow\ \bigoplus_{F\in\mathcal F}(D_F)_i.
\]
The domain consists of degree-$i$ polynomials which change sign under $x_v\leftrightarrow x_{-v}$; the component at $F$ sets all variables not in $F$ to zero then takes the quotient. The parity in this definition is negative for **every** $i$.

**Lemma.** There is a palindromic polynomial $H(t)$ of degree $d$ such that
\[
 \begin{split}
 s(P)&=H(2)-\sum_{F\in\mathcal F}(g_F(2)-1),\\
 \Delta_i&=[t^i] (H(t)-(1+t)^d)\ \ge 2R_i\qquad(1\le i\le m),\\
 \Delta_i&\ge0\quad\text{for all }i,\quad
 \Delta_1=f_0(P)-2d,\quad \dim (D_F)_i=g_i(F)\ \ (0\le i\le m).
 \end{split}
\]
The proof does not need an explicit ring structure on generalized intersection cohomology.

## Stellar subdivision and trace

For each $F\in\mathcal F$ choose $c_F\in\operatorname{relint}F$ antipodally, and stack a point $w_F=t_F c_F$, $t_F>1$, just beyond $F$. The resulting centrally symmetric simplicial polytope $P'$ has boundary given by replacing each such $F$ by the cone $w_F*\partial F$. To justify simultaneous stacking, add each opposite pair successively with equal factors chosen sufficiently close to one. At each stage the relative interior of the old unaltered facet satisfies all other current facet inequalities strictly. A new point sees just its own facet; in the pair the second point still lies strictly inside every new facet halfspace coming from the first, since these converge to the first apex’s original facet plane, opposite the second apex’s facet. Thus there is no face containing two new vertices.

Write $h'(t)$ for the ordinary $h$-polynomial of $P'$, and
\[
                 H(t)=h'(t)-\sum_F(h_F(t)-g_F(t)).
\]
By Dehn–Sommerville $h_F-g_F=\sum_{j=0}^m g_j(F)(t^{j+1}+\cdots+t^{d-1-j})$, empty intervals giving zero, so each correction is palindromic in degree $d$. The new faces containing $w_F$ correspond to all proper faces of $F$ including the empty face, while the old facet disappears; hence $s(P')-s(P)=\sum_F(s(F)-1)$. For simplicial polytopes the face number is the ordinary $h$ at 2. This proves the first formula, and $h'_1=f_0(P')-d$ proves the value of $\Delta_1$.

Take the Artinian reduction
\[
 \mathcal A=\mathbb R[\partial P']/(\,\sum_{v\in V(P')}v x_v\,).
\]
The parameter system is regular since the boundary is Cohen–Macaulay and facet positions are linearly independent; thus $\dim\mathcal A_i=h'_i$. The generating function of traces of the antipodal permutation on the Stanley–Reisner ring is 1: a surviving nonconstant monomial cannot be fixed since no proper face contains both $v,-v$. Each regular parameter is anti-invariant, so the trace series after quotienting by all $d$ parameters is $(1+t)^d$, by the multiplication exact sequences. In particular
\[
                        2\dim\mathcal A_i^-=h'_i-\binom di.      \tag{1}
\]

## Link restriction and the entire apex contribution

For each $F$ put
\[
 B_F=\mathbb R[\partial F]/(\,\sum_{v\in F}(v-c_F)x_v\,),\qquad
 L_F=\sum_{v\in F} x_v .
\]
The translated facet is a simplicial $(d-1)$-polytope centered at an interior point in its own affine hull. Hence $\dim(B_F)_i=h_i(F)$. Multiplication by $L_F$ is injective from degree $i-1$ to $i$ for $1\le i\le\lfloor d/2\rfloor$. This is the natural-embedding Lefschetz theorem for simplicial polytopes, in the dual formulation of [Novik–Zheng, Theorem 3.1 and the preceding discussion](https://arxiv.org/pdf/2208.06693#page=9), valid over the reals. Since a functional taking value one on $F$ takes value one on $c_F$, one has $D_F=B_F/(L_F)$ and the asserted dimensions follow (the quotient is zero also at $i=d/2$ when $d$ is even).

There is a simultaneous equivariant graded map $\Psi:\mathcal A\to\bigoplus_F B_F$ whose $F$-component sends
\[
     x_v\longmapsto x_v\ (v\in F),\qquad
     x_{w_F}\longmapsto -t_F^{-1}L_F,\qquad
     x_v\longmapsto0\ \text{otherwise}.
\]
Indeed the old vector relation becomes exactly $\sum_{v\in F}(v-c_F)x_v=0$, and every surviving candidate nonface supported in $\{w_F\}\cup V(F)$ contains a nonface of $\partial F$, since the cone over this boundary is present. Equivariance uses the antipodal choices and exchanges each pair of target summands.

In degree $1\le i\le\lfloor d/2\rfloor$ the ideal generated by apex variables maps **onto**
\[
                    \bigoplus_F L_F(B_F)_{i-1}.
\]
For a chosen summand simply multiply a representative by its own apex variable and by $-t_F$; all other components vanish. These summands are interchanged in pairs, and have dimensions $h_{i-1}(F)=h_i(F)-g_i(F)$. Consequently their negative part has dimension $\tfrac12\sum_F(h_i(F)-g_i(F))$. In the quotient by this direct sum, the image of $\mathcal A_i^-$ is precisely the simultaneous image of $\Phi_i$ (zero at the extra even middle degree): apex variables disappear, and any anti-invariant class has an anti-invariant polynomial lift by averaging with its antipodal negative. Therefore
\[
   \dim\mathcal A_i^-\ \ge\ \tfrac12\sum_F(h_i(F)-g_i(F))+R_i,
\]
taking $R_i=0$ at the extra middle index. This is a rank calculation in an explicit target; disjointness of stars in the source is neither assumed nor needed. Combining with (1), then using palindromicity, proves the lemma.

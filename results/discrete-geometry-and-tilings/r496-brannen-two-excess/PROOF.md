# Brannen's zonoid bound and Saroglou's second-projection inclusion with two excess generators

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../../review/reports/r496.md). This is not peer review or formal verification.



## 1. Statements and scope

For a convex body $Z\subset\mathbb R^n$ write $|Z|$ for volume, and let the projection body $\Pi Z$ have support function $h_{\Pi Z}(u)=|\operatorname{proj}_{u^\perp}Z|_{n-1}$ for unit $u$. Consider an origin-symmetric $n$-dimensional zonotope $Z$, a Minkowski sum of centered segments, with **at most $n+2$ generators**, $n\ge2$.

**Theorem.** One has
$$
 |\Pi Z|\le 2^n |Z|^{n-1}, \qquad
 \Pi^2 Z\subseteq 2^n |Z|^{n-2} Z .
 \tag{1}
$$
Equality of bodies in the inclusion holds exactly for Weil bodies, that is, invertible linear images of products of centrally symmetric polygons and segments. This is not a characterization of contact in a single direction.

For volume equality, pad the generating list to $N=n+2$ by zeros, and let $A$ be the $n\times N$ matrix of segment vectors (endpoints $\pm a_i/2$). Choose the two rows of $B$ to be a basis of $\ker A$. Among the nonzero columns of $B$, group parallel vectors in the same class, including antiparallel vectors. **Volume is strictly below the bound if and only if** six columns can be selected whose parallel class sizes within the selection are one of
$$
 1+1+1+1+1+1,\qquad 2+1+1+1+1,\qquad
 2+2+1+1,\qquad 2+2+2 .
 \tag{2}
$$
Only nonzero columns are used in this test. The grouping is independent of basis. Thus strictness holds in general position for $n\ge4$ at $n+2$ generators, whereas the volume bound is always attained with at most $n+1$.

**Prior work.** These are the zonoid upper-bound problem attributed to Brannen and [Saroglou's Conjecture 1.3](https://arxiv.org/pdf/1409.4347#page=4), restricted to two excess generators. See also Saroglou's Theorem A and Theorem 1.2 for dimension three, and [Henk (2025)](https://doi.org/10.1007/s10473-025-0107-9) for the volume identity with $n+1$ generators. We do not claim these earlier cases as new, nor the stronger volume equality characterization by Weil bodies alone, which is false. For a different family of projection inequalities controlled by small Gale rank, see [Fradelizi–Hubard–Manui–Ndiaye–Wang–Zvavitch, Theorems 2–3](https://arxiv.org/abs/2608.12681). Their directional projection inequalities do not assert either inequality in (1). The normalization is unpolarized. There is no assertion of (1) here for arbitrary generator count, for all zonoids, or for all centrally symmetric bodies.

## 2. The rank-two model

Scale the ordered row basis of $B$ so that its minors $p_{ij}=\det(b_i,b_j)$ are the signed complementary minors of $A$. This is possible since their exterior row products are proportional under Hodge duality. In particular
$$
 W=\sum_{i<j}|p_{ij}|=|Z|
$$
by the zonotope volume formula. Let $E=\ker B$, so $A^t$ maps $\mathbb R^n$ isomorphically to $E$. The signed volume bracket $[x_1,\ldots,x_n]_B$ on $E$ is, up to a fixed orientation, the determinant of the rows of $(x_1,\ldots,x_n)$ outside any pair $i,j$ with $p_{ij}\ne0$, divided by $p_{ij}$ with the complementary sign. Indeed for $x_k=A^t y_k$ this gives $\det(y_1,\ldots,y_n)$. This definition works for every rank-two $B$, and we may use either orientation.

For each triple of labels put
$$
 c_{ijk}=p_{jk}e_i-p_{ik}e_j+p_{ij}e_k\in E.
$$
Use increasing order for subsets. For $T$ a triple let $u_T$ be, up to sign, the normal vector obtained by the exterior cross product of the $n-1$ columns of $A$ complementary to $T$; its length is their parallelotope volume. Then $A^t u_T=\pm c_T$ by cofactor expansion. The projection of $Z$ onto a hyperplane is itself a zonotope. Applying its volume formula gives
$$
 \Pi Z=\sum_T[-u_T,u_T] .
$$
Consequently set
$$
 \Omega(B)=\sum_{|\mathcal T|=n}|[c_T:T\in\mathcal T]_B|,\qquad
 L_I(B)=\sum_{|\mathcal T|=n-1}|[c_I,c_T:T\in\mathcal T]_B|
$$
for a fixed triple $I$, using unordered sets of triples in the sums. One has
$$
 |\Pi Z|=2^n\Omega(B),\qquad
 h_{\Pi^2Z}(u_I)=2^{n-1}L_I(B),\qquad
 h_Z(u_I)=\tfrac12\|c_I\|_1.
$$
Each facet normal of $Z$ is parallel to some nonzero $u_I$ since the generating directions perpendicular to that normal span the facet direction space. Hence (1) follows from
$$
 \Omega(B)\le W^{n-1},\qquad
 L_I(B)\le W^{n-2}\sum_{\{i,j\}\subset I}|p_{ij}|.
 \tag{3}
$$
It is enough to prove these for rank-two matrices having no zero minors, by approximation. The bracket is continuous on any chart of rank two by using a fixed nonzero minor.

## 3. A deletion estimate

Write the columns as $w_i b_i$ with independent $w_i>0$, and use the unweighted $p_{ij}$ for the rest of this section unless otherwise indicated. Then
$$
 W(w)=\sum_{i<j}|p_{ij}|w_iw_j,\qquad
 c_T(w)=\Big(\prod_{i\in T}w_i\Big)\operatorname{diag}(w)^{-1}c_T .
$$
The absolute bracket of a family of $n$ triples therefore acquires the factor
$$
 \prod_i w_i^{d_i},\qquad d_i=\#\{T:i\in T\}-1 .
$$
Indeed the two rows omitted from the determinant supply their inverse weights through the denominator. With all minors nonzero, every label must occur in any nonzero bracket: otherwise all the vectors are in an $(n-1)$-dimensional coordinate section of $E$. Thus $\Omega,L_I$ become polynomials with nonnegative coefficients of total degree $3n-N=2(n-1)$. This remains true with zero minors by continuity on a rank-two chart: any term with a negative exponent vanishes identically. We use $\preceq$ for coefficientwise comparison.

Fix a label $v$ and let $B'$ be the remaining matrix, assumed of rank two. Variables of $B'$ retain their weights. Write
$$
 W(w)=W_0+w_v D_v,\quad W_0=W(B'),\quad D_v=\sum_{i\ne v}|p_{vi}|w_i.
$$
Use a prime to indicate a polynomial on $B'$, where the dimension is $n-1$. We claim, for $n\ge3$,
$$
 [w_v^0]\Omega =W_0\Omega',\qquad
 [w_v^1]\Omega \preceq (n-1)D_v\Omega',
 \tag{4}
$$
and for $v\notin I$,
$$
 [w_v^0] L_I =W_0 L_I',\qquad
 [w_v^1] L_I \preceq (n-2)D_v L_I'.
 \tag{5}
$$
For $I=\{v,i,j\}$ we will need only
$$
 [w_v^0]L_I=|p_{ij}|w_i w_j\Omega'.
 \tag{6}
$$

Call triples avoiding $v$ old. Their vectors are exactly the old vectors in the zero-$v$ subspace. In a determinant with just one new triple $vij$ the $v$-row expansion multiplies the old bracket by $\pm p_{ij}$ before weighting, on choosing the complementary minor within $B'$. This proves all the constant terms.

For two new triples fix a set $\mathcal S$ of $n-2$ old triples. Write the linear functional
$$
 y\longmapsto [y,c_T:T\in\mathcal S]_{B'}
$$
as $z\cdot y$ on $\ker B'$ and extend it linearly to the whole old coordinate space. Here and for the next calculation take the unweighted columns. Put
$$
 a_i=p_{vi},\qquad b_{ij}^*=a_j z_i-a_i z_j,\qquad
 h_{ijk}=p_{jk}z_i-p_{ik}z_j+p_{ij}z_k.
$$
Expanding along the $v$-row, the absolute bracket with new triples $vij,vkl$ and old set $\mathcal S$ equals
$$
 |p_{ij} b_{kl}^*-p_{kl} b_{ij}^*|.
$$
Indeed the signed combination of the two new vectors eliminating the $v$-coordinate belongs to $\ker B'$ there, so only the restriction of $z$ matters. We claim
$$
 \sum_{\{ij,kl\}} |p_{ij} b_{kl}^*-p_{kl} b_{ij}^*|
 \le \sum_i |a_i|\sum_{T\ {\rm old}}|h_T|,
 \tag{7}
$$
where the left sum runs over unordered pairs of distinct two-subsets of old labels.

For pairs $ij,ik$ the contribution is $|a_i h_{ijk}|$ by the Plücker relation. This exhausts the right terms where $i\in T$. For distinct $i,j,k,l$ set
$$
 (x_i,x_j,x_k,x_l)
 =(a_i h_{jkl},-a_j h_{ikl},a_k h_{ijl},-a_l h_{ijk}).
$$
They sum to zero since $a$ is in the row space of $B'$ and $h$ is the exterior product of its two rows and $z$. Again by expansion the pairing $ij|kl$ contributes $|x_i+x_j|$, and similarly for the two other pairings. Now
$$
 |x_i+x_j|+|x_i+x_k|+|x_i+x_l|\le |x_i|+|x_j|+|x_k|+|x_l|.
 \tag{8}
$$
This is an equality if there is at most one strictly positive or at most one strictly negative entry. Otherwise write the positives $P\ge Q>0$ and the negatives $-R\le-S<0$; the left side is $2\max(P,R)<2(P+Q)$. Summing over four-subsets proves (7).

Importantly, (7) compares **the same monomials** after weighting. On each three- or four-label comparison the new pair of triples has two occurrences of $v$ and a fixed multiset of old labels. Its exponent at $v$ is one. The right term with $a_i$ and $h_T$ has that same multiset, because it is $p_{vi}$ times the old bracket with triples $T,\mathcal S$ and $i$ together with $T$ supplies precisely the old labels of the new pair, including repetitions. Thus the inequalities hold coefficientwise. For $\Omega$, sum (7) over $\mathcal S$; a nonzero old determinant on the right is counted $n-1$ times according to its distinguished triple $T$. For $L_I$ with $I$ old, use only $\mathcal S$ containing $I$; $T\ne I$ in a nonzero term, leaving $n-2$ choices. This proves (4)–(5).

## 4. Coefficientwise induction

In dimension two $\Pi Z$ is twice a quarter-turn of $Z$; both parts of (3) are identities for every positive weight vector. Assume $n\ge3$ and initially that all minors are nonzero. In every monomial of degree $2(n-1)$ some exponent is at most one. For $\Omega$ use that label as $v$, and apply (4) and induction $\Omega'\preceq W_0^{n-2}$. The right sides are bounded by the respective coefficients at $w_v^0,w_v^1$ in $W^{n-1}$.

For $L_I$, if any label outside $I$ has exponent at most one, apply (5) the same way, keeping the factor $\sum_{\{i,j\}\subset I}|p_{ij}|w_iw_j$ unchanged. Otherwise all $n-1$ outside labels have exponent at least two; hence every exponent on $I$ is zero. Use (6) and $\Omega'\preceq W_0^{n-2}$, which gives exactly the required upper bound at $w_v^0$. This proves (3) coefficientwise, also with zero minors by continuity. At unit weights it gives (1).

## 5. Volume equality

The normalized ratio $|\Pi Z|/(2^n |Z|^{n-1})$ is invariant under invertible linear maps and multiplicative under Cartesian products. Indeed
$$
 \Pi(T Z)=|\det T| T^{-t}\Pi Z,\qquad
 \Pi(U\times V)=|V|\Pi U\times |U|\Pi V
 \tag{9}
$$
by the cross-product formula, with the projection body of a nondegenerate interval taken to be $[-1,1]$. Here $U,V$ are full-dimensional zonotopes in their respective factors. A zero Gale column means the corresponding generator occurs in no relation, so it splits off as an interval factor after a linear change of variables, and the remaining Gale matrix simply loses that column. Thus we may omit all zero columns. A remaining zonotope of dimension zero or one causes no issue: the original was then a parallelotope and no six-pattern occurs. For two or three remaining dimensions equality is automatic. In dimension three each monomial of degree four on five labels has exponent zero somewhere, so the first identity of (4) and the planar base suffice by approximation.

**Strict configurations.** First suppose there are six nonzero columns and their class sizes are among (2), so $n=4$. Label them $v,w,i,j,k,l$ so that $p_{ij},p_{kl}\ne0$, neither $v$ nor $w$ is parallel to any of $i,j,k,l$, and for $r_s=p_{vs}/p_{ws}$ we have
$$
 \operatorname{sgn}(r_i r_j)=\operatorname{sgn}(r_k r_l).
 \tag{10}
$$
For six classes, or five with one double, take adjacent singleton classes $v,w$ on the real projective line. All remaining ratios have the same sign since the remaining classes are in the same open arc between these points. Pair them avoiding parallels. For two doubles and two singletons use the singletons as $v,w$, pairing the doubles across classes. For three doubles use one double as $v,w$ and again pair across classes.

In (7) take $\mathcal S=\{wij,wkl\}$. These old vectors are independent by their exclusive nonzero coordinates. A functional annihilating them is given by
$$
 z_i=z_j=z_w=0,\qquad z_k=p_{wk},\qquad z_l=p_{wl}.
$$
It is nonzero on $\ker B'$ since $h_{ijk}=p_{ij}p_{wk}\ne0$. Thus it gives the desired bracket functional there up to a nonzero scalar. Directly
$$
 h_{ijl}=p_{ij}p_{wl},\qquad
 h_{ikl}=-p_{wi}p_{kl},\qquad
 h_{jkl}=-p_{wj}p_{kl}.
$$
In the four-label comparison all $x$'s are nonzero, and the sign of $x_i x_j$ is the same as that of $x_k x_l$ by (10). Their sum being zero, two are positive and two negative. Hence (8) is strict, giving strictness at a coefficient of (4) for exponent one, and therefore in the volume estimate. Whenever these six columns occur in a larger list, restore the others one at a time. Each step preserves strictness by the constant-term identity in (4): the prior nonzero deficit polynomial with nonnegative coefficients is multiplied there by $W_0$. All intermediate Gale matrices have rank two.

**No strict configuration.** Assume no six-pattern occurs, all columns nonzero and $n\ge4$. The possibilities are:
* two classes;
* three classes with at least one singleton;
* four classes with just one repeated class.

Indeed, five or more classes allow the first or second pattern in (2), four with two repeated classes allow the third, and three repeated classes allow the fourth. We prove equality by induction on $n$. In any monomial of the relevant degree choose $v$ with exponent zero or one, retaining rank two after deletion. There is at most one excluded label whose deletion destroys rank, and the other $n+1$ exponents cannot all be at least two. The induction hypothesis applies after deletion, so by (4) it suffices to show (8) is always equality in this step.

Suppose it is strict for a quartet and a choice of $\mathcal S$. All four $x$'s are nonzero, hence no quartet label is in the class of $v$, and no three quartet labels are parallel (otherwise a complementary $h$ vanishes). Also the $n-2$ vectors of $\mathcal S$ must be independent. The space of vectors $z$ on the $N-1$ old labels satisfying $h_T=0$ for $T\in\mathcal S$ has dimension three, or dimension one modulo the two rows of $B'$. For this zero/nonzero argument normalize every old column in each class to a common representative by a nonzero scaling, scaling its $z$-coordinate by the same amount. This preserves all the triple equations, dimensions and nonvanishings.

With two classes such a quartet is impossible. With three it must consist of two pairs in the two classes other than that of $v$, so $v$ was the singleton in its class. Old equations only equate coordinates in the same class (or are void). The equality classes of coordinates, i.e. connected components of these equations including isolated labels, number three in total. Thus one of the two old classes has constant $z$, killing the triple with both of its quartet labels and one other.

With four classes let $A_0$ denote the repeated class. The label $v$ has to be a singleton, leaving a quartet of two from $A_0$ and the remaining two singletons. Add a row combination to $z$ to set both singleton coordinates to zero. Every old equation then either equates two coordinates of $A_0$, sets one to zero, or is void. There is just one free component, since the residual solution space is one-dimensional. Of the two quartet coordinates in $A_0$, either one vanishes or both coincide. In the first case the triple with that coordinate and both singletons has $h=0$, and in the second the triple with both repeated labels and a singleton does. These contradictions establish equality and prove (2).

## 6. Equality of bodies

Weil's theorem on polytopes homothetic to their second projection bodies (W. Weil, *Über die Projektionenkörper konvexer Polytope*, Arch. Math. **22** (1971), 664–672; see also [Saroglou, pp. 2–3](https://arxiv.org/pdf/1409.4347#page=2)) gives the necessity. For clarity, here is a direct account for zonotopes.

Take the finite set of distinct nonzero generator directions as points of real projective space. These are exactly the edge directions: expose by a normal orthogonal to one direction and generic among such normals, and conversely use the description of faces of a sum of segments. By the cross-product formula the directions of $\Pi Z$ are precisely normals to hyperplanes spanned by these directions. Thus if $\Pi^2 Z$ is a multiple of $Z$, intersecting $n-1$ such hyperplanes with one-dimensional intersection gives a direction in the original list. In fact intersections of any two spanned vector subspaces are spanned by listed directions. To see this, express each subspace as an intersection of spanned hyperplanes by extending a spanning basis to a basis of listed directions. For a $d$-dimensional intersection, select $d$ coordinate functionals of a fixed listed basis whose restrictions there are independent. Imposing the vanishing of any $d-1$ of them cuts the intersection to a line; select independent defining hyperplanes to apply the preceding closure property. The lines so obtained span the intersection.

In coordinates of any listed basis, no listed direction can have three or more nonzero entries. Otherwise, projecting to three such coordinates by taking a span with the omitted coordinate axes and intersecting with the three-space, we obtain there the three axes and, after rescaling axes, $(1,1,1)$. In the affine chart of third coordinate one these are the two coordinate points at infinity, the origin, and $(1,1)$. Joins and intersections give the horizontal line at height one, the horizontal axis, and the point at infinity of slope one. Given $(k,0)$ we then obtain $(k+1,1)$ by a line of slope one and $(k+1,0)$ by vertical projection, contradicting finiteness.

Distinct two-element supports in a fixed listed basis must consequently be disjoint: if two overlap at one index, replace that basis element by the first direction and the second direction acquires three nonzero coordinates. Thus the generators split into direct-sum factors of dimensions one and two. Conversely in these dimensions the volume identity and the second-projection identity hold, including $\Pi^2 Z=2^n |Z|^{n-2}Z$ for centered intervals with $n=1$. Both identities persist under products and linear changes by (9). This finishes the equality statement.

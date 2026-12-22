# WLP for a product of three distinct concurrent lines

**Theorem.** Let $R=K[x,y,z]$ over a field of characteristic zero and $A=R/I$ be standard graded Artinian Gorenstein. If $I$ contains the product of three distinct, linearly dependent linear forms (pairwise nonproportional), then $A$ has the weak Lefschetz property. Together with the [independent-factor theorem](lefschetz-triangle-wlp-integrated.md) this gives WLP for every ternary Gorenstein algebra with a squarefree split cubic in its ideal. This proof does not cover repeated factors, non-split geometric components or all SLP stages.

We work over an algebraic closure, sufficient by descent of nonzero minors to any infinite field. The only Hilbert-function input is unimodality for standard graded Gorenstein algebras of embedding dimension at most three: see [Zanello, Stanley's theorem on codimension 3 Gorenstein h-vectors, Theorem 4](https://arxiv.org/abs/math/0411231); in the binary case use the complete intersection Hilbert series.

## 1. Three moving evaluation rows

Change variables so $f=xy(x-y)\in I$, write $T=R/(f)$, $J=I/(f)$ and $V=R_1$. Put $d=2i+m$ with $m=1$ or $2$ according to odd or even socle degree. Degrees $d\le4$ are settled by the ordinary Hessian theorem in at most three variables and factorization of centered maps (or the known low-degree WLP cases); take $i\ge2$.

By apolar duality and standard gradedness it suffices to show
\[
                        (A/\ell A)_{i+m}=0
\tag{1}
\]
for general $\ell$: this gives surjectivity $A_{i+m-1}\to A_{i+m}$ and hence in higher degrees, and dually injectivity through $A_i\to A_{i+1}$. A general line meets the components of $f=0$ at the three points
\[
             P_1(s)=(1,0,s),\quad P_2(t)=(0,1,t),\quad
             P_3(u)=(-1,-1,u),\qquad s+t+u=0.
\tag{2}
\]
Indeed use $\ell=z-sx-ty$. Evaluation there identifies $(T/\ell T)_{i+m}$ with $K^3$: a binary form of degree at least two on the line has independent values at those points and has all three values zero exactly if divisible by their cubic. Set
\[
                  W=J_{i+m},\qquad w=\dim W=\dim J_i+3m,
\]
by $\dim T_j=3j$ for $j>0$ and $h_{i+m}(A)=h_i(A)$. Failure of (1) means the three rows in $W^*$ are dependent for generic $s,t$.

We record a necessary projection bound. For a subset $D$ of $k=1$ or $2$ components let $f_D$ be the product of their linear equations and $r_D(j)$ the dimension of the image of $J_j$ on their union, i.e. modulo $f_D$. Then
\[
                       r_D(i+m)-r_D(i)\ \ge\ mk .                  \tag{3}
\]
Indeed $B=R/(I:f_D)$ is either zero or Gorenstein of socle degree $d-k$ by the apolar functional shifted by $f_D$. The multiplication exact sequence gives
\[
 h_B(j-k)=h_A(j)-\dim(R/(f_D))_j+r_D(j).
\]
Since $i-k\le i+m-k\le(d-k)-(i-k)$, symmetry and unimodality give $h_B(i+m-k)\ge h_B(i-k)$. Subtraction yields (3), as the hypersurface terms differ by $mk$.

Fix a basis of $W$. Write $p(s),q(t),r(u)$ for the three projective row curves in $\mathbb P(W^*)$, cancelling common polynomial factors in each row. Each is defined generically by (3), and they span the whole space together since $f$ is squarefree. No two can be the same constant point by (3) for $k=2$. Assume failure, so
\[
                     p(s),q(t),r(-s-t)\quad\text{are collinear}.     \tag{4}
\]
We use the same letters for polynomial vector lifts. After cancellation the identity of minors still holds everywhere by polynomial continuation.

If any curve is constant, project from that point. The other two parameters vary independently, so both projected images are the same fixed point. Thus the original curves lie on one line, contradicting $w\ge3$. Consequently all three curves are nonconstant, and their points in (4) are pairwise distinct for generic $s,t$. They cannot all lie on one projective line.

In fact $w=3$. Write $r(-s-t)=a p(s)+b q(t)$ over $K(s,t)$ with both coefficients nonzero. Differentiating by $\partial_s-\partial_t$ shows that
\[
              \dim\operatorname{span}(p(s),p'(s),q(t),q'(t))\le3.
\]
For generic fixed $s$ project $q$ from the tangent line $\langle p(s),p'(s)\rangle$. Either it lies there, or the projective derivative vanishes, hence the projection is constant in characteristic zero (apply the derivative to coordinate ratios). Thus $q$ lies in a plane through this tangent line. If $q$ is nonlinear its plane is fixed, so $p$ lies there as well. If $q$ is a line, project $p$ from this fixed line by the same argument. In either case all three lie in a plane by (4). This proves the claim.

We are left with $m=1$, $J_i=0$, $w=3$. Then $J_j=0$ for all $j\le i$ by multiplication by powers of the nonzerodivisor $z$ in $T$.

## 2. A compulsory linear syzygy

For every basis $g=(g_1,g_2,g_3)$ of $W$ there is a nonzero triple $(L_1,L_2,L_3)$ of linear forms with
\[
                         L_1 g_1+L_2 g_2+L_3 g_3=0\quad\text{in }T.      \tag{5}
\]
Use the Koszul differential
\[
 \delta_2:A_i\otimes\Lambda^2 V\longrightarrow A_{i+1}\otimes V.
\]
After identifying the target with the dual of the source by Gorenstein duality and a volume form on $V$, this map is alternating: for $a\otimes(x\wedge y)$ the output $ax\otimes y-ay\otimes x$ gives a skew matrix of linear multiplication operators in the usual oriented bases. Its rank is even. The preceding differential $\delta_3$ on $A_{i-1}\otimes\Lambda^3 V$ is injective since there is no socle before $d$. The dimension of the source modulo this image is $9i-3(i-1)=6i+3$, odd. Choose a kernel vector not in that image.

Regard it over $T_i=A_i$. Its $\delta_2$ in $T_{i+1}\otimes V$ belongs to $W\otimes V$, and has product zero, giving (5) if nonzero. It cannot be zero: the second Koszul homology of $T$ vanishes. Explicitly, lift a cycle to $R$, writing $\delta_2 a=f b$. Then $\delta_1 b=0$, so $b=\delta_2 c$ by polynomial-ring Koszul exactness; hence $a-fc$ is a $\delta_3$ boundary there. Reducing gives the impossible boundary in $A$.

Evaluating the linear syzygy at (2) we obtain constant vectors $v,w_1,w_2,w_3$ with $w_1+w_2+w_3=0$, not all zero, such that
\[
    (sv+w_1)\cdot p(s)=(tv+w_2)\cdot q(t)=(uv+w_3)\cdot r(u)=0.      \tag{6}
\]
Cancelling common factors in the row lifts does not affect these identities. The same conditions hold after any projective coordinate change of the three rows by changing the basis of $W$.

## 3. Generic secants and the three possible geometries

For a general projective line $\Lambda$ in the image plane let $S,T',U$ be the finite sets of parameters mapping into it under $p,q,r$ respectively. Write $n_1,n_2,n_3$ for their positive cardinalities. Equivalently these integers are the maximum degrees of the coprime polynomial lifts. Indeed a generic linear combination has that degree and simple roots: generic lines avoid the point at infinity of each parametrization, the finitely many singular or branch values, and tangencies, which form at most a one-parameter family. On each irreducible image curve of degree $k$, the line meets $k$ distinct generic points and each has a fixed number $e_j$ of distinct preimages for map $j$ onto that curve, by generic separability. Thus $n_j=k e_j$.

**Secant rule.** If $s\in S,t\in T'$ have distinct images then $-s-t\in U$, with image distinct from those two. The same holds cyclically. Membership follows from (4). To see distinctness, the set of pairs with $r(-s-t)=p(s)$ or $q(t)$ has dimension at most one by nonconstancy and independent parameters. On the locus $p(s)\ne q(t)$ the joining line is a rational function of the pair. Lines from the bad pairs therefore form at most a one-dimensional family, avoidable by $\Lambda$.

We repeatedly use $|M+N|\ge |M|+|N|-1$ for nonempty finite subsets of the characteristic-zero field. Order the finite-dimensional rational vector space generated by the sets lexicographically in a rational basis; increasing one summand then the other proves the assertion. Likewise at least $2k-3$ different sums arise from distinct pairs of a single $k$-element set ($k\ge2$), by first fixing the least, then the greatest element.

### Distinct image curves

The three image curves meet $\Lambda$ in disjoint point sets. The secant rule gives $n_3\ge n_1+n_2-1$ and its cyclic variants, so all $n_j=1$. Write
\[
              p(s)=h_1+s b_1,\quad q(t)=h_2+t b_2,\quad r(u)=h_3+u b_3.
\]
The three $b_j$ are proportional. In fact the leading coefficient in $s$ with $t$ fixed gives $\det(b_1,q(t),b_3)=0$. Whenever $b_1,b_3$ are independent the image of $q$ is their line, and cyclically. This precludes exactly two distinct directions (two lines would coincide) and three distinct directions (all directions would lie on the same line and all image lines coincide). Rescale to a common $b$. Expanding (4), with $h_1,h_2,b$ a basis since the lines are distinct, now gives $h_3=-h_1-h_2$.

After a projective change the three maps are precisely (2). In $T$ we therefore have $xg_3=zg_1$, $yg_3=zg_2$: the relations hold on each component, hence globally. Modulo $z$ the common annihilator of $x,y$ is zero, since in $K[x,y]/(xy(x-y))$ a generic linear combination is a nonzerodivisor. Hence $g_3=zh$ for some $h\in T_i$ and, since $z$ is regular, $g_1=xh,g_2=yh$. The image of $h$ in $A$ is killed by all linear forms, so $h\in J_i=0$, a contradiction.

### Exactly two coincident curves

Permute to take $p,q$ with common image and $r$ with different image. From the two distinct-image comparisons,
$n_2\ge n_1+n_3-1$ and $n_1\ge n_2+n_3-1$, giving $n_3=1$ and $n_1=n_2$. The common image cannot be a line, since then (4) puts $r$ on it. For fixed $s\in S$ every $t\in T'$ with different image gives the same $-s-t$, the unique element of $U$. Hence there is at most one such $t$, forcing $(k-1)e_2=1$. The common curve is a conic, both parametrizations birational. Label the two points on it by indices $j=1,2$ and let $s_j,t_j$ be the corresponding parameters. Then $s_1+t_2=s_2+t_1$, i.e. the difference $s_j-t_j$ is constant across the intersection.

This difference is constant globally: the birational parametrizations give a rational correspondence $s\mapsto t$, and two generic distinct points on the conic determine a generic line. For clarity, for any nonlinear plane curve the map from pairs of distinct points to joining lines is dominant, having finite fibers, so generic pairs suffice. We may thus write $q(t)=p(t+\beta)$ projectively. The three polynomials defining $p$ span the quadratics of degree at most two, by nonlinearity. Choose coordinates to get
\[
        p(s)=(1,s,s^2),\quad q(t)=(1,t+\beta,(t+\beta)^2),\quad
        r(u)=(0,1,\beta-u)
\]
projectively. The last identity follows by intersecting the chords at fixed $u$: their equations are $Z-(\beta-u)Y+s(\beta-u-s)X=0$ in image coordinates.

The first two identities of (6) require
\[
 v=(A,B,0),\quad w_1=(0,-A,-B),\quad w_2=(A\beta,-A+B\beta,-B).
\]
With $w_3=-w_1-w_2$, the third identity forces $B=2B$ and then $2A=0$, impossible.

### All three curves coincide

Their common image is nonlinear of degree $k\ge3$ by the third-distinct-point clause of the secant rule. For fixed $s$ at one intersection point, the map $t\mapsto -s-t$ sends the $(k-1)e_2$ parameters at the other points injectively to the $(k-1)e_3$ parameters at those points. Reversing the roles gives equality; all three generic fiber sizes agree. They equal one: two distinct $s$ at the same point would give two translates of the same nonempty finite set onto the same set, impossible in characteristic zero.

Label the $k$ points, writing $s_j,t_j,u_j$ for their preimages. For fixed $j$, the preceding bijection gives
\[
                (k-1)s_j+\sum_{l\ne j} t_l+\sum_{l\ne j}u_l=0.
\]
Subtract the analogous equation fixing $t_j$. Thus $k(s_j-t_j)$ is constant across the intersection, and likewise $k(s_j-u_j)$. By the same generic-pair argument as before, the parametrizations differ globally by translations: $q(t)=p(t+\alpha)$, $r(u)=p(u+\beta)$. Distinct-pair sums now give $k\ge 2k-3$ by the secant rule, so $k=3$.

The roots of every generic line section of $p$ sum to $\alpha+\beta$ since the three images in the secant rule are distinct. Its three coordinate polynomials therefore span exactly the hyperplane of cubics of degree at most three with quadratic coefficient equal to $-(\alpha+\beta)$ times the cubic coefficient. Normalize to
\[
                  p(s)=(1,s,s^3-(\alpha+\beta)s^2).
\]
All linear syzygies on each translated row $p(s+\gamma)$ are scalar multiples of $(s+\gamma,-1,0)$ by coefficient comparison. The common leading vector in (6) forces all three scalars equal. Their constant vectors cannot sum to zero unless all vanish. This last contradiction proves (1), hence the theorem.

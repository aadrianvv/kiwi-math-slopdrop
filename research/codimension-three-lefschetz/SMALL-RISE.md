# A generator-imbalance and a small-rise criterion for weak Lefschetz

Research companion, pending external review. This strengthens the [compressed generator-count criterion](GENERATOR-COUNTS.md) and does not rely on that proof or the [through-eight theorem](PROOF.md). There is **no compression assumption** here. The unrestricted codimension-three problem is not claimed.

Let $A=S/I$ be standard graded Artinian Gorenstein of embedding dimension three over a field of characteristic zero, $S=K[x,y,z]$, $h_i=\dim A_i$.

**Theorem.** In socle degree $2d-1$, let $m$ be the number of minimal generators of $I$ in degrees at most $d$, and $b$ the number in higher degrees. If
$$
 m-b\le 3,
$$
then $A$ has the weak Lefschetz property. Equivalently, writing $b_0$ for the number of minimal generators in degree $d+1$ only, the hypothesis is
$$
 h_{d-1}-h_{d-2}-b_0\le2.
$$

**Hilbert-function consequences.** Each of the following conditions suffices, in the indicated socle degree:
$$
\begin{array}{c|c}
 2d-1 & h_{d-1}-h_{d-2}\le3\\
 2d & h_{d-1}-h_{d-2}\le4 .
\end{array}                                                     \tag{1}
$$
Here $h_i=0$ for negative $i$. In the even case the difference is the rise *one step before* the center; it is not $h_d-h_{d-1}$.

This addresses a class of [Migliore–Zanello, Question 3.8](https://arxiv.org/pdf/0803.3413#page=10). We use their common-factor lemmas, the classical Gorenstein resolution and odd-generator theorem, and the rank-two general-line method behind Grauert–Mülich and the codimension-three complete-intersection theorem. See also [Brenner–Kaid](https://arxiv.org/abs/math/0604406) for syzygy bundles and weak Lefschetz. Results for [at least three peaks](https://arxiv.org/abs/2608.27232) and [Sperner number at most the socle degree plus one](https://arxiv.org/abs/2406.17943) have different hypotheses.

## 1. Odd socle degree and the two parts of the resolution

Extend the field to its algebraic closure; general-rank assertions descend by minors. Write the generator degrees as
$$
 d+1-p_i\quad(1\le i\le m),\qquad d+1+q_j\quad(1\le j\le b),
 \qquad p_i\ge1,\quad q_j\ge0 .
$$
Put $P=\bigoplus_i\mathcal O(p_i)$, $Q=\bigoplus_j\mathcal O(q_j)$ on $\mathbf P^2$.

The minimal resolution ends with $S(-2d-2)$ and is self-dual with this shift: the canonical module $\operatorname{Ext}^3_S(A,S(-3))$ is the graded dual $A(2d-1)$, the other Ext groups vanish, and minimal resolutions are unique. Sheafify and twist by $d+1$ to obtain
$$
 0\to\mathcal O(-d-1)\xrightarrow{(f',g')^{\mathsf T}}
 P^*\oplus Q\xrightarrow{\left(\begin{smallmatrix}H&L\\L'&0\end{smallmatrix}\right)}
 P\oplus Q^*\xrightarrow{(f,g)}\mathcal O(d+1)\to0.             \tag{2}
$$
The zero block follows from minimality and $q_j\ge0$. The entries of $f,g$ give the low and high generators; those of $f',g'$ are another minimal set split the same way. In particular each entry of $f'$ is nonzero as a polynomial. The complex is exact on all fibers since it is locally split. Its first Chern classes give
$$
 \sum p_i-\sum q_j=d+1.                                       \tag{3}
$$

The low generators span $I_d$ after multiplication to degree $d$; their base scheme $Z$ is finite, possibly empty, by [Migliore–Zanello, Lemma 2.12](https://arxiv.org/pdf/0803.3413#page=5), as $d>(2d-1)/2$. The same base scheme is obtained from $f'$: choosing another minimal generating set leaves the ideal generated in degrees at most $d$ unchanged. Off $Z$ the map $L:Q\to P$ is pointwise injective, since a nonzero kernel would yield a nonzero vector in the image of $(f',g')^{\mathsf T}$ with first component zero. As $fL=0$, $b\le m-1$.

The maximal minors of $L':P^*\to Q^*$ cut out $Z$ scheme-theoretically. Indeed
$$
 \operatorname{coker} L'\simeq\mathcal O_Z(d+1)
$$
by projecting the kernel of $(f,g)$ in (2) to $Q^*$: the image is the kernel of $g$ modulo $\operatorname{im} f=\mathcal I_Z(d+1)$. Now take zeroth Fitting ideals, or eliminate all but at most one target generator locally. For $b=0$ this says $Z$ is empty.

## 2. Weighted column selection and interpolation

We claim
$$
 H^1(\mathcal I_Z(d-1))=0.                                    \tag{4}
$$
Assume $b>0$, order $p_1\le\cdots\le p_m$, and select the last $b+1$ column weights, indexed by $G=\{m-b,\ldots,m\}$. For $i\in G$, replace the $i$-th column of $L'$ by a general combination of the original columns with indices $k\le i$, with independent homogeneous coefficients of degrees $p_i-p_k$. Use just these $b+1$ new columns as a matrix $T$.

We show that its rank-drop locus is finite or empty. At a fixed point outside $Z$, the possible values of the $j$-th new column form the space $D_j$ spanned by the first $m-b+j-1$ original columns, independently for each $j$, since evaluation of forms of nonnegative degree is surjective at a point. The $D_j$ are nested, $D_{b+1}=K^b$ after trivialization, and $\dim D_j\ge j-1$. Moreover at a general point $\dim D_j\ge j$ for every $1\le j\le b$. Otherwise all $b+1-j$ omitted columns must be independent modulo $D_j$, contradicting $L' f'^{\mathsf T}=0$ with every coefficient nonzero at a general point.

For a rank drop all new columns must lie in a common hyperplane. If $k$ is maximal such that the hyperplane contains $D_k$ (set $D_0=0$), the possible hyperplanes have dimension at most $b-1-\dim D_k$, and membership of the other $b+1-k$ columns imposes that many independent conditions. Thus bad parameter values have codimension at least $2+\dim D_k-k$ on this stratum. For $k=0$ this is two; otherwise it is at least one everywhere off $Z$ and at least two at general points. The incidence of bad points and parameters therefore has dimension at most that of the parameter space: use codimension two over an open subset of the plane and codimension one over the remaining curves off $Z$. Hence general parameters give only finitely many bad points.

The maximal minors of $T$ cut out a finite scheme $Y$ containing $Z$ by expansion of minors. Put $D=\sum_{i\in G}p_i-\sum_j q_j\le d+1$ by (3). The signed minors have degrees $D-p_i$ and no common factor. Their Hilbert–Burch resolution is
$$
 0\to\bigoplus_j\mathcal O(q_j-D)
 \xrightarrow{T^{\mathsf T}}\bigoplus_{i\in G}\mathcal O(p_i-D)
 \to\mathcal I_Y\to0 .
$$
Indeed the rows span the syzygies over the fraction field and the coefficients of a polynomial syzygy in that basis are regular wherever any maximal minor is invertible, hence polynomials by unique factorization. A zero minor contributes the zero map in its assigned degree. Twisting by $d-1$ gives $H^1(\mathcal I_Y(d-1))=0$ since $d-1+q_j-D\ge-2$. Interpolation on $Y$ implies interpolation on $Z$, proving (4).

## 3. Residual bundle and the middle map

Let
$$
 M=\ker(P\xrightarrow f\mathcal I_Z(d+1)),\qquad
 U=\operatorname{im} L\simeq Q,\qquad B=(M/U)^{**}.
$$
The kernel $M$ is reflexive, being the kernel of a map of bundles $P\to\mathcal O(d+1)$ on a smooth surface, hence locally free. Off $Z$, $U$ is a subbundle of $M$. By (3) the bundle $B$ has trivial determinant and rank $m-1-b$. Under the theorem's hypothesis this rank is at most two.

In positive rank at most two we have $B\simeq B^*$ by the determinant, and
$$
 B^*=(M/U)^*\hookrightarrow M^*.
$$
By Serre duality and (4)
$$
 H^0(M^*(-1))^* \simeq H^2(M(-2))\simeq H^1(\mathcal I_Z(d-1))=0
$$
since $p_i\ge1$. Thus $H^0(B(-1))=0$, without assuming that taking the reflexive hull preserves sections.

It follows that $B$ is trivial on a general line. Only rank two needs explanation. On a general line its splitting is $\mathcal O(a)\oplus\mathcal O(-a)$ with $a\ge0$. If $a>0$, over the incidence variety of points on general lines the positive subline is unique and varies algebraically (evaluate the one-dimensional space of sections after twisting by $-a$ on the open set of constant splitting). Its variation with the line through a fixed point defines a differential from the tangent to that pencil to the homomorphisms from the subline to the quotient. Along a fixed general line, as the point varies, this is a map
$$
 \mathcal O(-1)\to\mathcal O(-2a).
$$
Indeed pencil tangents form the kernel of the two-dimensional space of first-order line motions evaluated at the point, i.e. the kernel of $\mathcal O^2\to\mathcal O(1)$. The differential vanishes, so in characteristic zero the subline is constant as the line varies through a general point. It descends rationally to the plane (choose the line through a fixed auxiliary point rationally). Saturate this rational subline in $B$; off finitely many points it is a subbundle, and its double dual is a line bundle injecting into $B$. On a general line it is the positive subline by equality generically, so the line bundle is $\mathcal O(a)$, contradicting $H^0(B(-1))=0$.

On a general line $D_0=(\ell=0)$ avoiding $Z$ the sequence
$$
 0\to Q|_{D_0}\xrightarrow{L} M|_{D_0}\to B|_{D_0}\to0
$$
therefore gives surjectivity
$$
 H^0(Q(-1))\longrightarrow H^0(D_0,M|_{D_0}(-1)),
$$
using the restriction of each summand of $Q(-1)$. In concrete terms every degree-$d$ relation on the line among the low generators lifts to one in the plane. Indeed if $\ell a=\sum f_i h'_i$ with $a\in S_{d-1}$ and $h'_i\in S_{p_i-1}$, the restricted coefficients form such a relation; subtract a lifted one to make every coefficient divisible by $\ell$. Dividing now gives $a\in I_{d-1}$. This proves injectivity of $\times\ell:A_{d-1}\to A_d$, hence bijectivity by symmetry and weak Lefschetz by perfect pairing and generation.

## 4. Hilbert-function versions

Write $h(t)=\sum h_i t^i$. The cumulative coefficient through degree $d$ of $(1-t)^3 h(t)$ is $1-m+(b-b_0)$ by (2) before twisting: all low generators contribute, and among the first syzygies precisely those dual to generators of degrees at least $d+2$ contribute. On the other hand it equals $h_d-2h_{d-1}+h_{d-2}=h_{d-2}-h_{d-1}$. Thus
$$
 m-1-b=h_{d-1}-h_{d-2}-b_0 .
$$
By the Buchsbaum–Eisenbud odd-generator theorem this rank is even, proving the odd part of (1).

For socle degree $2d$ suppose weak Lefschetz fails. For general $v\in S_1$, multiplication by $v$ fails to be injective from degree $d-1$ to $d$ (injectivity there would suffice by perfect pairing). Set $c_j=\dim(A/vA)_j$. The kernel of multiplication by $v$ in degree $j$ has dimension $c_{2d-j}$ by duality, so $c_{d+1}>0$. Also
$$
 c_{d+1}>c_{d+2}.
$$
Indeed the binary quotient already has a relation by degree $d+1$ since $I_{d+1}\ne0$ and $v$ is general, hence its Hilbert function is nonincreasing there. Equality at a positive value would force a common factor in $I_{d+2}$ by [Migliore–Zanello, Lemma 2.11](https://arxiv.org/pdf/0803.3413#page=5), impossible by their Lemma 2.12.

The odd polar $S/(I:v)$ of socle degree $2d-1$ thus has rise
$$
 (h_{d-1}-c_{d+1})-(h_{d-2}-c_{d+2})
 \le h_{d-1}-h_{d-2}-1\le3 .
$$
It has weak Lefschetz by the odd case (embedding dimension at most two is classical; equivalently split into binary complete intersections and the one-variable case). For clarity, in embedding dimension two the quotient is a binary complete intersection with generator degrees summing to $2d+1$, so one has degree at most $d$ and restricting to a general line kills degree $d$. Choose a basis of general $v$ and a common Lefschetz form for their polars. The intersection of their annihilators agrees with $I$ through degree $2d-1$ since $A$ has no earlier socle. Injectivity in degree $d-1$ on all the polars therefore gives injectivity on $A$, a contradiction.

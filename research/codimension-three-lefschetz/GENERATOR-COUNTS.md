# Weak Lefschetz from the top two compressed generator counts

Research companion, pending external review. This is an all-socles result under a Betti-number condition. It does **not** resolve the unrestricted codimension-three problem.

**Theorem.** Let $A=S/I$, $S=K[x,y,z]$, be standard graded Artinian Gorenstein of embedding dimension three over a field of characteristic zero. Suppose its socle degree is $2d-1$, $d\ge2$, and it is compressed, meaning $I_{d-1}=0$. Set
$$
 b=\dim\ker(S_1\otimes I_d\longrightarrow S_{d+1}).
$$
If $b\ge d-2$, then $A$ has the weak Lefschetz property. In fact $b\le d$ and $A$ has $d+1+b$ minimal ideal generators; by the odd-generator theorem, the hypothesis picks out generator counts $2d-1,2d+1$.

The proof uses the classical self-duality of the Gorenstein resolution (the stronger alternating presentation is the Buchsbaum–Eisenbud structure theorem), a Hilbert–Burch calculation and the rank-two general-line argument behind Grauert–Mülich. See also [Brenner–Kaid](https://arxiv.org/abs/math/0604406) for the syzygy-bundle approach to Lefschetz questions. We give the required rank, base-scheme, and general-line arguments below. The [through-eight proof](PROOF.md) is independent.

## 1. The resolution and its finite exceptional scheme

Extend the field to its algebraic closure; a general-rank assertion descends by minors. By symmetry, $\dim I_d=d+1$. There is no common factor of positive degree among the elements of $I_d$, by [Migliore–Zanello, Lemma 2.12](https://arxiv.org/pdf/0803.3413#page=5); see also [Javadekar, Remark 2.4](https://arxiv.org/pdf/2608.27232). For this compressed case, suppose $g$ is such a factor of degree $a$; necessarily $1\le a\le d-1$. The Gorenstein quotient $S/(I:g)$, given by the polar $F(g\,\cdot)$ of a socle functional, has socle degree $2d-1-a$. It has full polynomial-ring dimensions through degree $d-a-1$ but in degree $d-a$ has dimension at most
$$
 \dim S_{d-a}-(d+1)=\dim S_{d-a-1}-a.
$$
This is a drop before or at the middle, impossible by [Stanley's unimodality theorem](https://arxiv.org/abs/math/0411231) in codimension three (the case $d-a=1$ is already numerically impossible). Thus the base scheme $Z$ of $I_d$ on $\mathbf P^2$ is finite, possibly empty.

The minimal resolution of $A$ ends with $S(-2d-2)$ and is self-dual with this shift. Indeed the graded canonical module $\operatorname{Ext}^3_S(A,S(-3))$ is the graded dual of $A$, hence $A(2d-1)$ by perfect pairing; the other Ext groups vanish, and minimal resolutions are unique. Since minimal syzygies have degree at least $d+1$, ideal generators have degree at most $d+1$. The generators of degree $d+1$ are dual in number to the syzygies of degree $d+1$, hence there are $b$ of each. For the parity statement only, one can now use the classical Buchsbaum–Eisenbud odd-generator theorem; no parity input is needed below.

After sheafifying and twisting by $d+1$ we therefore have an exact complex
$$
 0\to\mathcal O(-d-1)
 \to\mathcal O(-1)^{d+1}\oplus\mathcal O^b
 \xrightarrow{\left(\begin{smallmatrix}Q&L\\L'&0\end{smallmatrix}\right)}
 \mathcal O(1)^{d+1}\oplus\mathcal O^b
 \xrightarrow{(f,g)}\mathcal O(d+1)\to0.                     \tag{1}
$$
Here $f$ is a basis of $I_d$, the bottom-right block vanishes by minimality, and the two off-diagonal blocks are linear. The first $d+1$ entries of the leftmost map also form a basis of $I_d$ by self-duality. All maps remain exact on fibers since the complex is locally split. Off $Z$ the $b$ columns of $L$ are pointwise independent: otherwise a nonzero relation would be in the image of the leftmost map with the first $d+1$ entries zero. Since $fL=0$, in particular $b\le d$.

We need the scheme structure, not just the support. By (1),
$$
 \operatorname{coker}\big(L':\mathcal O(-1)^{d+1}\to\mathcal O^b\big)
 \simeq\mathcal O_Z(d+1).
$$
Indeed project the kernel of $(f,g)$ to $\mathcal O^b$; its image is the kernel of $g$ modulo the image of $f$, and the latter image of $f$ is $\mathcal I_Z(d+1)$. Hence the maximal minors of $L'$ define $Z$, by the zeroth Fitting ideal, or just by locally eliminating all but at most one target generator. For $b=0$ this gives $Z=\varnothing$.

## 2. The interpolation needed at $Z$

We claim
$$
 H^1(\mathcal I_Z(d-1))=0.                                   \tag{2}
$$
For $b>0$ compose $L'$ on the right with a general constant $(d+1)\times(b+1)$ matrix. The resulting $b\times(b+1)$ matrix $T$ has full rank away from a finite scheme $Y$ containing $Z$. Indeed at each point off $Z$ the parameter map onto $b\times(b+1)$ matrices is surjective, and rank drop has codimension two. The bad incidence thus has dimension at most that of the parameter space, so its general fiber is finite or empty. Containment of schemes follows by expansion of minors.

The signed maximal minors of $T$ have no common factor and yield the resolution
$$
 0\to\mathcal O(-b-1)^b\xrightarrow{T^{\mathsf T}}
 \mathcal O(-b)^{b+1}\to\mathcal I_Y\to0.
$$
For example the rows of $T$ span the syzygies over the fraction field; the coefficients of a polynomial syzygy in this basis are regular wherever any maximal minor is invertible, hence polynomials by unique factorization. Twisting by $d-1$ gives $H^1(\mathcal I_Y(d-1))=0$ since $d-b-2\ge-2$. This passes to $Z$ by interpolation on finite schemes, proving (2).

## 3. Reduction to a rank-two bundle or less

Let
$$
 M=\ker(\mathcal O(1)^{d+1}\xrightarrow{f}\mathcal I_Z(d+1)),
 \quad U=\operatorname{im} L\simeq\mathcal O^b,\quad
 B=(M/U)^{**}.
$$
The kernel $M$ is locally free: it is reflexive (a kernel of a map between bundles on a smooth surface), and reflexive sheaves there are locally free. Off $Z$, $U$ is a subbundle of $M$ by §1. Consequently $B$ is a bundle of rank $d-b$ with trivial determinant, as seen off the finite exceptional set.

Here is the vanishing that accounts for the double dual. For ranks one and two the determinant gives $B\simeq B^*$, and
$$
 B^*=(M/U)^*\ \hookrightarrow\ M^*.
$$
By Serre duality and (2),
$$
 H^0(M^*(-1))^*\simeq H^2(M(-2))\simeq H^1(\mathcal I_Z(d-1))=0.
$$
Thus $H^0(B(-1))=0$ in all three allowed ranks; we did not assume that taking the double dual preserves sections.

It follows that $B$ is trivial on a general line. Only rank two needs explanation. By splitting on $\mathbf P^1$, the generic splitting is $\mathcal O(a)\oplus\mathcal O(-a)$ with $a\ge0$. If $a>0$, on the incidence variety of points on general lines the positive subline is uniquely defined and varies algebraically (evaluate the one-dimensional space of sections after twisting by $-a$, over an open set of constant splitting). Its variation with the line through a fixed point defines a differential from the tangent of that pencil to the homomorphisms from the subline to the quotient. Along a fixed general line, as the point varies, this is a map
$$
 \mathcal O(-1)\to\mathcal O(-2a).
$$
Indeed the pencil tangent is the kernel of the two-dimensional space of first-order line motions evaluated at the point, i.e. the kernel of $\mathcal O^2\to\mathcal O(1)$. The differential is zero, hence in characteristic zero the subline is constant as the line varies through a general point. This gives a rational subline on the plane (one can choose the line through a fixed auxiliary point rationally). Saturate in $B$; away from finitely many points the result is a subbundle, and its double dual is a line bundle injecting into $B$. On a general line the subbundle is the unique positive one by equality generically, so this line bundle is $\mathcal O(a)$, contradicting $H^0(B(-1))=0$.

## 4. Passage to the middle map

On a general line $D=(\ell=0)$ avoiding $Z$, the exact sequence
$$
 0\to\mathcal O_D^b\to M|_D\to B|_D\to0
$$
gives $H^0(D,M|_D(-1))=0$. This is precisely the kernel of the restriction
$$
 I_d\longrightarrow H^0(D,\mathcal O_D(d)).
$$
Both dimensions are $d+1$. Equivalently there is no nonzero degree-$(d-1)$ form $a$ with $\ell a\in I_d$. Since $I_{d-1}=0$, this proves injectivity of $\times\ell:A_{d-1}\to A_d$, hence bijectivity by symmetry and the weak Lefschetz property by perfect pairing and generation.

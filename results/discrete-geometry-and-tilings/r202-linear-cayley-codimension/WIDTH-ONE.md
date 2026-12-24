# The width-one Cayley conjecture via character discrepancy

> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/r202.md). This proposed proof is independent of the [codimension estimate](PROOF.md).

## Statement

Let $P$ be an $n$-dimensional lattice polytope. Work in the affine lattice in its affine span, identified with $\mathbb Z^n$, and use relative interiors. Write
$$
\sum_{j\ge0}\#(jP\cap\mathbb Z^n)t^j=\frac{h_P^*(t)}{(1-t)^{n+1}},
\qquad s=\deg h_P^* .
$$
Lattice width one means that an integral affine form maps $P$ onto $[0,1]$.

**Theorem.** If $n>2s$, then $P$ has lattice width one. Equivalently, if $kP$ has no interior lattice point for some integer $k>n/2$, then $P$ has lattice width one.

## Prior work and what is new

This is the weak Cayley conjecture of [Higashitani, Berlin workshop, December 2016, slides 7–8](https://www.mi.fu-berlin.de/en/math/groups/discgeom/Events/Lattice_Poly_Workshop/Files/Slides/Higashitani.pdf#page=7), also recorded by [Haase, Nill and Paffenholz, Conjecture 7.29, p. 159](https://www2.mathematik.tu-darmstadt.de/~paffenholz/daten/preprints/20260324_Lattice_Polytopes.pdf#page=167). The conclusion is a Cayley sum of **at least two** pieces, meaning the convex hull of two nonempty lattice polytopes in successive lattice layers. It is not the much larger number of summands in [Dickenstein and Nill, Conjecture 1.2](https://arxiv.org/pdf/1001.2792#page=1), already disproved by [Higashitani, Proposition 5.3](https://arxiv.org/pdf/1605.00273v2#page=12).

The codegree $c=n+1-s$ is the least positive integer for which $cP$ has an interior lattice point. The $\mathbb Q$-codegree $\mu$ of polyhedral adjunction theory is different. [Di Rocco, Haase, Nill and Paffenholz, Conjecture 3](https://msp.org/ant/2013/7-10/ant-v7-n10-p.pdf#page=53) and [Kang's 2026 preprint](https://aixiv.online/abs/2611.02406) use the hypothesis $\mu>(n+1)/2$.

For example, take $P=\operatorname{conv}(e_1,\ldots,e_6)$ in the hyperplane $\sum x_i=1$ with the induced affine lattice from $\Lambda=\mathbb Z^6+\tfrac12 B$, where $B$ is the binary code spanned by $110011$ and $001111$. All three nonzero words have weight four. A positive lattice vector in a nontrivial half-word coset has coordinate sum at least $4\cdot\tfrac12+2=4$, attained by using $1$ in the two integral coordinates. The integral coset needs at least $6$. Thus $n=5$, $c=4$, $s=2$, so $n>2s$. Yet the primitive facet slacks are $2x_i$ because each coordinate takes half-integral values in the lattice and some word is nonzero there. Hence $\mu^{-1}=\max_{x\in P}\min_i 2x_i=1/3$ and $\mu=3=(n+1)/2$. The strict rational hypothesis does not apply.

We first prove a discrepancy bound for characters of finitely
generated abelian groups. It uses both the finite torsion subgroup
and the connected family of characters coming from the free part.

## 1. A zero-sum-free list

Write $\mathbb T=\mathbb R/\mathbb Z$ additively, and $\{t\}\in[0,1)$
for a representative. Let $X$ be a finite list in a finitely generated
abelian group $\Gamma$. Assume it is zero-sum-free: no nonempty
sublist sums to zero, with each occurrence used at most once.
Let $r$ be the rank of the free part spanned by $X$. Call a
homomorphism $g:\Gamma\to\mathbb T$ generic on a sublist if it is
nonzero on each of its entries. Put

$$
F_Y(g)=\sum_{x\in Y}(1-2\{g(x)\})
$$

for any sublist $Y$.

**Lemma.** There are characters generic on $X$, and

$$
\sup_{g\ \mathrm{generic\ on}\ X} F_X(g)\ \ge\ r. \tag{1}
$$

### A descending flag

Split $\Gamma=\mathbb Z^a\oplus T$ with $T$ finite. Write $\bar x$
for the free projection in $\mathbb R^a$. Start with
$H_r=\operatorname{span}_{\mathbb R}\{\bar x:x\in X\}$.
Construct a flag $H_r\supset\cdots\supset H_0=0$ of dimensions
$r,\ldots,0$, each spanned by free projections from the list. Write

$$
X_k=\{x\in X:\bar x\in H_k\},\qquad s_k=\sum_{x\in X_k} x,
$$

using all occurrences. At step $k\ge1$:

* If $\bar s_k\ne0$, choose $H_{k-1}$ **not** containing $\bar s_k$.
  This is possible by dropping an appropriate vector of a basis of
  $H_k$ selected from the list.
* If $\bar s_k=0$, choose any such spanned hyperplane inside $H_k$.

Call the ranks with $\bar s_k=0$ the torsion ranks and list them as

$$
0=k_0<k_1<\cdots<k_b\le r.
$$

Between consecutive torsion ranks set

$$
U_j=X_{k_j}\setminus X_{k_{j-1}},\quad
w_j=s_{k_j}-s_{k_{j-1}}\in T,\quad
a_j=k_j-k_{j-1}-1.
$$

There are $a_j$ intervening steps with $\bar s_k\ne0$. All $U_j$
are nonempty and disjoint, and none contains a label from $X_0$.

### Avoiding ties in the finite part

Choose a character $\chi:T\to\mathbb T$ generic on $X_0$ so that for
each $j$ the residue

$$
\beta_j(\chi)\equiv |U_j|-a_j-2\chi(w_j)\pmod 2 \tag{2}
$$

is nonzero, and take its representative in $(0,2)$. Here $2\chi(w_j)$
is viewed modulo $2$, independently of the lift of $\chi(w_j)$.

To see that the choices can all be made together, average

$$
\prod_{x\in X_0}(1-e^{2\pi i\chi(x)})
\prod_{j=1}^b
(1-(-1)^{|U_j|-a_j}e^{2\pi i\chi(w_j)})
$$

over the finite character group of $T$. Every term except the constant
has average zero by character orthogonality: its argument in $T$ is
the sum of a nonempty sublist of $X$, since the blocks and the
singletons used in the product are disjoint. Thus the average is one.
A nonzero product has all the required properties. The opposite
character also qualifies, with

$$
\beta_j(-\chi)=2-\beta_j(\chi).
$$

### Growing the discrepancy one dimension at a time

Fix either choice $\eta=\chi$ or $-\chi$. Define $M_k(\eta)$ as the
supremum of $F_{X_k}(g)$ over extensions $g$ of $\eta$ generic on
$X_k$. At rank zero all extensions qualify and
$M_0(\eta)=F_{X_0}(\eta)$.

For every step $k\ge1$, take an integer linear form $u$ on the free
part vanishing on $H_{k-1}$ but not identically on $H_k$. This is
possible because the flag is rational. Starting from any extension
$g$ generic on $X_{k-1}$, vary it as

$$
g_t(x)=g(x)+t u(\bar x)\pmod1,\qquad 0\le t<1.
$$

This preserves all values on $X_{k-1}$. On every new label the
integer frequency is nonzero, so only finitely many $t$ are excluded
by genericity and the new sum

$$
B(t)=F_{X_k\setminus X_{k-1}}(g_t)
$$

has integral zero. Thus extensions exist at each step and
$M_k(\eta)\ge M_{k-1}(\eta)$.

If $\bar s_k\ne0$, the chosen flag gives $u(\bar s_k)\ne0$.
Consequently $B(t)$ modulo $2$ is uniform for uniform $t$, since

$$
B(t)\equiv |X_k\setminus X_{k-1}|-2g(s_k-s_{k-1})
                  -2t u(\bar s_k)\pmod 2.
$$

A mean-zero function uniform modulo $2$ has essential supremum at
least one. Indeed, if bounded above almost everywhere by $L$, it
is at most the representative of its residue in $(L-2,L]$, whose
mean is $L-1$. Removing finitely many exceptional parameters does not
affect this argument. Taking suprema therefore gives

$$
M_k(\eta)\ge M_{k-1}(\eta)+1\qquad(\bar s_k\ne0). \tag{3}
$$

At a torsion rank $k$, all values defining $M_k(\eta)$ have the same
residue $|X_k|-2\eta(s_k)$ modulo $2$. They are bounded, hence form
a nonempty finite set and their supremum has that residue. Between
consecutive torsion ranks (3) and monotonicity give

$$
M_{k_j}(\eta)\ge M_{k_{j-1}}(\eta)+a_j.
$$

The difference of the two sides has residue $\beta_j(\eta)$ modulo
$2$ by (2). It is nonnegative, so in fact

$$
M_{k_j}(\eta)\ge M_{k_{j-1}}(\eta)+a_j+\beta_j(\eta). \tag{4}
$$

Adding (4) for the two opposite torsion characters gives a gain of
$2(k_j-k_{j-1})$. The initial values cancel because $\chi$ is
generic on $X_0$. Every step after the last torsion rank contributes
at least two to the combined bound by (3). Thus

$$
M_r(\chi)+M_r(-\chi)\ge2r.
$$

This proves (1), including $r=0$. No supremum at a non-torsion rank
was required to be attained.

## 2. Application to lattice width

Identify the affine lattice with $\mathbb Z^n$. Write the vertices of
$P$ as $v_1,\ldots,v_m$, let $b_i=(v_i,1)$, and set

$$
\Gamma=\mathbb Z^m/
\{(\lambda(b_i))_{i=1}^m:\lambda\in(\mathbb Z^{n+1})^*\}.
$$

Let $x_i$ be the image of the $i$th standard basis vector. The group
has rank $r=m-n-1$ since the $b_i$ span, and $\sum x_i=0$ by the
last coordinate form.

A nonempty proper subset of the $x_i$ sums to zero exactly when some
integral affine form takes values zero and one on the vertices,
attaining both. This is equivalent to lattice width one: translating
the minimum to zero gives the stated values, and conversely such a
form is automatically primitive and maps $P$ onto a unit interval.
The two layers give the two Cayley summands.

Suppose $P$ does not have width one. Delete $x_m$. The remaining
list $X$ is zero-sum-free and still generates $\Gamma$ since
$x_m=-\sum_{i<m}x_i$. By (1), for any $\varepsilon>0$ there is $g$
generic on this list with

$$
\sum_{i<m}\{g(x_i)\}\le
\frac{m-1-r}{2}+\varepsilon=\frac n2+\varepsilon.
$$

Take $t_i=\{g(x_i)\}\in(0,1)$ for $i<m$ and let $t_m\in(0,1]$
represent $g(x_m)$, using one if that value is zero. Then

$$
\sum_i t_i b_i\in\mathbb Z^{n+1},
$$

because applying any integral linear form gives an integer by the
definition of $\Gamma$. Its last coordinate $h=\sum_i t_i$ is a
positive integer at most $n/2+1+\varepsilon$. Its first $n$
coordinates form an interior lattice point of $hP$, since all vertex
coefficients are positive.

By [Ehrhart reciprocity, see Corollary 3.48](https://www2.mathematik.tu-darmstadt.de/~paffenholz/daten/preprints/20210628_Lattice_Polytopes.pdf#page=91), the least such positive integer is
$c=n+1-s$, the ordinary codegree. Thus $c\le n/2+1$ by letting
$\varepsilon$ decrease to zero, so $n\le2s$. This is the desired
contrapositive. For the hollow-dilate formulation, once a dilate has
an interior lattice point, all larger integer dilates do, by adding
multiples of a vertex. Thus a hollow $kP$ with $k>n/2$ exists exactly
when $c-1>n/2$, or $n>2s$.

The strict inequality is sharp: for even $n\ge2$ the doubled standard
simplex has width two and its first dilate with an interior lattice
point has index $n/2+1$, giving $s=n/2$.

## Reproducibility

No computation is needed. The character averages and the discrepancy bounds work for arbitrary finite lists with repetitions.

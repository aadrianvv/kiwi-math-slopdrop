# Strong completeness of rounded powers for almost every pair up to 1.543689…

**Research draft. A further partial result on [Erdős–Graham #349](https://www.erdosproblems.com/349).** This argument concerns planar Lebesgue measure. It does **not** give a conclusion for each fixed multiplier or each fixed base in the new range.

Let $\kappa$ be the root greater than one of $\kappa^3(\kappa-1)=2$.

**Theorem.** For Lebesgue-almost every pair
$$
\sqrt2<q<\kappa,\qquad t>0,
$$
the set of integers $a_h=\lfloor t q^h\rfloor$, $h\ge1$, is strongly complete: after any finite deletion, every sufficiently large integer is a sum of distinct remaining values.

Together with the separate result below $\sqrt2$, this yields strong completeness for almost every pair with $1<q<\kappa$. This is not a classification of all pairs as in [Erdős and Graham (1980), p. 57](https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf#page=53).

**Prior method and new step.** The [sparse-remainder argument in the Davis collection](https://github.com/1337isnot1337/solved-conjectures/blob/c548654fbeefcdf0e001074cb21c7148f48c0cec/results/komornik-upper-gaps/sparse-remainders.md) proves vanishing upper gaps for *unrounded real* binary sums for almost every base up to $\kappa$, in work on Komornik's question. We use its four-place spacing, two-path centering and maximal interior gap idea. We give the needed real argument below, with a short parameter-density proof of the small-remainder input. A small real remainder alone is insufficient for floors, since rounding a growing block can cost its whole length. The main new ingredient is an exact signed difference of **one** between rounded sums at arbitrarily late scales. We slide the base and multiplier together, keeping a high power fixed; this controls the variation of the rounding error, not its absolute size.

## 1. Sparse blocks and transversality

Work on a compact rectangle
$$
\sqrt2<a\le q\le b<\kappa,\qquad 0<A\le t\le B<\infty .
$$
A word $e_1,\ldots,e_L$ in $\{-1,0,1\}$ is sparse if distinct nonzero positions are at least four apart. Define
$$
P_e(q)=q-1-\sum_{i=1}^L e_i q^{-i}.
$$
For such a word, uniformly in its length, $P'_e(q)>1/5$ whenever $|P_e(q)|\le 1/16$ in the stated base range. Indeed
$$
qP'_e(q)+2P_e(q)=3q-2+\sum_i(i-2)e_i q^{-i}.
$$
The absolute value of the sum is at most
$$
\frac1{\sqrt2}\left(1+\sum_{k\ge1}(4k-1)4^{-k}\right)
=\frac{22}{9\sqrt2}.
$$
The first nonzero position costs at most $1/\sqrt2$ and the later ones have index at least $1+4k$, where $(i-2)2^{-i/2}$ is decreasing. This proves the bound. The derivatives also have an absolute upper bound by the geometric series.

**Greedy estimate.** For every sufficiently large $j$ and every $s>j$, there is a sparse word of length $L=s-j$ with
$$
\left|a_{s+1}-a_s-\sum_{i=1}^L e_i a_{s-i}\right|\le 16B b^j . \tag{1}
$$
With real powers instead of floors, the same construction gives a word of any length $L$ satisfying $|q^L P_e(q)|\le16$.

Here are the details. Normalize a partial difference after $i$ digits by $t q^{s-i}$, writing its value as $r$. Each further digit sends
$$
r\longmapsto qr-e_{i+1}+O((A a^j)^{-1}).
$$
The initial value is $q-1+O((A a^j)^{-1})$. Put
$$
c=(q+q^{-2})^{-1},\qquad M_0=qc.
$$
At a block boundary choose a zero if $|r|\le c$, and otherwise choose $\operatorname{sgn}(r)$ followed by three zeros. For unrounded powers the outer block sends $|r|$ with its initial sign factored out to $q^3(q|r|-1)$. At $|r|=c$ this is $-M_0$ and at $|r|=M_0$ it is strictly less than $M_0$ because $q^3(q-1)<2$. Also $q-1<M_0<1$. By compactness, choose a fixed small $\lambda>0$ with $M_0+\lambda<1$ and the outer upper endpoint still strictly less than $M_0+\lambda$ at $M_0+\lambda$. The inner branch has absolute output at most $M_0$. Thus $|r|\le M_0+\lambda$ at block boundaries is preserved for all large $j$ including the perturbations. Truncating a final block leaves $|r|\le16$ (even the bound $q<2$ suffices for the intermediate steps from $|r|<1$). The unrounded proof has zero errors and no lower-scale restriction. This proves (1).

## 2. Exact unit defects by a two-parameter slide

**Lemma.** For almost every pair in the rectangle, for every sufficiently large $j$ there are arbitrarily large $s>j$ and sparse words of length $s-j$ with
$$
a_{s+1}-a_s-\sum_{i=1}^{s-j} e_i a_{s-i}=1. \tag{2}
$$

Fix $j$ large and then let $s\to\infty$. Put $x=tq^s$ and $H=200(B+1)b^j$. For $|y|\le H$ use the change of parameters
$$
F_{s,y}(q,t)=(q',t'),\qquad q'=q+y/x,\qquad t'=x/(q')^s .
$$
For fixed $j$, the change tends uniformly to the identity on the rectangle. It is injective: in coordinates $(q,x)$ it is translation of $q$ by $y/x$ at fixed $x$. Its Jacobian determinant in the original coordinates is $(q/q')^s=1+o(1)$ uniformly, since $sH/x\to0$. For every measurable subset $E$ of the rectangle,
$$
\int_E\int_{-H}^{H}\mathbf1_{E^c}(F_{s,y}(q,t))\,dy\,dq\,dt\longrightarrow0. \tag{3}
$$
Indeed approximate $\mathbf1_E$ in $L^1(\mathbb R^2)$ by a continuous compactly supported function. The Jacobian bound controls the error after composition and uniform continuity handles the approximant. Complements are in the whole plane.

Under the slide, the real terms whose floors we use are
$$
f_i(y)=x(q+y/x)^{-i},\qquad i=-1,0,1,\dots,s-j.
$$
Here $f_0=x$ is constant. The variation of a low term is small even though the number of terms is unbounded. Fix $1<a_0<a$. For $i>0$ we have $|f_i'(y)|\le i a_0^{-i-1}$ once $s$ is sufficiently large, and $f_{-1}'=1$. Take $M=\lceil K j\rceil$ with $K$ so large, and $c_0>0$ so small, that
$$
H\sum_{i>M}i a_0^{-i-1}\ll e^{-c_0j}.
$$
If a floor with $i>M$ changes anywhere on the slide, then
$$
\|t q^{s-i}\|\le H i a_0^{-i-1}.
$$
For fixed $q$ the length of such a set of $t$ in $[A,B]$ is at most a constant times the right side, by counting integer cells ($q^{s-i}\ge1$). The union of these bad anchors has area $O(e^{-c_0j})$, uniformly for all sufficiently large $s$ at this $j$.

We also need a **uniform positive length** between consecutive jumps among the remaining nonconstant terms. For fixed $j$ and $0<\delta<1/4$, the upper limit as $s\to\infty$ of the area of anchors with two such jumps within $\delta$ is $O_j(\delta)$. To prove it, note that the derivatives are bounded by an absolute constant, so two jumps of the same term cannot be that close for small $\delta$. For distinct indices $i,k\in\{-1,1,\dots,M\}$ use a mesh of width at most $\delta$ and $O_j(1/\delta)$ points in $[-H,H]$. At some mesh point $y_*$, both corresponding values are within $O(\delta)$ of integers. Uniformly for this finite list,
$$
f_i(y_*)=tq^{s-i}-i q^{-i-1}y_*+O_j(1/x).
$$
For almost every fixed $q$, the pair $(tq^{s-i},tq^{s-k})$ modulo one with $t$ uniform on $[A,B]$ tends in law to Haar measure on the two-torus. Indeed $q^{k-i}$ is irrational outside a countable set, so integrating any nonconstant Fourier character gives a bound tending to zero, since its frequency in $t$ is a fixed nonzero constant times $q^s$. The added translations depend only on $q$ and the fixed mesh point. Integrating over $q$ by bounded convergence, the upper limiting area per pair and mesh point is $O_j(\delta^2)$. The union bound proves the assertion. Choose $\delta=\delta_j>0$ small enough to make this upper limiting loss at most $e^{-c_0j}$. Both exclusions are independent of any choice of sparse word.

At every remaining anchor take a word from (1), and keep **that same word** throughout the slide. The unrounded difference is $xP_e(q')$. At the anchor,
$$
|P_e(q)|\le (16B b^j+s+2)/x\longrightarrow0
$$
for fixed $j$. The derivative bounds of Section 1 therefore give
$$
\frac{d}{dy}\big(xP_e(q')\big)=P'_e(q')>1/5
$$
on the entire slide for large $s$, uniformly in the chosen word. The difference between the change of the rounded expression and the change of the unrounded expression is bounded by
$$
M+2+H\sum_{i>M} i a_0^{-i-1}.
$$
For the finitely many high terms this uses only variation of the fractional part by at most one; no lower floor jumps, so for the rest use their real variation. In view of (1), the rounded expression is below $-2$ at $-H$ and above $2$ at $H$ for all large $j$. This holds also for the respective one-sided limits, allowing a unit change at the ends. Its jumps have size at most one and distinct jump locations are separated by $\delta_j$. It must equal one on an open interval of length at least $\delta_j$. The location may depend on the anchor, but the lower length bound does not depend on $s$ or the word.

Let $E_{j,S}$ be the measurable set of pairs in the rectangle with no solution of (2) at any $s\ge S$. For each sufficiently large $s\ge S$, every nonexcluded anchor in $E_{j,S}$ therefore contributes at least $\delta_j$ to the inner integral in (3) for $E=E_{j,S}$. Taking $s\to\infty$ in (3) gives
$$
|E_{j,S}|\ll e^{-c_0j}
$$
with a constant independent of $S,j$. The small factor $\delta_j$ is fixed during this limit. Take the increasing union over $S$ and then apply Borel–Cantelli over $j$. This proves the lemma.

## 3. Steering the two paths

We detail the geometry needed to use (2). Let $R=1/(q-1)$ and
$$
B_*=\frac{q^{-1}}{1-q^{-4}}.
$$
We have $R-B_*>1$, equivalently $q^4<q^2+q+2$; this follows from $q^4<q^3+2$ and $q^2<q+1$. Choose $\eta>0$ small and $u$ such that
$$
R-B_*>1+2\eta,\qquad
\frac1{q+1}<u<\frac{R-B_*-2\eta}{q^2}.
$$
The second interval is nonempty since $q^2/(q+1)<1$.

For a target $z$, after selecting digits above position $p$, let $x_p$ denote the remaining amount divided by $tq^{p+1}$. In the real model (terms $tq^p$) choosing a digit $d=0,1$ sends $x_p$ to $qx_p-d$; with floors it sends $x_p$ to $qx_p-d+O(1/(tq^p))$. In the centered coordinate $Y=2x_p-R$, the two maps are therefore $Y\mapsto qY\pm1$ up to the stated type of error.

Suppose $|Y|\le u$ before places $s+1,s$. Use $10$ and $01$ respectively on two paths. At the following places $s-i$ for $1\le i\le L=s-j$ choose the two digits to have difference $-e_i$, keeping both equal when $e_i=0$. The difference of the two sums is then the expression in (2). In the unrounded model the normalized difference at the end, in units of $tq^j$, is $q^L P_e(q)$.

The **mean** $Y_0$ of the two centered coordinates after the initial two digits equals $q^2Y$ up to $O(1/(tq^j))$. In the next steps its changes are $Y_i=qY_{i-1}$ at a nonzero digit and $Y_i=qY_{i-1}\pm1$ at a zero, with the same uniform error bound; in the real model there are no errors. Define
$$
B_i=\sum_{\ell=i+1}^L |e_\ell|q^{i-\ell}.
$$
Then $B_i\le B_*$ by spacing and $qB_{i-1}=|e_i|+B_i$. We can maintain
$$
|Y_i|\le R-\eta-B_i. \tag{4}
$$
This holds initially by the choice of $u$. At nonzero digits the bound before rounding is $R-q\eta-B_i$. At zeros choose the common digit minimizing the ideal absolute value, giving at most $\max(1,R-q\eta-B_i)$. The slack is uniform in the word length, so the estimate also holds for floors when $j$ is sufficiently large. At the end $B_L=0$. If the absolute normalized difference is below $\eta/2$, the two final uncentered coordinates both lie in $[\eta/4,R-\eta/4]$. In particular this applies to (2) for large $j$.

## 4. A real finite-scale centering fact

To use an integer word at its **prescribed** indices we need a fixed-length preliminary steering step. Here is a proof of the real input, adapting the sparse-remainder argument cited above. Put
$$
P_m^*=\left\{\sum_{i=0}^{m-1} d_i q^i:d_i\in\{0,1\}\right\}.
$$
These finite sets have endpoints $0,R(q^m-1)$ and successive gaps at most one, by induction adjoining a translate by $q^m$ (the old maximum is at least $q^m-1$).

For almost every base under consideration there are sparse words with
$$
0<|q^L P_e(q)|\longrightarrow 0. \tag{5}
$$
Indeed, for each $q$ and each $L$ the real greedy estimate in Section 1 gives $|P_e(q)|\le16q^{-L}$. In an interval of radius $100 q^{-L}$ about an interior $q$, keeping these digits fixed, the derivative is bounded above by a constant and below by $1/5$ for large $L$. Hence $P_e$ has a zero in that interval with room to spare. For each fixed $0<\epsilon<1$ there is a subinterval of length $\gg\epsilon q^{-L}$ where $|q'^L P_e(q')|<\epsilon$, since $(q'/q)^L\to1$ uniformly there. By the Lebesgue density theorem the set avoiding all such subintervals for a given $\epsilon$ has measure zero. Take a countable sequence of $\epsilon$ tending to zero and exclude the countably many exact polynomial roots. This proves (5).

For these bases the supremum of gap lengths in the $P_m^*$ with both endpoints at distance at least $H$ from the boundary of the corresponding hull tends to zero as $H\to\infty$. To see this, suppose the decreasing limit is $D>0$. Choose $h>0$ with $R-2h>1$. Any $x\in[h,R-h]$ can be sent by at most $K$ real digits to $|2x-R|\le u$, with $K$ uniform in $x$. Indeed choosing the smaller absolute centered value sends $w=|2x-R|$ to $|qw-1|$, a uniform strict decrease on $[u,R-2h]$ if this interval is nonempty.

For a word from (5) let $r=q^L P_e(q)$ and take the largest integer $N$ with $q^{N+K}|r|\le D/2$. Then $N\to\infty$. Set $p=N+K+L+2$. Choose a gap of length $g\to D$ in some $P_m^*$ with midpoint $z$ so far from both boundaries that $m>p$ and a choice of the digits above the last $p$ places leaves a normalized remainder in $[h,R-h]$. Explicitly these higher sums divided by $q^p$ form $P_{m-p}^*$ with gaps at most one; the interval $[z/q^p-R+h,z/q^p-h]$ is inside its hull when both boundary distances are sufficiently large compared with $q^p$. Such gaps exist by the definition of $D$.

After $k\le K$ centering digits apply Section 3 in the real model with the chosen word. This leaves $\ell=N+K-k$ positions. In $P_\ell^*$ the two remaining targets are centers of empty open intervals of length $g$ (otherwise the original gap was hit). They are both in $q^\ell[\eta/4,R-\eta/4]$ and separated by
$$
D/(2q^{K+1})<q^\ell|r|\le D/2 .
$$
For all large $N$ the intervals overlap, giving an empty interval of length at least $g+D/(2q^{K+1})$. It is far from both ends, and the enclosing consecutive pair is also far from both ends since gaps are bounded by one. This contradicts the limiting supremum $D$.

In particular, for almost every such $q$, given the above $h,u$, one can choose a **fixed** $k$ so that every $x\in[h,R-h]$ admits a real word of exactly $k$ digits leaving $|2x_{\rm end}-R|<u/2$. Indeed approximate $q^k x-R/2$ by a point of $P_k^*$ within $u/4$; the targets recede uniformly from the ends as $k\to\infty$.

## 5. Maximal recurrent integer gaps

Take a pair satisfying both the lemma of Section 2 and the centering conclusion of Section 4. It suffices to prove completeness of every sufficiently late tail. Fix a start $J$ beyond which the terms are positive, strictly increasing and have successive ratios less than two. Let $S_{J,m}$ be the subset sums using $J,\ldots,m$. All successive gaps are bounded by $a_J$: inductively the total through index $i$ is at least $2a_i-a_J$, since $a_i<2a_{i-1}$, so the next translate creates no larger gap. The same bound with the corresponding first term works for every later start.

If the tail is incomplete then a gap of length at least two occurs arbitrarily far from both boundaries of these finite sumsets. Indeed take arbitrarily large missed integers and then $m$ large enough to put them deep inside the hull. The integer gap lengths are bounded, so choose the largest $g\ge2$ that occurs with both boundary distances arbitrarily large.

Let $j>J$ tend to infinity through the scales in (2), and for each choose $s$ and its signed word. Use the fixed $k$ from Section 4, and put $p=s+k+2$. Choose an occurrence of the gap $g$ with midpoint $z$ so far from both boundaries of $S_{J,m}$ that $m\ge p$ and the high digits $p,\ldots,m$ can be chosen to leave a remainder in $tq^p[h,R-h]$. Indeed those high sums have gaps at most $a_p\le tq^p$; the target interval of length $(R-2h)tq^p$ lies inside their hull when the boundary distances are large compared to $tq^p$, since the total of the lower terms is at most $Rtq^p$.

Now use **exactly** $k$ more digits in positions $s+2,\ldots,s+k+1$. The normalized endpoint differs from the real steering endpoint by at most $k/(tq^{s+2})$ in the uncentered coordinate, because the total rounding cost on these positions is at most $k$. Thus $|Y|\le u$ before positions $s+1,s$. The two paths of Section 3 use the same higher choices, then the prescribed signed word, and leave **the same unused positions** $J,\ldots,j-1$. Their remaining targets are in $tq^j[\eta/4,R-\eta/4]$ and differ by exactly one.

Each remaining target is the center of an empty open interval of length $g$ in $S_{J,j-1}$: any point inside, combined with the digits on that path, would lie in the original gap. As $g\ge2$, these intervals overlap to give an empty open interval of length $g+1$. Both boundary distances tend to infinity, since $\max S_{J,j-1}=Rtq^j+O_{q,t,J}(j)$ and $j\to\infty$. The enclosing gap has length at least $g+1$ and still recedes from the boundaries by the uniform gap bound. Some such integer length therefore recurs arbitrarily far inside, contradicting the choice of $g$.

This proves completeness for every such $J$ simultaneously. Every finite deletion leaves one such tail, proving the theorem after a countable exhaustion by compact rectangles. $\square$


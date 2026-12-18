# Bailey derangements in every Desarguesian affine plane: the characteristic-two construction

Research draft, 18 December 2026. Proof checked independently internally; not externally refereed.

**Theorem.** Let $q>2$ be any prime power. Assign to every point $p$ of $\mathrm{AG}(2,q)$ a permutation $\pi_p$ of its $q+1$ parallel classes, so that $\pi_p$ has no fixed point, and on any affine line in class $c$ the $q$ values $\pi_p(c)$ are distinct. In particular the affine-plane unordered array orders to a resolvable $(q+1)\times q^2$ triple array on $q(q+1)$ symbols. The new scope treated by the construction is the general characteristic-two family; $q=4,8$ were already known as individual cases.

**Exact target and prior.** This is the Desarguesian case of [Rosemary Bailey’s problem, Cameron’s list no. 38](https://cameroncounts.github.io/web/QM/oldprob.html), originally phrased for arbitrary affine planes and still listed in [the 2025 Emléktábla problems, p. 18](https://users.renyi.hu/~emlektab/emlektabla6problems.pdf#page=18). It answers all of [Gordeev–Öhman, *Resolvable Triple Arrays*, EJC 33(2), P2.35, Conjecture 54](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v33i2p35/pdf#page=32): Problems 49 and 52 should have solutions for $\mathrm{AG}(2,q)$ for every prime power $q>2$ (Conjecture 9.1/Problems 8.7 and 8.10 in [arXiv:2512.08681v2](https://arxiv.org/pdf/2512.08681v2#page=22)). This does not assert the all-affine-plane version nor the general Agrawal conjectures 14 and 18. [S. and B. Bagchi, arXiv:2607.20275v3 §§1–2](https://arxiv.org/pdf/2607.20275v3#page=7), first posted July 2026, already proved the odd-order case for projective planes admitting an oval (with a prescribed oval point), in particular all odd Galois planes. Their November revision explicitly leaves the characteristic-two family open, crediting known examples at $q=4,8$. Section 3 below is an alternative proof of their known Desarguesian case. Targeted primary searches by exact titles, author/problem numbers, and characteristic-two affine-plane array construction, and title/keyword default-branch searches in the two project catalogs, found no general characteristic-two overlap; this is not an exhaustive priority claim.

## 1. Linewise cycle switches

Write affine points $(t,y)\in F^2$ for $F=\mathbb F_q$. Let $D=F\cup\{\infty\}$ be the directions: $c\in F$ has lines $y=ct+b$, and $\infty$ has the verticals. We use permutations $\sigma_c:D\to D$ indexed by $c\in D$ with these properties:
- $\sigma_\infty(t)=t$, $\sigma_c(\infty)=c$, and $\sigma_c(c)=\infty$ for finite $c$.
- For each $t\in D$, the values $\sigma_c(t)$ as $c\in D$ also form a permutation.

The base assignment at any point $(t,y)$ uses the row $\pi_{(t,y)}(c)=\sigma_c(t)$. It is a derangement since $t\ne\infty$ and column $c$ already takes the value $c$ at $\infty$. It is correct on every nonvertical line (which runs through all finite $t$ once), but has constant value $t$ on vertical $t$ in direction $\infty$.

Select one marked point in each vertical $t$ for each finite $c\ne t$, with these $q-1$ marks distinct within that vertical. At its mark for $c$, switch the outputs at inputs $c$ and $\infty$. The new output at $c$ is $t\ne c$, and the new output at $\infty$ is finite because $t\ne c$. Thus every row still is a derangement. On vertical $t$ its $\infty$-outputs are $t$ at the single unmarked point, and all $\sigma_c(t)$ for finite $c\ne t$ at the marks, exactly $F$.

It remains to check each finite slope $c$. For a line $L$ of this slope, let $S\subset F$ be the set of first coordinates on $L$ where the mark is for $c$. At such points the old slope-$c$ outputs form the multiset $\sigma_c(S)$, now replaced by $S$. Thus the line condition persists if $S$ is a union of cycles of $\sigma_c$. It suffices, for each cycle contained in $F$, to put all its marks on some one line of slope $c$; distinct cycles may use the same line.

## 2. Characteristic two

Let $q\ge 8$ be a power of two. Choose $\alpha\in F\setminus\{0,1\}$ satisfying $\Delta=\alpha(\alpha+1)\ne1$; at most two more elements are forbidden. Let $r=\alpha/(\alpha+1)$. Define $\sigma_\infty$ to be the identity and define finite columns by:
- For $c\ne0$, exchange $\infty$ and $c$, use the three-cycle $0\longmapsto\alpha c\longmapsto(\alpha+1)c\longmapsto0$, and pair all remaining $t$ by $t\leftrightarrow t+c$. Both the omitted pair $\{0,c\}$ and the pair $\{\alpha c,(\alpha+1)c\}$ are stable under addition of $c$, so these are disjoint cycles.
- For $c=0$, exchange $\infty$ and $0$, and send each nonzero $t$ to $rt$.

These columns are permutations and the row at $\infty$ is the identity. At $t=0$ the outputs in the nonzero columns are $\alpha c$, so all nonzero field elements occur, with $0,\infty$ supplied by columns $\infty,0$. At a fixed $t\ne0$, temporarily use the outputs $t+c$ over all nonzero $c$; these are all of $F$ except $t$. In column $c=t$ replace $0$ by $\infty$; in column $c=t/(\alpha+1)$ replace $rt$ by $0$; in every other nonzero column there is no change, including $c=t/\alpha$ where the middle step of the three-cycle still equals addition of $c$. Adjoin $rt$ from column $0$ and $t$ from column $\infty$. This gives the second template property, including all exceptional rows.

Mark for each $c\ne t$ by the following rule:
\[
y(t,c)=
\begin{cases}
0,&c=0,\quad t\ne0,\\
(1+\Delta)c^2,&t=0,\quad c\ne0,\\
t^2+c^2,&t\ne0,\quad c\ne0,t.
\end{cases}
\]
On vertical zero the marks are distinct since $1+\Delta\ne0$ and squaring is a bijection. On any other vertical, the nonzero-slope marks $t^2+c^2$ are different and none is zero (since $c\ne t$); mark $0$ can therefore be added independently for slope $0$.

For $c=0$ all its marked coordinates lie on the horizontal $y=0$. For $c\ne0$, the intercept of the mark at an ordinary pair member $t$ is $t^2+c^2+ct$. Replacing $t$ by $t+c$ does not change this value. In the three-cycle, the two nonzero members both satisfy $t^2+ct=\Delta c^2$, so the common intercept is $(1+\Delta)c^2$, exactly the intercept of the exceptional mark at $t=0$. All cycles meet the sufficient condition in §1. This yields the desired permutations for every $q=2^m$, $m\ge3$.

The isolated $q=4$ case is already in [Gordeev–Öhman Table 3](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v33i2p35/pdf#page=23) and Table 4 and is credited to them. For a self-contained check, use $F=\mathbb F_2[w]/(w^2+w+1)$ with $0,1,w,1+w$ encoded $0,1,2,3$ and $\infty=4$. In order of $(t,y)$, first $t$ and then $y$ increasing in these codes, the permutations (output order $0,1,2,3,4$) can be:
\[
\begin{array}{llll}
10342&10423&12340&20341\\
32410&32401&34102&14023\\
20143&43102&43120&43021\\
42310&23401&24013&34012
\end{array}
\]
These entries were generated by a direct finite backtrack, independently of their data. The adjacent replay checks all 20 lines and all 16 derangements.

## 3. Odd characteristic, an alternate proof of known scope

For each finite $c$, exchange $\infty$ and $c$ and send every other $t$ to $2c-t$. These columns are permutations. For finite $t$ the output from column $c=t$ is $\infty$ and the outputs from all $c\ne t$ in $F$ are the field elements except $t$; column $\infty$ supplies $t$. The row at $\infty$ is the identity.

In vertical $t$ mark the point $y(t,c)=t^2/2+2c$ for every finite $c\ne t$. These are distinct. In a finite cycle $t\leftrightarrow u=2c-t$, the difference of heights is $(u^2-t^2)/2=c(u-t)$, so both marks are on one line of slope $c$. Apply §1. This is only a second proof of the Desarguesian scope already known from Bagchi–Bagchi.

## 4. Array and replay

Index columns by points and rows by directions. Put the line of slope $c$ through $p$ in row $\pi_p(c)$ of column $p$. Each column contains one line of every slope, and each row contains every line not parallel to its row index exactly once: in a line of slope $c$, its $q$ points assign that line every row other than $c$. This produces the required unordered marginals, replication $q$, row–row intersection $q(q-1)$, row–column intersection $q$, and column–column intersection $1$. The symbol occurrence blocks on the column set are the affine lines, resolved into parallel classes. This is the direct conversion in Gordeev–Öhman Proposition 50, and their following hypergraph equivalence also yields Problem 52. The $q=2$ exception in their Corollary 51 follows already because two points cannot carry the same permutation (apply the line joining them), whereas there are only two different derangements on three symbols.

The companion executable `bailey-desarguesian-affine-plane-derangements-verify.js` exhaustively checks every point and every affine line in ten fixtures, $q=3,4,5,7,8,9,11,16,32,64$, for a total of 5,900 lines. It is a check of the formulas, not the proof of the infinite range.

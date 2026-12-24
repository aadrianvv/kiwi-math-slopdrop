# A uniformly bounded orthonormal basis admitting absolute convergence after a change of variable

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../../review/reports/r456.md). This is not peer review or formal verification.

Proposed proof, not externally reviewed.

Identify the circle with $[0,1)$ with Lebesgue measure. For a complete orthonormal system $\Phi=(\phi_n)$ of $L^2$ set
$$
\|g\|_{A_\Phi}=\sum_n |\langle g,\phi_n\rangle|.
$$

**Theorem.** There is a single uniformly bounded complete real orthonormal system $\Phi$, consisting of finite dyadic step functions, with the following property. For every **countable family** of continuous complex-valued functions $f_i$ on the circle there exists **one** increasing homeomorphism $h:[0,1]\to[0,1]$ fixing both ends such that
$$
\|f_i\circ h\|_{A_\Phi}<\infty\qquad\text{for every }i.
$$
In particular the expansions converge absolutely and uniformly. For a finite list of $d$ real functions one may arrange
$$
\|f_i\circ h\|_{A_\Phi}\le C d\|f_i\|_\infty\qquad (1\le i\le d).
$$
Here $C$ is absolute. On the other hand there is a **compact** family of continuous real functions for which no uniformly bounded complete orthonormal system and no common homeomorphism can have this property.

**Source.** [A. M. Olevskiĭ, *Modifications of functions and Fourier series*, Russian Math. Surveys 40:3 (1985), §6, item 3, p.219](https://www.mathnet.ru/links/34fd23744b0aa966c85e0e75a4b9fe9e/rm2650_eng.pdf#page=39) ([journal record](https://www.mathnet.ru/eng/rm2650), [Russian p.190](https://www.mathnet.ru/php/getFT.phtml?jrnid=rm&option_lang=rus&paperid=2650&what=fullt#page=34)) notes that Kashin's result yields the single-function property for the **unbounded** Haar system, and asks for a uniformly bounded complete system. The system constructed below is not the ordinary trigonometric or Walsh system. We use classical orthogonal mixing by the discrete Haar (Olevskiĭ) matrix; compare [M. Nielsen, *An example of an almost greedy uniformly bounded orthonormal basis for* $L_p([0,1])$, pp.3–4](https://arxiv.org/pdf/math/0611890#page=3). The point is to prepare a countable list of short transition patterns of arbitrarily large combinatorial complexity with a cost depending on the number of simultaneous functions, not on the number of transitions.

## 1. Transition patterns and the basis

Use half-open intervals, and call an endpoint dyadic if it is a dyadic rational. A pattern consists of:

* finitely many distinct dyadic cuts in $(0,1)$;
* a prescribed positive number of slots immediately to the left and immediately to the right of each cut, in order, $m$ slots in total;
* a rational $m\times d$ matrix $A$ with entries in $[-1,1]$, prescribing $d$ real lists of values on the slots.

A realization places a small window about each cut, partitioned into the prescribed consecutive slots $E_s$ on the two sides of the cut, with all endpoints dyadic and all windows disjoint. Let $t=\sum_s |E_s|$. Put
$$
G_i=\sum_{s=1}^m A_{si}\mathbf1_{E_s}.
$$

**Pattern lemma.** One uniformly bounded complete system $\Phi$ as above affords every such pattern realizations with arbitrarily small $t>0$ and
$$
\|G_i\|_{A_\Phi}\le C d,\qquad
\|\mathbf1_{E_s}\|_{A_\Phi}\le C m.
\tag{1}
$$
Every dyadic step function has finite expansion in $\Phi$.

**Choice of lengths.** Put $r=\operatorname{rank}A$. For $r>0$, select $r$ independent columns and let $a_s\in\mathbb R^r$ be the vector in row $s$ restricted to these columns. We use the elementary determinant-optimal design argument. Choose probability weights $p_s$ maximizing
$$
\det M,\qquad M=\sum_s p_s a_s a_s^\top.
$$
A maximizer exists by compactness and is positive definite at the matrix level since the rows span. Differentiating $\log\det((1-u)M+u a_s a_s^\top)$ at $u=0$ from the right gives $a_s^\top M^{-1}a_s-r\le0$. Choose rational probability weights $q_s$ approximating $\tfrac12(p_s+1/m)$ so closely that $q_s\ge1/(4m)$ and
$$
\sum_s q_s a_s a_s^\top\succeq M/4
$$
in positive semidefinite order. This is possible by continuity since at the unrounded weights the difference from $M/4$ is positive definite. For $r=0$ take uniform weights.

Give slot $s$ length $t q_s$, with $t$ the common denominator times $2^{-k}$ for sufficiently large $k$. This makes all lengths dyadic and as small as desired. Starting at each fixed cut place the prescribed slots outwards on its two sides. For $k$ large this gives disjoint windows in $(0,1)$.

Let $V$ be the span of the $G_i$ and $W$ the span of all the slot indicators. Each real $g\in V$ for $r>0$ has values $a_s^\top x$ on the slots for some $x\in\mathbb R^r$. Hence
$$
|a_s^\top x|^2\le(a_s^\top M^{-1}a_s)(x^\top Mx)
\le 4r\sum_j q_j |a_j^\top x|^2.
$$
For elements of $W$ use just the minimum slot length. Thus
$$
\|g\|_\infty\le 2\sqrt{r/t}\,\|g\|_2\quad(g\in V),
\qquad
\|g\|_\infty\le 2\sqrt{m/t}\,\|g\|_2\quad(g\in W).
\tag{2}
$$

**Finite extensions.** We use the real Walsh basis $w_0,w_1,\ldots$ with $w_0=1$ and each $w_n$ the product of the Rademacher signs corresponding to the ones in the binary expansion of $n$, starting with the first binary digit of the argument for the lowest bit. Take the terminating expansion at dyadic points. For $L$ a power of two, the first $L$ Walsh functions are an orthonormal basis of the space $\mathcal D_L$ of functions constant on the $L$ equal dyadic intervals: orthogonality follows from independent fair digits, then use dimension. Write $P_L$ for averaging on those intervals, the orthogonal projection onto $\mathcal D_L$.

Begin with $1$. Suppose the system already constructed spans $\mathcal D_L$, with $L$ a power of two and all basis elements bounded by $5$. For the next pattern choose $t$ so small that $Lt\le1/4$. For $g\in W$,
$$
\|P_Lg\|_2\le\sqrt L\,\|g\|_1\le\sqrt{Lt}\,\|g\|_2.
$$
Consequently $Q=I-P_L$ is injective on $W$ with $\|Qg\|_2\ge\|g\|_2/2$ and $\|Qg\|_\infty\le2\|g\|_\infty$. Choose a power of two $D>L$ such that $W\subset\mathcal D_D$. Choose a real orthonormal basis of $\mathcal D_D\ominus\mathcal D_L$ adapted first to $QV$, then to $QW$: its first $r$ directions span $QV$ and its first $m$ span $QW$. By (2) each of the first $r$ directions has supremum norm at most $C\sqrt{r/t}$ and each of the first $m$ at most $C\sqrt{m/t}$.

For **each** direction $v$ of this finite basis, let $M$ be the least power of two with $M\ge\|v\|_\infty^2$; use a fresh disjoint group of $M-1$ unused Walsh functions with indices $\ge D$. Mix $v$ and these helpers by an orthogonal matrix of order $M$ with constant first column $M^{-1/2}$: the remaining columns are the normalized step differences on the dyadic subblocks of $\{1,\ldots,M\}$ (zero outside a block, opposite signs on its halves). In each row the absolute sum of the latter entries is
$\sum_{j=1}^{\log_2 M}2^{-j/2}<3$.
This gives $M$ orthonormal output functions, each bounded by $1+3\le5$. The case $M=1$ uses no helpers. Use the helper indices consecutively from $D$ onward, then fill any remaining indices with untouched Walsh functions up to the next power-of-two dimension $L'\ge D$. Together with the old system this spans $\mathcal D_{L'}$ and leaves every old element fixed.

For $g\in W$ the helpers have zero inner product with $g$. A direction $v$ therefore contributes exactly
$$
\sqrt M\,|\langle Qg,v\rangle|\le\sqrt{2}\,\|v\|_\infty|\langle Qg,v\rangle|
$$
to the coefficient sum in its group. Each $G_i$ has $L^2$ norm at most $\sqrt t$ and uses only the first $r$ directions, so the new groups contribute at most $C\sqrt{r/t}\sqrt r\,\sqrt t=C r$, with zero contribution for $r=0$. Each slot indicator similarly costs at most $C\sqrt{m/t}\sqrt m\,\sqrt t=Cm$. The old elements contribute at most $5Lt$ to either estimate. All future elements are perpendicular to $\mathcal D_{L'}$.

There are only countably many patterns. List each infinitely often, requiring $t\to0$, and use the extension just proved. The increasing dyadic spaces exhaust all dyadic step functions, which are dense in $L^2$. This proves the lemma.

**Exact real values.** In (1) the $m\times d$ table of desired entries can actually be arbitrary real numbers in $[-1,1]$. Round each entry within $m^{-3}$ to a rational in that interval and use the rounded pattern to place the slots. On these very slots the exact real functions differ by sums of $m$ indicators with multipliers at most $m^{-3}$ in absolute value. This costs at most $C/m$ by (1). Thus the same bound $C d$ holds without any countability restriction on the desired values. It is essential that the slots may be chosen *after* the table is specified.

## 2. A common homeomorphism

First consider a sequence of real continuous functions $f_1,f_2,\ldots$. At each stage keep a finite partition into consecutive dyadic-endpoint cells, with a marked domain point $x_a$ in each cell and a corresponding image point $y_a$. Both lists are strictly increasing from $0$ to $1$. The domain marks are in the interiors of their cells except for the first and last marks, which are $0$ and $1$ (using the closed right endpoint for this last mark). The marks can always be taken dyadic on the domain side. Once paired, they are never moved or removed.

The step approximation for $f_i$ has the constant value $f_i(y_a)$ on cell $a$. Start with the cut $1/2$ and only the endpoint marks. Let $\delta_j=2^{-j}$ for $j\ge0$. After stage $j$ the requirement is that every $f_i$, $i\le j$, have oscillation at most $\delta_j$ on each interval between consecutive image marks. At stage $j$ the first $j$ functions are active. No estimate on earlier stages is needed for the newly active function.

Fix enumerations of countable bases of open subintervals of $(0,1)$ on both sides. Perform these two operations at stage $j$.

**Domain insertion.** Choose a new dyadic mark in the $j$-th domain open interval, avoiding all marks and cuts. Split its cell at a dyadic point strictly between this new mark and the old one. Pair the new mark with an image point strictly between the old mark's image and the appropriate neighboring image, arbitrarily close to the former. The step approximation changes only on the new subcell, a fixed dyadic-endpoint interval whose indicator has finite $A_\Phi$ norm. By continuity we can make the change cost at most $\delta_j$ for *each* active function. This split cannot increase the oscillation between consecutive image marks.

**Simultaneous insertion at the cuts.** In every gap between neighboring image marks insert a finite increasing list of at least two new points. Include a point of the $j$-th image open interval in the overall list. By uniform continuity we can make the oscillations on all resulting subintervals at most $\delta_j$ for all active functions. This choice is on the image side only.

For every gap, the corresponding domain cells meet at an old dyadic cut. We will place one slot for each new image point, in the same order, in a short window about that cut. Put the first slot to its left and all the others to its right. Before placement we thus know the old cell for each slot $s$ and the old image mark $y_{\rm old}(s)$ belonging to that cell. With $y_{\rm new}(s)$ the new image point, prescribe the table
$$
A_{si}=\frac{f_i(y_{\rm new}(s))-f_i(y_{\rm old}(s))}{b_i},\qquad
b_i=\begin{cases}
\delta_{j-1},&i<j,\\
1+2\|f_j\|_\infty,&i=j.
\end{cases}
$$
Its entries have absolute value at most one by the preceding oscillation bound for the old functions. Apply the exact-real pattern lemma with $d=j$, choosing the total width so small that the windows avoid every old domain mark and leave a nonempty interval around each interior mark within its old cell. Each shortened old cell keeps its mark; each slot is a new cell, with an interior dyadic mark paired to its assigned image point.

The change of the $i$-th step function is exactly $b_i$ times the realized pattern column, and costs at most $Cj b_i$. No error is passed to later stages. The marks preserve order and satisfy the new oscillation requirement.

**Limit.** Both marked sets become dense by construction. Their increasing bijection extends to an increasing homeomorphism $h$ of $[0,1]$ fixing both ends: the extension by suprema can have no jump by image density and no constant interval by domain density and strict order on marks. On an interval between consecutive marks of stage $j$, the step approximation uses one of the two endpoint image values. Thus for $j\ge i$ it differs uniformly from $f_i\circ h$ by at most $\delta_j$. The endpoint interpretation on the circle agrees since $f_i(0)=f_i(1)$.

For a fixed $i$, each individual step approximation has finite expansion; after stage $i$ the total cost of changes is at most
$$
\sum_{j>i}(\delta_j+Cj\delta_{j-1})<\infty.
$$
The coefficient sums for $f_i\circ h$ are therefore finite, by uniform convergence and lower semicontinuity of the coefficient sum. Moreover, summing the finite expansions of the changes shows equality of the resulting absolutely and uniformly convergent expansions with the continuous targets everywhere, since the chosen right-continuous representatives realize all dyadic step identities pointwise on $[0,1)$. Applying the construction to the real and imaginary parts gives the complex statement.

For a fixed finite family, first normalize every nonzero function to supremum norm $1$. Activate all $d$ functions from the start, using oscillation thresholds $2\delta_j$ and $b_i=2\delta_{j-1}$ for all $i$ at stage $j$. The initial step function is a constant of modulus at most $1$, since the endpoint values agree. The resulting bound is $1+\sum_{j\ge1}(\delta_j+C d\delta_{j-1})\le C'd$, giving the stated estimate by scaling.

## 3. Compact families need not work

For each $j\ge1$ take $m_j=2^{4j}$ continuous real triangular bumps $u_{jk}$ of height $1$ supported on intervals with disjoint closures across **all** indices. Let $\rho_j=2^{-j}$. The family
$$
\mathcal K=\left\{\sum_{j\ge1}\rho_j\sum_{k=1}^{m_j}\sigma_{jk}u_{jk}:\ \sigma_{jk}\in\{-1,1\}\right\}
$$
is compact in the uniform norm, being a continuous image of the compact sign product by uniform tail control.

Suppose some homeomorphism $h$ and some uniformly bounded complete orthonormal system $\Psi$ worked for all of $\mathcal K$. Write $B=\sup_n\|\psi_n\|_\infty$. The coefficient norm after composition is lower semicontinuous on the sign product, so by Baire some nonempty cylinder has a uniform bound $M$. For every sufficiently late $j$, taking half the difference of two sign arrays in that cylinder differing only on block $j$ gives
$$
\left\|\rho_j\sum_k\sigma_{jk}(u_{jk}\circ h)\right\|_{A_\Psi}\le M
$$
for every sign choice there. Put $a_{kn}=\langle u_{jk}\circ h,\psi_n\rangle$. Each individual bump has $\sum_n|a_{kn}|\ge1/B$ by completeness and the essential supremum bound on an absolutely summable expansion. Taking expectations over independent signs, Khintchine's inequality gives
$$
M\ge c\rho_j\sum_n\left(\sum_k|a_{kn}|^2\right)^{1/2}
\ge\frac{c\rho_j}{\sqrt{m_j}}\sum_{k,n}|a_{kn}|
\ge\frac{c\rho_j\sqrt{m_j}}{B}.
$$
For instance the first inequality follows by interpolating the second and fourth moments of each signed sum, the latter bounded by three times the square of the second. This diverges with $j$, a contradiction.

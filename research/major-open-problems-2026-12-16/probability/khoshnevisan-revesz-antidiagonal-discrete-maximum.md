# Discrete antidiagonals attain the full logarithmic zero-count exponent

In [Khoshnevisan–Révész, *Zeros of a two-parameter random walk*, §4 Question 2 and (4.2), author-final PDF p. 17](https://www.math.utah.edu/~davar/PPT/ZERO2PARWALK/Version8.pdf#page=17), the authors ask whether their antidiagonal zeros have an almost-sure limsup logarithmic exponent strictly between zero and infinity, and state the upper exponent 1. We prove that the exponent is **exactly 1**. The quantitative lower bound below is of order \(\log n/\log\log n\), rather than merely some power of \(\log n\). It does not identify the sharp coefficient of \(\log n/\log\log n\).

Let \(S(i,j)=\sum_{x\le i,y\le j}\xi_{x,y}\) for independent symmetric \(\{\pm1\}\) signs at positive integer pairs. Put \(D_n^\circ=\sum_{1\le i<n}{\bf1}_{\{S(i,n-i)=0\}}\) and use \(\log(D_n^\circ\vee1)\). Including the axis endpoint as in the printed sum adds one if \(S(i,0)=0\); both conventions have the same limits here.

**Theorem.** Almost surely,
\[
 \limsup_{n\to\infty}\frac{\log(D_n^\circ\vee1)}{\log\log n}=1,
 \qquad
 1\le \limsup_{\substack{n\to\infty\\n\ {\rm even}}}
       \frac{D_n^\circ\log\log n}{\log n}\le 4 .
 \tag{1}
\]
The rightmost upper bound is included only to make the logarithmic scale self-contained. No conclusion about the original displayed (4.3) is used.

## 1. Independent hidden shifts in distinct cells

Suppose an old square \([1,H]^2\) is exposed. Choose a large \(N\) with \(H^2=o(N)\) (the estimates below are uniform, for example whenever \(H^2\le N/100\)). Fix \(0<\delta<1/2\), let \(m=4\lfloor N^\delta/4\rfloor\) and \(U=\lfloor N/m\rfloor\). Partition the bulk square of cells with labels \(U\le b,c<2U\) into cells
\[
B_{b,c}=(bm,(b+1)m]\times(cm,(c+1)m]\cap\mathbb Z^2.
\]
Within each cell pair each of its first \(m/4\) row indices with the row \(3m/4\) later, and analogously for columns. Each ordered choice of a row pair and a column pair gives a four-entry block; these \((m/4)^2\) blocks are disjoint. Expose all other entries and for each four-entry block expose its full pattern **unless** it is one of the two alternating checkerboards; in that case expose only that fact. An alternating block has probability \(1/8\), and its orientation is still an independent fair sign. For the whole stage make this exposure inside \([1,2Um]^2\), including all entries outside these cells, and let \(\mathcal E\) be the exposed information, including the old square.

Changing an alternating orientation changes a cumulative rectangular sum only when its two coordinates each lie between the paired indices, because a full paired row or column sums to zero within the block. The effect is therefore confined to its own cell, and at every site in the core
\[
 [bm+m/4,bm+3m/4]\times[cm+m/4,cm+3m/4]
\]
each alternating block contributes the same hidden sign (in the lower-left convention). Hence at a core site \(z\) in \(B\) we have exactly
\[
 S(z)=C_z+Y_B,\qquad
 Y_B=\sum_{l=1}^{T_B}\epsilon_{B,l},
 \tag{2}
\]
where \(C_z\) and \(T_B\) are public, and all \(\epsilon_{B,l}\) are independent symmetric signs conditional on \(\mathcal E\). At all other candidate cells the hidden block's contribution is zero. In particular there is no conditional decorrelation approximation in (2). The number \(T_B\) is binomial with \((m/4)^2\) trials of success probability \(1/8\), independent of the old square. For a fixed small \(a_0>0\), the union of \(T_B<a_0m^2\) over all these cells has conditional probability \(O((N/m)^2 e^{-\kappa m^2})=o(1)\). Always \(T_B\le m^2\).

Use every central antidiagonal \(n=hm\) with integer \(h\) between \(\lceil 5U/2\rceil\) and \(\lfloor 7U/2\rfloor\). Its assigned cells are exactly the \(B_{b,c}\) with \(b+c+1=h\), and its candidate sites in such a cell are
\[
 (bm+r,\,cm+m-r),\qquad m/4\le r\le3m/4,\quad r\ {\rm even}.
\]
Thus all coordinates are even, each such line has \(\Theta(U)\) cells and \(\Theta(N)\) candidates, and there are \(\Theta(U)\) lines; all constants are absolute. No cell is assigned to two lines. All sites are in the bulk and have even rectangle size, so in (2) \(C_z\) has the parity of \(T_B\). There is no parity obstruction to \(Y_B=-C_z\).

## 2. A positive fraction of public-good lines with positive probability

Fix one test line \(n\), and write \(X_B\) for the number of its candidates in \(B\) with \(|C_z|\le m\), and \(X=\sum_B X_B\). All expectations in this section can be conditioned on *any realization of the old square*. The one-point bounds, uniformly in a bulk candidate \(z\), are
\[
 c\,m/N\le \mathbb P(|C_z|\le m\mid\text{old})\le C\,m/N.
 \tag{3}
\]
To see this condition further on the raw entries of its own cell. Then \(C_z\) is an annealed sum of fresh independent signs outside that cell and the old square, plus a fixed shift of size at most \(H^2+m^2\): the subtraction of the hidden orientations affects only the candidate's own cell, and the remaining contribution from that cell is a sum of at most \(m^2\) entries. The fresh area is \(\Theta(N^2)\); the shift is \(O(N)\) in our range. The elementary binomial local limit bound is \(O(1/N)\) at every lattice position and \(\Omega(1/N)\) for eligible positions of magnitude \(O(N)\). The interval of width \(2m\) contains \(\Theta(m)\) eligible positions, proving (3).

For distinct candidates \(z=(i,n-i),z'=(i',n-i')\), set \(d=|i-i'|\ge1\). Condition on the old square and on all raw entries in both candidate cells (only one if they coincide). The remaining prefix rectangles have a common piece with \(\Theta(N^2)\) entries and two disjoint exclusive pieces each of size at least \(cNd\): originally the two exclusive sizes are \(d\) times a bulk coordinate, the old square is common, and the deletion costs at most \(2m^2=o(N)\). Write the two values as fixed shifts plus \(A+B,A+C\) with independent sums \(A,B,C\) from these pieces. Conditional on \(C\), restricting the second value to \([-m,m]\) has probability at most \(Cm/N\) over \(A\). Then conditional on \(A,C\), restricting the first to this interval has probability at most \(Cm/\sqrt{Nd}\) over \(B\); requiring exact equality with the second instead has probability at most \(C/\sqrt{Nd}\). Here the absolute maximal binomial point bound suffices, with no restriction on the fixed shifts. Consequently, still uniformly conditional on old,
\[
 \begin{split}
 \mathbb P(|C_z|,|C_{z'}|\le m\mid\text{old})
   &\le C m^2/(N\sqrt{Nd}),\\
 \mathbb P(|C_{z'}|\le m,\ C_z=C_{z'}\mid\text{old})
   &\le C m/(N\sqrt{Nd}).
 \end{split}
 \tag{4}
\]
This conditional verification is valid although the raw orientations in other cells were not publicly exposed: they have zero effect on either site's partial sum unless it is that site's own cell, by the support calculation in §1.

There are at most \(CN\) candidate pairs on a line at each \(d\), and within one cell only \(d\le m\) occurs. Thus (3) and (4) yield
\[
 \mathbb E X\ge c m,\quad \mathbb E X^2\le C m^2,\quad
 \mathbb E\sum_B X_B^2/m^2\le C(m^{-1}+\sqrt{m/N}).
 \tag{5}
\]
Moreover the expected total number of same-value near pairs within the same cell is at most \(Cm\sqrt{m/N}=o(m)\). In each cell let \(d_B\) count distinct eligible values of \(C_z\) in \([-m,m]\); the difference \(X_B-d_B\) is bounded by the number of these pairs. Paley–Zygmund on \(X\) and Markov on the two small errors show that some constants \(c_1,p_1>0\) work as follows: with probability at least \(p_1\) for each fixed test line, uniformly in the realization of the old square, the following public events hold:
\[
 \sum_B d_B\ge c_1m,\qquad
 \max_B X_B/m\le b_N,\qquad
 T_B\ge a_0m^2\ \text{in all its cells},
 \quad b_N=(m^{-1}+\sqrt{m/N})^{1/4}.
 \tag{6}
\]
Indeed, the second failure probability is bounded by the last quantity in (5) divided by \(b_N^2\), and the third is already \(o(1)\). The first failure after the Paley–Zygmund event is only the \(o(m)\) pair loss. Note \(b_N\) tends to zero as a negative power of \(N\).

Call such a line public-good. If there are \(M=\Theta(N/m)\) test lines, the conditional expected number of public-good lines is at least \(p_1M\). Since the count is at most \(M\), with conditional probability at least \(p_1/2\) there are at least \(p_1 M/2\) public-good lines. No independence of (6) between lines is asserted or needed.

## 3. Rare independent completions give the lower bound

Now condition on \(\mathcal E\). In a cell on a public-good line, call a win that \(Y_B\) is a negative of one of those \(d_B\) distinct values. The conditional probability \(p_B\) of a win satisfies
\[
 c\,d_B/m\le p_B\le C X_B/m .
\]
This is the elementary binomial local limit estimate over \(|C_z|\le m\) with \(T_B\in[a_0m^2,m^2]\) and the correct parity; the required values of the hidden sum are distinct. Such a win gives at least one actual zero, and separate cells give separate zeros.

On each public-good line \(\sum_B p_B\ge c_2>0\) and \(\max_B p_B\le C b_N\). Keep a subfamily with total probability mass \(\lambda\in[c_2/2,c_2]\), which is possible for all large \(N\) by stopping at the first partial sum exceeding \(c_2/2\). For any integer \(k=O(\log N)\), its independent Bernoulli wins have probability at least
\[
 \prod_B(1-p_B)\sum_{\substack{I\subseteq\text{subfamily}\\ |I|=k}}
                 \prod_{B\in I}\frac{p_B}{1-p_B}
 \ \ge\ c_3\, (c_2/4)^k/k!
 \tag{7}
\]
of exactly \(k\) wins within the subfamily. The product is bounded below using \(\lambda\le c_2\) and \(\max p_B=o(1)\). For the sum, order the \(k\) distinct indices and successively sum the remaining mass, at least \(\lambda-(k-1)\max p_B\ge c_2/4\) at each step; divide by \(k!\). Wins outside this subfamily are irrelevant.

Conditional on the entire public data, completions on different test lines are independent by their disjoint assigned cells. For any fixed \(0<a<1-\delta\) let \(k=\lfloor a\log N/\log\log N\rfloor\). The lower probability in (7) is \(N^{-a+o(1)}\). On the event of at least \(p_1 M/2\) public-good lines, the conditional probability of no line attaining \(k\) zeros is bounded by \(\exp[-N^{1-\delta-a+o(1)}]=o(1)\). Thus every stage has a probability bounded below by \(p_1/3\), uniformly conditional on its old square, of supplying some even \(n\asymp N\) with \(D_n^\circ\ge k\).

Take deterministic increasing stages with \(N\) so large compared with the previous stage box that \(H^2=o(N)\), and expose the whole current box at the end of each stage. The previous boxes are nested in the current one and the conditional stage bound applies to each of their realizations. Iterating conditional failure probabilities shows that successful stages occur infinitely often almost surely. Therefore the limsup over even \(n\) of \(D_n^\circ\log\log n/\log n\) is at least \(a\). Taking a countable sequence \(\delta\downarrow0,\ a<1-\delta,\ a\uparrow1\) proves the left inequality in (1).

## 4. A self-contained upper envelope

For fixed \(n\), let \(L_n\) count zeros with \(1\le i\le n/2\). For selected \(i_1<\cdots<i_k\le n/2\), reveal successive full row increments of the sheet up to row \(i_\ell\). At the \(\ell\)-th site, conditioning on all earlier rows and their events, the fresh rectangle has \((i_\ell-i_{\ell-1})(n-i_\ell)\) entries, with \(i_0=0\). Its conditional point bound is at most \(C/\sqrt{n(i_\ell-i_{\ell-1})}\). Thus
\[
 \mathbb E\binom{L_n}{k}
 \le (C/\sqrt n)^k
       \sum_{\substack{g_1,\dots,g_k\ge1\\\sum g_\ell\le n/2}}
           \prod_\ell g_\ell^{-1/2}
 \le C_4^k/\Gamma(1+k/2).
\]
For the last inequality, embed each integer tuple in the box \(\prod_\ell[g_\ell-1,g_\ell]\) inside the simplex and integrate \(\prod x_\ell^{-1/2}\); the resulting Dirichlet integral gives the stated gamma factor. Transposing coordinates gives the same estimate for the right half. By Stirling and a union bound the probability \(D_n^\circ\ge k\) is at most \(2\exp[-(k/4)\log k+O(k)]\) as \(k\to\infty\), rounding \(k/2\) harmlessly. For \(k=\lceil(4+\epsilon)\log n/\log\log n\rceil\) these probabilities are summable. Borel–Cantelli and then \(\epsilon\downarrow0\) give the upper part of (1). Together the bounds answer the posed logarithmic-exponent question, without assuming independence between full antidiagonals.

**Scope and priority.** The original paper already states an upper bound \(D_n\le(\log n)^{1+o(1)}\); the new part is the lower bound by conditionally independent microscopic cell completions. A targeted search for the named Question 2, antidiagonal zero-count logarithmic limsup, and the exact source formula found the original article and related Brownian-sheet level crossing work, not a prior lower bound. This is separate from the Brownian anti-diagonal local-time Question 3 and from the typical fixed-time count distribution.

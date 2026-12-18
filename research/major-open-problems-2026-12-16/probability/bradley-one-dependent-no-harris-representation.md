# An exactly 1-dependent process with no stationary Harris Markov representation

Research manuscript, independently checked internally and not externally refereed; answers to Berbee–Bradley (1984), Remark 4.3, and Bradley (2005), Question 6.

**Theorem.** There is a strictly stationary real process \((X_i)_{i\in\mathbb Z}\), each \(X_i\) uniform on \([0,1]\), with independence of the restrictions to any two sets of indices at distance at least two, which is not equal in law to any instantaneous Borel observation of a strictly stationary Harris recurrent Markov chain. In particular \(\psi(n)=0\) for \(n\ge2\). More precisely, for every integer \(m\ge1\) there is a finite-valued Borel quantization \(g_m\) such that the \(g_m(X)\)-word in \([0,2m-1]\) never equals the one in \([2m,4m-1]\).

Here “uniform” concerns the single-time marginal, not the joint law. There is no assertion about a single finite/countable state alphabet, or a bound on the coefficient at lag one.

## 1. Repeated adjacent words in every stationary Harris observation

We first state a necessary condition on a single stationary chain \(Y\), independent of its particular observation. Let its stationary law be \(\pi\) and write \(P^m\) for the regular \(m\)-step transition. The standard endpoint minorization [Berbee–Bradley 1984, (1.4), printed p. 36](https://ir.cwi.nl/pub/1854/1854D.pdf#page=4) for a stationary Harris recurrent chain gives some integer \(m\ge1\), probability measure \(\nu\), and \(c>0\) with
\[
        \mu(dx,dy):=\pi(dx)P^m(x,dy)\ \ge\ c\,\nu(dx)\nu(dy).
        \tag{1}
\]
In their notation the right side is the tensor square of a positive finite measure; normalize it to obtain (1). The reference invokes Orey's Theorem 2.1, and its hypothesis (1.3) is made explicit on the preceding page. Periodic Harris chains are included; \(m\) need not be one.

Fix an arbitrary measurable finite-valued observation \(h\) of the chain. For every length-\(m\) word \(w\) in its alphabet, write \(Q_w(x,\cdot)\) for the subtransition kernel to \(Y_m\) when the observed word at times \(0,\dots,m-1\) is \(w\), given \(Y_0=x\). Let \(\mu_w(dx,dy)=\pi(dx)Q_w(x,dy)\), so \(\sum_w\mu_w=\mu\). Set
\[
 a=\frac{d(c\,\nu\otimes\nu)}{d\mu},\qquad
 a\,d\mu_w=k_w\,d(\nu\otimes\nu).
 \tag{2}
\]
Here \(0\le a\le1\); each \(k_w\) exists since the sum of \(a\,\mu_w\) is \(c\,\nu\otimes\nu\). In particular \(0\le k_w\le c\), and \(\sum_w k_w=c\) almost everywhere for the product measure. If \(b=d\nu/d\pi\), then \(\pi\ge c\nu\), \(b>0\) \(\nu\)-almost everywhere, and (2) implies
\[
       Q_w(x,dy)\ \ge\ b(x)k_w(x,y)\,\nu(dy)
       \quad\text{for \(\pi\)-almost all \(x\)}.
       \tag{3}
\]
Indeed the joint measure on the right with first marginal reference \(\pi(dx)\) is \(a\,\mu_w\le\mu_w\). Disintegrate this inequality first on a countable generating algebra of endpoint sets and then use monotone convergence to make it a kernel inequality on a single conull set. That set is also \(\nu\)-conull.

Since the finite list of \(k_w\)'s sums to \(c\), almost every \((x,y)\) has a positive \(k_w(x,y)\) and a positive \(k_v(y,x)\). Thus for some \(w,v\) and some \(\epsilon>0\),
\[
 E=\{(x,y): k_w(x,y)\ge\epsilon,\quad k_v(y,x)\ge\epsilon\}
\]
has positive \(\nu\otimes\nu\)-measure. Let \(T\) be the integral operator with kernel \(\mathbf1_E\) on \(L^2(\nu)\). Then
\[
 \int \mathbf1_E(x_0,x_1)\mathbf1_E(x_2,x_1)
       \mathbf1_E(x_2,x_3)\mathbf1_E(x_4,x_3)\,
                    d\nu(x_0)\cdots d\nu(x_4)
       =\langle 1,(TT^\ast)^2 1\rangle
       =\|TT^\ast1\|_2^2>0 .
       \tag{4}
\]
Positivity follows from \(\langle1,TT^\ast1\rangle=\|T^\ast1\|_2^2>0\), since \(E\) has positive measure. This alternating-path computation does not presume any positive diagonal or rectangular part of \(E\).

The Markov property gives the probability of the successive observed words \(w,v,w,v\) by integrating \(\pi(dx_0)Q_w(x_0,dx_1)Q_v(x_1,dx_2)Q_w(x_2,dx_3)Q_v(x_3,dx_4)\). Lower-bound the initial law by \(c\nu\) and apply (3) successively. On the positive-measure event in (4) the product of the four \(k\)'s is at least \(\epsilon^4\), and the four \(b\)'s at \(x_0,\dots,x_3\) are positive almost everywhere. The probability is therefore strictly positive. Consequently, for this common length \(2m\), **every** finite-valued observation of this stationary chain gives a positive probability of two equal consecutive words of length \(2m\). No uniform probability over observations is asserted or needed.

## 2. Hiding a proper coloring in consecutive length-\(r\) words

Fix any integer \(r\ge2\). Take \(r\) independent copies \(C^{(a)}=(C^{(a)}_j)_{j\in\mathbb Z}\), \(0\le a<r\), of the strictly stationary 1-dependent proper four-coloring of [Holroyd–Liggett 2016, Theorem 1](https://arxiv.org/pdf/1403.2448#page=3). We regard the colors as the additive group \(G=\mathbb Z/4\mathbb Z\). Properness means \(C^{(a)}_{j+1}\ne C^{(a)}_j\) almost surely for all \(j\). Their §8 explains explicitly the equivalent independence on arbitrary index sets at distance at least two ([arXiv PDF p. 33](https://arxiv.org/pdf/1403.2448#page=33)).

For phase \(a\), divide the sites into the blocks
\[
 I_{a,j}=[a+rj,a+rj+r-1]\cap\mathbb Z .
\]
Conditional on all colors, independently for each \((a,j)\) choose a uniformly random vector \(U_{a,j}\in G^r\) whose entries sum to \(C^{(a)}_j\) in \(G\). Equivalently, choose the first \(r-1\) entries independently uniform and use the last to satisfy the sum. The projection of \(U_{a,j}\) onto **any proper subset** of its entries is independent uniform on those entries, with a conditional law independent of the color. This follows by counting the equally many completions to each prescribed sum.

At each physical site \(i\) record \(r\) coordinates \(Z^{(r)}_i=(Z^{(r)}_i(s))_{0\le s<r}\). For coordinate \(s\), use the unique \(a,j\) with \(i=a+rj+s\), and set \(Z^{(r)}_i(s)=U_{a,j}(s)\). The coordinates are indexed by **offset in a block**, not by absolute phase; shifting native time permutes the phases and shifts the block index in the phase that wraps. More explicitly, for \(i\mapsto i+1\) the old phase \(a\) changes to \(a+1\bmod r\), and the old block index \(j\) changes to \(j+1\) if \(a=r-1\), \(j\) otherwise. These relabelings leave the law invariant, by independent identically distributed phase arrays and their individual block-index stationarity. Thus \(Z^{(r)}\) is strictly stationary, without a shared random phase.

We verify the strong form of 1-dependence. Fix finite physical index sets \(A,B\) at distance at least two. Within any phase, a block contained in \(A\cup B\) must lie entirely in \(A\) or entirely in \(B\): an interval meeting both and covered by their union would have two consecutive sites in the different sets. Also, two complete blocks coming one from each set cannot be consecutive blocks in that phase. Conditional on all underlying colors, observations from every incomplete block in the union are independent uniform on the revealed entries, independently of all complete-block revelations, with a law not depending on any color. For complete blocks, the colors belonging to \(A\) and to \(B\) form independent families by 1-dependence on the block index. Combining these facts and independence of the phases gives independence of the two observation restrictions. Passage from finite sets to their full sigma-fields follows from cylinder generation. This verifies 1-dependence even for interlaced index sets.

Finally for any starting site \(i\), the function
\[
          \bigl(z_0,\ldots,z_{r-1}\bigr)
               \longmapsto \sum_{s=0}^{r-1} z_s(s)\pmod4
          \tag{5}
\]
decodes the color of the block starting at \(i\) in phase \(a=i\bmod r\). Applied to the next length-\(r\) word, it decodes the next color of the **same** phase. Properness and (5) show the two adjacent words of length \(r\) are never equal.

## 3. One uniform real process and exclusions at all the lengths

Take the processes \(Z^{(r)}\) independently over \(r=2,4,6,\ldots\). Their product remains strictly stationary and 1-dependent by cylinder generation and independence across the factors. At a fixed site the entries \(Z^{(r)}_i(s)\) for a given \(r\) come from distinct phase copies, and each individual entry is uniform on \(G\) since \(r\ge2\). Thus all entries at a fixed site, over all \(r,s\), are independent uniform base-four digits. Concatenate them in the deterministic order \(r=2,4,\ldots\), and within each \(r\) in the order \(s=0,\ldots,r-1\). If the resulting digits are \(D_{i,t}\in\{0,1,2,3\}\) for \(t\ge1\), set
\[
                      X_i=\sum_{t=1}^{\infty}4^{-t}D_{i,t}.
\]
Each \(X_i\) is uniform on \([0,1]\). Base-four ambiguity occurs on a null set, so reading the finitely many digits belonging to \(r=2m\) gives a finite-valued Borel map \(g_m:[0,1]\to G^{2m}\) that recovers \(Z^{(2m)}_i\) almost surely simultaneously for all \(i\). Use the terminating digit convention on ambiguity points, and any values outside \([0,1]\). The invariance and independence properties of the product pass to \(X\).

Suppose \(X\) had the same law as \(f(Y)\) for some \(Y\) as in §1 and a Borel function \(f\). Choose the \(m\) from the single hidden chain's endpoint minorization, and apply §1 to \(h=g_m\circ f\). It gives positive probability that two successive length-\(2m\) words in \(g_m(X)\) are equal. But §2 rules out equality, a contradiction. This proves the theorem.

## 4. Exact scope and source audit

* [Berbee–Bradley, *A limitation of Markov representation for stationary processes* (1984), Remark 4.3, printed p. 41](https://ir.cwi.nl/pub/1854/1854D.pdf#page=9) leaves the \(\psi\)-mixing question open explicitly even for 1-dependent processes, despite their \(\psi^\ast\)-mixing counterexamples and their two separated-block minorization obstruction. They use non-equality at lag \(k\) in independent coordinate processes which only become approximately independent over longer gaps. Our repeated words are *adjacent*, which keeps the bridge symbols and makes their sufficiency for the contradiction compatible with 1-dependence. The endpoint condition itself is theirs, not new.
* [Bradley, *Basic Properties of Strong Mixing Conditions: A Survey and Some Open Questions* (2005), Question 6, printed p. 122](https://arxiv.org/pdf/math/0511078#page=16) asks literally for a strictly stationary \(\psi\)-mixing (or even 1-dependent) sequence not representable as an instantaneous function of a strictly stationary Harris recurrent Markov chain. Its preceding definition explicitly allows real observations; no finite or countable alphabet is requested. Other than the exact cited 1984 precedent, targeted searches on both authors, the question number, the strong-mixing phrases, arXiv and public solution indexes located no earlier affirmative resolution at the 1-dependent or \(\psi\)-mixing strength. This is a priority check, not an exhaustive historical claim.
* [Bradley’s 1993 addendum](https://www.sciencedirect.com/science/article/pii/030441499390102A) explicitly stops short of \(m\)-dependence; the counterexample here is 1-dependent, and not independent at lag one by its finite adjacent-word obstruction.
* Holroyd–Liggett's Proposition 3 only excludes finite-state hidden chains for proper finitely dependent colorings. In the other direction, [Holroyd–Hutchcroft–Levy 2020, *Mallows permutations and finite dependence*](https://arxiv.org/abs/1706.09526) show that some finitely dependent proper colorings are in fact observations of countable-state chains. There is no inference here that a single proper four-coloring, without the word-length family, excludes all Harris realizations.

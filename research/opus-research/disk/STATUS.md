# The planar disk Davenport constant: exact values for small radii and a reduction

*AI-generated research draft. It has not been peer reviewed.*

## Source question

B. Girard and A. Plagne, *The Davenport constant of balls and boxes*, [arXiv:2510.20412v2, Conjecture 1, p. 5](https://arxiv.org/pdf/2510.20412v2#page=5) (Conjecture 2 in v1). Write $B^{(d)}_m=\{u\in\mathbb Z^d:\ u_1^2+\cdots+u_d^2\le m^2\}$. A sequence (word) over a set $X$ is *minimal zero-sum* if its terms sum to $0$ and no nonempty proper subsequence does. $\mathsf D(X)$ is the largest length of such a sequence, and $\mathsf D^{(k)}(X)$ is the same maximum taken only over sequences with exactly $k$ distinct terms. The conjecture states: for $d\ge2$ and $m\ge\sqrt d$,
$$
\mathsf D(B^{(d)}_m)=\mathsf D^{(d+1)}(B^{(d)}_m)\ \sim\ \Big(\tfrac{(d+1)^{d+1}}{d^d}\Big)^{1/2}m^d .
$$
This file concerns only the equality for $d=2$, for **every** real radius $m\ge\sqrt2$. The paper proves the asymptotic for $\mathsf D^{(3)}$ (its Theorem 2). The lattice set $B^{(2)}_m$ depends only on $R=\lfloor m^2\rfloor$, and only changes when $R$ is a sum of two squares. Below we write $B_R$ for the set of lattice points of squared norm at most $R$. The condition $m\ge\sqrt2$ means $R\ge2$.

## Verdict: NOT SOLVED (partial results)

*Work log: a second agent took over on 2026-12-22 and is concentrating on a structural proof and on a targeted counterexample search at radii where $\mathsf D^{(3)}$ does not increase (§7). Everything below §6 is new and is marked as checked or unchecked.*

What is proved here:

1. **Exact values (computer-assisted, exact integer arithmetic).** For $2\le R\le 18$, that is, for every real radius $\sqrt2\le m<\sqrt{20}$, we have $\mathsf D(B_R)=\mathsf D^{(3)}(B_R)$, with the values in the table in §1. *(Status of $R=20$ and $R=25$: see §1.)* No counterexample exists in this range.
2. **Reduction (Lemma 3).** Over every $B_R$ with $R\ge2$, a minimal zero-sum sequence with at most four distinct terms has length at most $\mathsf D^{(3)}(B_R)$. So any counterexample needs at least five distinct terms. More generally, a minimal zero-sum sequence in $\mathbb Z^2$ with exactly four distinct terms spanning the plane is never longer than the longest minimal zero-sum sequence with at most three distinct terms taken from among its own four.
3. **Non-uniqueness at radius 2.** At $R=4$ ($m=2$) the maximum $\mathsf D=5$ is also attained by the five-term sequence $(-2,0),(0,-2),(0,1),(1,0),(1,1)$. So the stronger reading "every longest sequence has exactly three distinct terms" is **false** at $m=2$. The equality of values, which is what the conjecture states, holds there. At every other $R$ in the table, every longest sequence found has exactly three distinct terms; this is read off the final layer of the enumeration.

What is **not** claimed: the equality for any $R$ beyond the computed range, and any effective threshold for the existing asymptotic argument (§4).

## 1. Exact computation

| $R$ | 2 | 4 | 5 | 8 | 9 | 10 | 13 | 16 | 17 | 18 | 20 | 25 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| $\mathsf D^{(3)}(B_R)$ | 4 | 5 | 12 | 13 | 14 | 23 | 30 | 33 | 40 | 43 | 47 | 57 |
| $\mathsf D(B_R)$ | 4 | 5 | 12 | 13 | 14 | 23 | 30 | 33 | 40 | 43 | *in progress (layer 17 of at most 47 done)* | *not run* |
| a longest sequence | $(1,0)^2(-1,\pm1)$ | $(-2,0)(0,-1)^2(1,1)^2$ | $(-2,-1)^5(1,2)^4(2,-1)^3$ | $(-2,-2)^5(-1,2)^2(2,1)^6$ | $(-3,0)^5(1,-2)^3(2,1)^6$ | $(-3,-1)^6(0,3)^8(2,-2)^9$ | $(-3,-2)^{13}(2,3)^{12}(3,-2)^5$ | $(-4,0)^{13}(2,-3)^8(3,2)^{12}$ | $(-4,-1)^{17}(1,4)^8(4,-1)^{15}$ | $(-4,-1)^{12}(0,4)^{15}(3,-3)^{16}$ | | |

Here $(1,0)^2(-1,\pm1)$ means $(1,0),(1,0),(-1,1),(-1,-1)$.

**Method.** Layer $n$ is the set of all minimal zero-sum words of length $n$ over the nonzero points of $B_R$, stored up to the 8 symmetries of $\mathbb Z^2$. Layer $2$ is $\{v,-v\}$. Layer $n+1$ consists of all words obtained from layer $n$ by *splitting* one occurrence of a letter $z$ into two letters $a,b\in B_R\setminus\{0\}$ with $a+b=z$, keeping the result only if it is minimal. $\mathsf D(B_R)$ is the last nonempty layer. Correctness rests on two lemmas.

**Lemma 1 (completeness).** Every minimal zero-sum word $w$ of length $n\ge3$ over $B_R$ arises by a split from a minimal zero-sum word of length $n-1$ over $B_R$.

*Proof.* No letter of $w$ is zero. Suppose all pairs of distinct letters of $w$ made angles $<120^\circ$. Fix a letter $a$. Let $b$ and $c$ be the letters at the largest angle from $a$ counterclockwise and clockwise, respectively (or $a$ itself if there is none on one side). All letters lie on the arc from $c$ through $a$ to $b$, of length $\alpha<240^\circ$. The angle between $b$ and $c$ is $\min(\alpha,360^\circ-\alpha)<120^\circ$, which forces $\alpha<120^\circ$. Then all letters lie in an open half-plane, contradicting zero sum. Hence there are distinct letters $a,b$ of $w$ with $a\cdot b\le-\tfrac12|a||b|$. This gives
$$|a+b|^2\le|a|^2+|b|^2-|a||b|\le\max(|a|,|b|)^2\le R .$$
Also $a+b\ne0$, since otherwise $a,b$ would be a proper zero-sum subword ($n\ge3$). Replace one occurrence each of $a$ and $b$ by $a+b$ to obtain a word $w'$ over $B_R$ of length $n-1$ with sum zero. It is minimal: a nonempty proper zero-sum subword of $w'$ becomes one of $w$ after expanding $a+b$ into $a,b$. Then $w$ is obtained from $w'$ by splitting $a+b$. $\square$

By induction, every minimal word of length $\ge2$ is reached from some $\{v,-v\}$. Children of $g\cdot w$ are the $g$-images of children of $w$ for any symmetry $g$ of $B_R$, so working with orbit representatives loses nothing.

**Lemma 2 (minimality test).** Let $w$ be minimal zero-sum and let $u$ be obtained by splitting one occurrence of $z$ into $a,b$. Then $u$ is minimal if and only if neither $-a$ nor $-b$ is the sum of a sub-multiset of $w$ with one copy of $z$ removed.

*Proof.* Let $U$ be a nonempty proper zero-sum subword of $u$. Count the two new occurrences, those of $a$ and $b$ that replaced $z$. If $U$ uses neither of them, $U$ is a nonempty proper zero-sum subword of $w$, which is impossible. If $U$ uses both, merging them gives a zero-sum subword of $w$ containing $z$; it is proper unless $U=u$. If $U$ uses exactly one, say $a$, then $U=T+a$ with $T$ a sub-multiset of $w-z$ of sum $-a$. Conversely, such a $T$ gives the proper zero-sum subword $T+a$; it is proper because it omits $b$. $\square$

The program [`enumerate.cpp`](enumerate.cpp) implements exactly this. Multiplicities and letters are stored as integers. The subset sums of $w-z$ are computed exactly on an integer grid. Deduplication sorts and uniques canonical records. $\mathsf D^{(3)}$ is computed by [`d3.cpp`](d3.cpp). For three letters $a,b,c$ with $0$ strictly inside their triangle, the only minimal zero-sum word is the primitive circuit, of length $(|\det(b,c)|+|\det(c,a)|+|\det(a,b)|)/\gcd$. Three letters with $0$ on an edge or all collinear give length at most $2\lfloor\sqrt R\rfloor$, which is below the values found.

As a consistency check, an independent earlier implementation (hash-set based, in the predecessor's scratch folder) gave identical layer sizes at every length for $R=17$, and the same final value $\mathsf D$ for every $R$ from 2 to 18.

## 2. Words with at most four distinct letters

**Lemma 3.** Let $w$ be a minimal zero-sum word in $\mathbb Z^2$ whose distinct letters $x_1,\dots,x_4$ span $\mathbb R^2$. Then some minimal zero-sum word using at most three of the $x_i$ is at least as long as $w$.

*Proof.* Let $K=\{t\in\mathbb R^4:\sum t_ix_i=0\}$, a rational plane, and $L=K\cap\mathbb Z^4$, a lattice of rank two. Let $C=K\cap\mathbb R^4_{\ge0}$. Minimal zero-sum words supported in $\{x_i\}$ correspond exactly to the irreducible elements of the monoid $C\cap L$: a decomposition $h=h'+h''$ into nonzero elements is the same as a nonempty proper zero-sum subword. The multiplicity vector $h$ of $w$ has all coordinates positive. So $K$ meets the open orthant, and $C$ is a two-dimensional pointed cone. Its two boundary rays lie in coordinate hyperplanes. Their primitive generators $g,g'\in L$ are irreducible (a decomposition of an extreme generator stays on its ray), hence minimal zero-sum words with at most three distinct letters. Let $f$ be the linear functional on $K$ with $f(g)=f(g')=1$. We show $f(h)\le1$ for every irreducible $h$. Since length $\ell(t)=\sum t_i$ is linear and $h=\lambda g+\mu g'$ with $\lambda,\mu\ge0$, $\lambda+\mu=f(h)\le1$, this gives $\ell(h)\le\max(\ell(g),\ell(g'))$.

Choose a basis of $L$ with $g=(1,0)$. Then $g'=(p,N)$ with $N=|\det(g,g')|\ge1$, and after a shear $(x,y)\mapsto(x+ky,y)$ we may take $0\le p<N$, with $\gcd(p,N)=1$ by primitivity. The lattice points of $C$ are the $(x,j)$ with $j\ge0$ and $xN\ge pj$. A point $(x,j)$ with $x>\lceil jp/N\rceil$ is reducible, since it equals $(\lceil jp/N\rceil,j)+(x-\lceil jp/N\rceil)g$. For $j>N$ the point $w_j=(\lceil jp/N\rceil,j)$ is reducible, since $w_j-g'=w_{j-N}$. So the irreducibles other than $g$ and $g'$ lie among $w_j$ with $1\le j\le N-1$. Put $a_j=\lceil jp/N\rceil-jp/N\in[0,1)$. Then
$$f(x,y)=x+\tfrac{1-p}{N}y \quad\text{and}\quad f(w_j)=\tfrac jN+a_j .$$
For $0<i<j$ we have $w_j-w_i\in C$ if and only if $\lceil jp/N\rceil-\lceil ip/N\rceil\ge\lceil (j-i)p/N\rceil$. This holds if and only if $a_j\ge a_i+a_{j-i}$. Since $a_i+a_{j-i}\equiv a_j\pmod1$ and lies in $[0,2)$, the condition is equivalent to $a_i\le a_j$. So if $w_j$ is irreducible, $a_j<a_i$ for all $0<i<j$. Because $p$ is invertible mod $N$, the numbers $a_1,\dots,a_{N-1}$ are distinct elements of $\{1/N,\dots,(N-1)/N\}$. The minimum $a_j$ of $j$ distinct such elements is at most $(N-j)/N$. Hence $f(w_j)\le1$. $\square$

**Corollary 4.** For $R\ge2$, every minimal zero-sum word over $B_R$ with at most four distinct letters has length at most $\mathsf D^{(3)}(B_R)$.

*Proof.* Write $m=\lfloor\sqrt R\rfloor\ge1$. Collinear words lie in $\{kv:|k|\le m'\}$ for a primitive $v$ with $m'\le m$. Order such a word greedily: add a positive term when the running sum is $\le0$ and a negative term otherwise. The partial sums then lie in $[-m'+1,m']$. The $n-1$ proper nonempty partial sums are distinct and nonzero by minimality, so $n\le 2m'\le2m$. On the other hand, $(m,0),(0,1),(-1,-1)$ lie in $B_R$ (using $R\ge2$) and give a circuit of length $(m+1+m)/1=2m+1$. So $\mathsf D^{(3)}(B_R)\ge2m+1$. A spanning word with three letters is a circuit, so its length is at most $\mathsf D^{(3)}$ by definition. A spanning word with four letters is handled by Lemma 3, together with the two bounds just given. $\square$

**This does not extend to five letters in the same form.** The $R=4$ word $(-2,0),(0,-2),(0,1),(1,0),(1,1)$ has length 5. The longest minimal word on three or fewer of its own letters has length 4, while $\mathsf D^{(3)}(B_4)=5$ is attained using the point $(0,-1)$, which is not a letter of the word. The enumeration confirms both facts: for $R\le17$ no word with four letters beats its own circuits, but hundreds of words with 5 to 8 letters do (see §3).

## 3. A stronger conjecture, and computational evidence

**Conjecture H.** For every minimal zero-sum word $w$ in $\mathbb Z^2$, some minimal zero-sum word with at most three distinct letters, all taken from the lattice points of $\operatorname{conv}(\operatorname{supp} w)$, is at least as long. Equivalently, $\mathsf D(X)=\max(\mathsf D^{(2)}(X),\mathsf D^{(3)}(X))$ for every *convex* lattice set $X=\operatorname{conv}(X)\cap\mathbb Z^2$.

Conjecture H implies the disk equality for every radius $m\ge\sqrt2$, combined with the comparison $\mathsf D^{(2)}(B_R)\le2m<\mathsf D^{(3)}(B_R)$ from the proof of Corollary 4. Its one-dimensional analogue is a recent theorem. For the interval $⟦-m,M⟧$, the longest two-term circuit $s^{\,t}(-t)^{\,s}$ with $1\le s\le M$, $1\le t\le m$, $\gcd(s,t)=1$ has length $m+M-r$, where $r$ is the least $t_1+t_2$ with $\gcd(M-t_1,m-t_2)=1$. Girard and Plagne prove that $\mathsf D(⟦-m,M⟧)=m+M-r$ ([*The Davenport constant of an interval: a proof that* $\mathsf D=\chi$, arXiv:2601.07950](https://arxiv.org/abs/2601.07950); statement taken from the abstract). Their earlier paper calls that proof considerably more sophisticated than the symmetric case. That the one-dimensional case already needs this suggests the planar statement is genuinely hard.

**Evidence.** [`hullcheck.cpp`](hullcheck.cpp) runs the exact enumeration and, for **every** minimal zero-sum word over $B_R$ (not just the longest), compares its length with the longest primitive circuit on the lattice points of the convex hull of its support. Every word whose letters fit in $B_{17}$ is enumerated, so this covers all planar configurations of points of squared norm at most 17.

| $R$ | words checked (up to symmetry) | violations of H | distinct hulls |
|---|---|---|---|
| 10 | 23 322 | 0 | 4 297 |
| 13 | 203 766 | 0 | 19 005 |
| 16 | 449 960 | 0 | 35 262 |
| 17 | 2 958 387 | 0 | 123 751 |

At $R=17$, for example, the words longer than every circuit on their *own* support are: 0 of 21 219 words with four letters (as Lemma 3 requires), 1 233 of 206 249 with five letters, 948 with six, 229 with seven, 13 with eight, and 0 with nine.

## 4. Why the existing asymptotic proof does not finish the problem

[`research/planar-disk-davenport/PROOF.md`](../../planar-disk-davenport/PROOF.md) (unreviewed) proves the equality for all sufficiently large integer $m$. Every step is a compactness argument along subsequences: weak limits of empirical measures, eventual constancy of integer relations, Minkowski's second theorem with a first minimum "tending to infinity", and Hoeffding bounds with a parameter $T\to\infty$ taken after $M\to\infty$. None of these comes with a rate, so no threshold can be read off. Making each step quantitative would give, at best, constants of enormous size. The exact enumeration grows quickly. The largest layer has about $4\cdot10^5$ words at $R=17$ and $9\cdot10^5$ at $R=18$, and already $2.4\cdot10^6$ words at length 9 for $R=20$. $R=18$ took about ten minutes on one core, and $R=20$ takes hours. So "effective threshold plus finite check" is not a realistic route. This is an obstruction, not a proof of impossibility.

## 5. Literature and third-party material

* No paper found settles the planar disk conjecture for all radii (search of arXiv and the web, December 2026). The Girard–Plagne papers cited above give the asymptotics (balls and boxes), the three-letter box answer ([arXiv:2610.16562](https://arxiv.org/abs/2610.16562)), and the one-dimensional exact theorem ($\mathsf D=\chi$).
* The two directories in the predecessor's `dl/` folder are Lean4Human workspace templates that **state** two Girard–Plagne conjectures on the *square box* $[-m,m]^2$: the value $4m^2-q(m)$ and uniqueness of the extremizer. They contain template material and statements only, no proofs, and say nothing about the disk.

## 6. Reproduction

```
g++ -O3 -march=native -o enumerate enumerate.cpp
g++ -O3 -march=native -o hullcheck hullcheck.cpp
g++ -O3 -o d3 d3.cpp
./d3 2 25                         # D^(3) table: R=2 D3=4, R=4 D3=5, ..., R=25 D3=57
for R in 2 4 5 8 9 10 13 16 17; do ./enumerate $R; done | grep '^R='
                                   # R=2 D=4 ... R=17 D=40   (seconds to ~1 minute each)
./enumerate 18 43 0                # last line: R=18 D=43 D3=43 EQUAL   (~10 minutes)
./hullcheck 17 | grep -E 'checked|support'   # hull-conjecture violations=0 (~4 minutes)
```
`enumerate R D3 1 SECONDS` resumes from the checkpoint file `ckpt_R.bin` and stops cleanly after the given time. This is how longer runs are split into pieces of under 30 minutes. Memory stays below about 300 MB for $R\le20$.

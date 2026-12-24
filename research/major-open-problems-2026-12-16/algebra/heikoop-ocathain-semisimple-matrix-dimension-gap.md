# The first missing semisimple matrix-algebra dimension

Research draft, 18 December 2026. Independently checked internally; not externally peer reviewed.

For a field \(K\), let \(g(n)\) be the least nonnegative integer that is not the dimension over \(K\) of a semisimple \(K\)-subalgebra of \(M_n(K)\). Subalgebras need not contain the ambient identity, and the zero algebra is allowed, as in [Heikoop–Ó Catháin, 2019, §4](https://arxiv.org/pdf/1905.03878#page=7). The dimension sets are independent of \(K\).

**Theorem.** Heikoop–Ó Catháin's two constants \(\alpha,\beta\) for the liminf and limsup of \((n^2-g(n))/n^{3/2}\) are both \(2\sqrt2\). More precisely, for every fixed integer \(J\ge1\),
\[
 n^2-g(n)=\sum_{j=1}^J 2^{2-2^{-j}}n^{1+2^{-j}}
                 +o(n^{1+2^{-J}}).                              \tag{1}
\]
There is also an eventual exact recursion: set
\[
 r(n)=\max\{0\le r\le\lfloor n/2\rfloor:g(r)<2(n-r)+1\},
 \qquad g(0)=1.
\]
Then, for all sufficiently large \(n\),
\[
                 g(n)=(n-r(n))^2+g(r(n)).                       \tag{2}
\]

The original paper ([journal metadata and v2](https://arxiv.org/abs/1905.03878), *Pi Mu Epsilon J.* 15 (2019), 31–38) proves coverage up to \(n^2-O(n^{3/2})\) in Corollary 15 and asks explicitly for both constants across the last two pages of §4. Its authors' estimates from \(n\le600\) are not asserted bounds. We credit the square-sum representation and its interval-overlap antecedent in §3; the new feature is a matching exclusion for the first genuinely missing value, and the recursive expansion. Targeted searches for the exact question, the leading constant, and the Cinna/Kiwi code indices located no matching result.

## 1. Square sums and coarse coverage

The dimension set is exactly
\[
 \mathcal D_n
 =\left\{\sum_i a_i^2:\ a_i\in\mathbb Z_{>0},\quad \sum_i a_i\le n\right\},
\]
including the empty sum. Sufficiency is by block diagonal matrices with a zero remainder. For necessity over an arbitrary field, Artin–Wedderburn writes a nonzero semisimple algebra as a product of \(M_{a_i}(D_i)\), where \(D_i\) is a division algebra of \(K\)-dimension \(d_i\). Its own identity acts as a projection on \(K^n\); the complement is annihilated. On the projected, unital module, each simple factor acts on at least one copy of its simple left module, of \(K\)-dimension \(d_i a_i\), because the original action was faithful. Therefore \(\sum_i d_i a_i\le n\) and the algebra's dimension is \(\sum_i d_i a_i^2\), the required square sum with repetitions. Field independence was already noted in the original after Theorem 5; only its elementary module proof is used here. In particular \(g(r)\) is nondecreasing and \(g(r)\le r^2+1\).

Here is a self-contained coarse lower bound for \(g(r)\), avoiding any numerical threshold. For \(u\ge1\) let \(t=\lfloor\sqrt u\rfloor\). The greedy split \(u=t^2+v\) has \(v\le2t\); filling \(v\) with ones costs at most \(3\sqrt u\) in all. Apply this crude bound to the remainder \(v\) alone: the total cost to represent \(u\) is at most
\[
 \sqrt u+3\sqrt2\,u^{1/4}.
\]
For a fixed large constant \(C\) this is at most \(n\) on \(0\le u\le n^2-Cn^{3/2}\), for all sufficiently large \(n\). For example use \(\sqrt{n^2-Cn^{3/2}}\le n-(C/2)\sqrt n\) and \(u^{1/4}\le\sqrt n\). Thus \(g(n)\ge n^2-O(n^{3/2})\).

## 2. A matching forbidden value and the exact recurrence

Fix \(n\), write \(\delta_r=2(n-r)+1=(n-r+1)^2-(n-r)^2\), and let \(r=r(n)\). The inequality \(g(j)<\delta_j\) holds on an initial interval of \(j\)'s, since \(g\) is nondecreasing and \(\delta_j\) decreases. The coarse lower bound and \(g(j)\le j^2+1\) imply, for large \(n\),
\[
 r=\sqrt{2n}+O(n^{1/4}),\qquad r<\lfloor n/2\rfloor.
\]
Indeed \(g(\lfloor n/2\rfloor)\) is quadratic and exceeds \(\delta_{\lfloor n/2\rfloor}\). At \(r\), \(r^2-O(r^{3/2})<2(n-r)+1\) first gives \(r=O(\sqrt n)\), then \(r\le\sqrt{2n}+O(n^{1/4})\). At \(r+1\), \((r+1)^2+1\ge g(r+1)\ge2(n-r-1)+1\) gives \(r\ge\sqrt{2n}-O(1)\).

Take \(R=\lceil C'\sqrt n\rceil\) with \(C'\) a fixed sufficiently large constant, so that \((n-R)^2\) is in the coarse complete interval and \(r<R<n/2\). Appending a square gives the completely filled intervals
\[
 I_j=[(n-j)^2,\ (n-j)^2+g(j)-1]\cap\mathbb Z,\quad r\le j\le R.
\]
For \(j>r\), \(g(j)\ge\delta_j\) makes \(I_j\) meet or abut \(I_{j-1}\). Thus every value below \(N=(n-r)^2+g(r)\) belongs to \(\mathcal D_n\).

To prove \(N\) itself missing, divide according to the largest allowed part \(a\).
* If \(a\ge n-r+1\), its square exceeds \(N\), by \(g(r)<\delta_r\).
* If \(a=n-r\), the remainder is the missing value \(g(r)\) at total cost at most \(r\).
* If \(a\le n-r-1\), convexity bounds the square sum by \((n-r-1)^2+(r+1)^2\). Precisely, with cap \(L=n-r-1\ge n/2\), one may fill the total to \(n\), and any maximizing integer allocation has at most one positive part below \(L\): moving one unit from the smaller of two such parts to the larger strictly improves the sum. The displayed two-part allocation therefore maximizes. Its value is strictly below \(N\), since the difference is \(2(n-r)-1+g(r)-(r+1)^2=2n-O(r^{3/2})>0\).

This proves (2), with no need to assume an eventually monotone gap deficit or an overlap between the full supports of adjacent bands.

## 3. Iterating the asymptotic

Write \(\Delta(n)=n^2-g(n)\), \(x=\sqrt{2n}\), and \(r=r(n)\). By (2), \(\Delta(n)=2nr+O(n)\). Together with \(r=x+O(x^{1/2})\) this gives the first term \(2\sqrt2\,n^{3/2}\). Suppose inductively that \(\Delta(u)=\sum_{j=1}^J b_j u^{1+2^{-j}}+o(u^{1+2^{-J}})\). Apply this at \(u=r,r+1\), replacing the arguments of the displayed powers by \(x\): the error is \(O(x^{1/2}\cdot x^{1/2})=O(x)=o(x^{1+2^{-J}})\). Since \(g(r)<x^2-2r+1\) and \(g(r+1)\ge x^2-2(r+1)+1\), these two expansions sandwich
\[
 r^2-x^2=\sum_{j=1}^J b_j x^{1+2^{-j}}+o(x^{1+2^{-J}}).
\]
Using \((r-x)^2=O(x)\), divide by \(2x\) to obtain
\[
 r=x+\tfrac12\sum_{j=1}^J b_j x^{2^{-j}}+o(x^{2^{-J}}).
\]
Now \(\Delta(n)=2nr+O(n)\) gives the next depth, with \(b_1=2^{3/2}\) and \(b_{j+1}=2^{2^{-(j+1)}}b_j\), so \(b_j=2^{2-2^{-j}}\). This proves (1) for every fixed depth, without asserting a uniform infinite series.

For illustration, an exact offline dynamic bitset using \(\mathcal D_n=\{0\}\cup\bigcup_{a=1}^n(a^2+\mathcal D_{n-a})\) gives \(g(100)=6867\), \(g(200)=30623\), \(g(400)=132493\), and \(g(600)=310223\). The normalized last value is about \(3.387\), consistent with the original finite computations despite the smaller limiting constant. None of these numerics enters the proof.

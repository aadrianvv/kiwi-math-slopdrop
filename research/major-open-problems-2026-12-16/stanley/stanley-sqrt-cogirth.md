# Same proof at square-root exponential cogirth

Addendum to [the subexponential cogirth proof](stanley-subexponential-cogirth.md), 16 December 2026. All references, notation and definitions are as there.

**Sharpening.** Replace \(40K_j^2\le l\) in (1) by \(40K_j\le l\), leaving the other conditions unchanged. The theorem now holds whenever
\[
 c\ \ge (2r)^{65536+64\sqrt r}
\]
in every rank \(r\ge2\), and for sufficiently large \(r\) already with \(c\ge (2r)^{50\sqrt r}\). Indeed \(40K_j/l\le120r/l^2+80/l\) and \(K_j^2/j\le9r/l^2+36/l\) for \(j\ge l/6\). At \(l\ge65536+64\sqrt r\) both bounds are adequate for \(40K_j\le l,\ 256K_j^2\le j\); for \(l\ge50\sqrt r\) the latter limsup is at most \(9/2500<1/256\).

The old use of \(40K^2\le l\) entered twice: a rank-\(<K\) flat size calculation before peeling, and comparison of the empty anchor with \(b_0\) at the final stage. Replace those two steps as follows.

## 1. Peeling a step at a time

In §3 maintain (5) with the same \(\beta=R^{-16K}\), but only for repetitions and **already peeled** circuits. Initially the only hazard is a repeat, bounded by \(r/n\). The argument through (8) uses just this bound.

Suppose that (8) fails at \(k\). First make a coarse count. An ordered distinct residual \(k\)-tuple has precisely a \(k\)-circuit as its set. By extension avoiding only peeled circuits,
\[
 k!N_k/n^k=\alpha_k\le(1-\beta)^{-r}\alpha_j
 \le 32(r/n)^{k-1}.
\]
Here (7) and failure of (8) give \(\alpha_j<16j! B_{s-k}(m)/n^j\le16(r/n)^{k-1}\), since \(j-(s-k)=k-1\). In particular \(N_k\le32nr^{k-1}\). The number of already peeled circuits is at most \(n\), by the previous stages of (9) and \(256K^2\le j\).

Every flat of rank below \(k\) has size \(b\le R^4\sqrt n\). Otherwise take \(k\) independent uniform draws inside it. They must repeat or contain a circuit of size \(\le k\). By a union bound the probability of these events is at most
\[
 \binom k2/b+n(k/b)^2+32nr^{k-1}(k/b)^k<1.
\]
Indeed the middle term is at most \(r^2/R^8\), and the last is at most \(32 n^{1-k/2}r^{2k-1}/R^{4k}\). This is a contradiction. Thus on any fixed distinct prefix of fewer than \(s\) elements, the probability of a repeat or newly completed circuit of size \(\le k\) is at most \(R^{K+4}/\sqrt n\le R^{-16K}\) by the same closure union bound, using \(l\ge40K,\ K\ge2\).

Now repeat the **sharp** injection count (9) with this bound, counting only distinct tuples whose sole circuit of size at most **\(k\)** is the prescribed one. No uniqueness for sizes \(k+1,\ldots,K\) is needed. This gives \(N_k\le32n/(s-k)\), propagates the support bound, and supplies the promised (5) for the next stage. There is no circular use of a bound on the number of circuits being peeled.

## 2. The anchor at the empty set

At the stopping stage where (8) holds, \(\alpha_j>0\). If \(p=\alpha_s>2s\alpha_j\), (13)’s final inequality follows directly from (7):
\[
 d_s/d_j\ge(1-2r^2/n)(n/s)\,\alpha_s/\alpha_j
 \ge n/(s-k+1/4).
\]
In this case skip the anchor argument altogether. Otherwise \(p\le2s\alpha_j\). For \(k=2\) condition (4) gives \(p<R^{-l/2}<R^{-12K}\). For \(k\ge3\), at the preceding failed stage \(k-1\) the residual probability at length \(j\) was \(<16(r/n)^{k-2}\), and adding peeled circuits only decreases it. Hence
\[
 p<32r(r/n)^{k-2}\le R^{4-(l-1)(k-2)}<R^{-6Kk}
\]
by \(l\ge40K\). This is exactly \(p<b_0\). The rest of §§4–5 is unchanged.

To spell out the small numerical slack in the final shadow bound, for \(a\ge1\),
\[
 \frac1{a+1/2}-\frac1{a+1}-\frac1{8a(a+1)}
 =\frac{3a-1/2}{8a(a+1)(a+1/2)}
 \ge\frac1{8(a+1)^2}\ge \frac{a}{8n}.
\]

# Major’s nonextremal singleton question: exact logarithmic probability and conditional law

Let \(S\) be simple symmetric random walk on \(\mathbb Z\), from \(0\). Let \(Z_n\) count sites visited exactly once by time \(n\) other than the two extremes \(\min_{j\le n}S_j,\max_{j\le n}S_j\). Then
\[
 \boxed{\displaystyle \Pr(Z_n>0)\sim\frac4{\log n},\qquad
   \left.\frac{4Z_n}{\log n}\ \right|\ (Z_n>0)\ \Longrightarrow\ \operatorname{Exp}(1).}
\tag{1}
\]
In particular the chance of even one nonextremal singleton tends to zero. This answers the exact question in [Péter Major, *On the set visited once by a random walk*, PTRF 77 (1988), Remark 2, printed p. 126](https://www.renyi.hu/~major/articles/random-walk.pdf#page=10). His limsup theorem for the largest almost-sure \(\log^2 n\)-scale count concerns atypical times and is not contradicted; its exact constant 1/16 was already proved by [Feng–Hao, Theorem 1.1, arXiv:2511.21602v2](https://arxiv.org/abs/2511.21602). The finite-time probability and conditional law concern different statistics. We use his chronological cut factorization and his Lemma 3, with the value \(L=1/4\) due to Csáki explicitly proved in Major’s Remark 6. A bounded search did not locate the exact logarithmic probability, renewal representation or conditional limit below.

## 1. Strict cut times and primitive bridges

For a nearest-neighbor walk, a singleton site not at the two extremes occurs at a unique internal time \(i\in(0,n)\). If the walk enters and leaves that site on the same side, all other times must be on that side, making it extreme. Otherwise the two portions of the path are on opposite sides. Hence a positive nonextremal singleton is precisely a strict upward cut time \(i\), with
\[
 S_j<S_i\ (0\le j<i),\qquad S_j>S_i\ (i<j\le n).
\tag{2}
\]
The negative ones are its reflection. Call the number of upward cuts \(Z_n^+\). Upward and downward cuts cannot coexist since an upward cut forces \(S_n>0\) and a downward cut forces \(S_n<0\).

For \(m\ge1\) let \(c_m=\Pr(0<S_j<S_m,\ 0<j<m,\ S_m>0)\); in particular \(c_1=1/2\). A path in this event is a strict upward bridge. Define \(d_m\) to be the probability of such a bridge with no internal upward cut, and set
\[
 C(s)=\sum_{m\ge1}c_m s^m,\qquad D(s)=\sum_{m\ge1}d_m s^m.
\]
Splitting a strict bridge at all internal upward cuts gives a unique ordered concatenation of primitive strict upward bridges. The pieces are primitive because an internal cut of any piece would also be a cut of the whole bridge: everything before the piece is lower than its starting value, and everything after the piece is higher than its ending value. Conversely each cut of a concatenation is either one of its joins or a cut inside a piece. By independence of disjoint increment blocks this proves, first as a formal series,
\[
 1+C(s)=\frac1{1-D(s)}.
\tag{3}
\]
By Major’s Lemma 3 and Remark 6, \(c_m\sim 1/(4m)\). Thus \(C(s)\sim \tfrac14\log(1/(1-s))\) as \(s\uparrow1\). Nonnegative coefficients in (3) give \(D(1)=1\), so the \(d_m\)'s define a positive integer-valued variable \(D_1\). Its tail \(B_m=\Pr(D_1>m)\) obeys
\[
 \sum_{m\ge0}B_m s^m=\frac{1-D(s)}{1-s}
     \sim \frac4{(1-s)\log(1/(1-s))}.
\]
The power-series Karamata theorem and its monotone density consequence (the sequence \(B_m\) is nonincreasing) give
\[
 B_m\sim\frac4{\log m}.
\tag{4}
\]

## 2. Exact renewal identity, then the probability and limit

Let \(u_m=\Pr(S_j>0,\ 1\le j\le m)\) for \(m\ge1\), \(U(s)=\sum_{m\ge1}u_m s^m\). For any specified internal cut times \(0<t_1<\cdots<t_k<n\), independence of increments gives the probability
\[
 u_{t_1}\, c_{t_2-t_1}\cdots c_{t_k-t_{k-1}}\,u_{n-t_k}.
\]
The initial part is reversed to use \(u_{t_1}\); the final part is a strict positive meander. This factorization is Major’s counting argument with endpoints excluded as in (2). Summing yields
\[
 \sum_{n\ge0}s^n\,\mathbb E\binom{Z_n^+}{k}=U(s)^2 C(s)^{k-1}\qquad(k\ge1).
\tag{5}
\]
For any integer \(z\ge0\), \(w^z-1=(w-1)\sum_{k\ge1}w^{k-1}1_{\{z\ge k\}}\). Comparing this identity with the binomial expansion using (5), and then using (3), gives
\[
 \sum_{n\ge0}s^n\Pr(Z_n^+\ge k)
    =U(s)^2(1-D(s))D(s)^{k-1}.
\tag{6}
\]
All operations can be understood as formal power series in \(s\) with polynomial coefficients in \(w\), since the walk has at most \(n-1\) such cuts.

The reflection principle gives \(u_m=\tfrac12 2^{-(m-1)}\binom{m-1}{\lfloor(m-1)/2\rfloor}\), by taking the first upward step and then a nonnegative path. The nonnegative-path probabilities at even indices \(2j\) are \(\binom{2j}{j}4^{-j}\), and those at odd indices \(2j+1\) equal the next even one. Consequently
\[
 U(s)=\frac12\left(\sqrt{\frac{1+s}{1-s}}-1\right),\qquad
 (1-s)U(s)^2=\frac12\bigl(1-\sqrt{1-s^2}\bigr).
\tag{7}
\]
The final parenthesis is the generating function of the first positive return \(\tau\) to zero, by the standard return renewal identity with \(\sum_{j\ge0}\Pr(S_j=0)s^j=(1-s^2)^{-1/2}\).

Let \(N(m)\) count renewals by time \(m\), using independent lengths with distribution \(d_j\), zero initial epoch, independently of \(\tau\). Then \(\sum_m \Pr(N(m)=k-1)s^m=D(s)^{k-1}(1-D(s))/(1-s)\). By (6)–(7) and disjointness of upward and downward cuts, for every \(k\ge1\) there is the exact identity
\[
 \Pr(Z_n\ge k)=\Pr\bigl(\tau\le n,\ N(n-\tau)=k-1\bigr).
\tag{8}
\]
In particular \(\Pr(Z_n>0)=\mathbb E[1_{\{\tau\le n\}}B_{n-\tau}]\). On \(\tau\le n/2\), (4) holds uniformly for \(n-\tau\in[n/2,n]\), and the part with \(\tau>n/2\) is \(O(n^{-1/2})\) by the first-return tail. This proves the first part of (1).

For the second part put \(L=1/4\). For any fixed \(k\ge1\), the cumulative coefficients of \(C(s)^{k-1}\) through \(n\) are asymptotic to \((L\log n)^{k-1}\). This is immediate for \(k=1\); otherwise sandwich the sum over \(k-1\) positive indices with total \(\le n\) between the independent sums with each index \(\le\lfloor n/(k-1)\rfloor\) and each \(\le n\). Use (7) to convolve with the first-return distribution in (5). Positivity bounds this convolution above by the cumulative sum through \(n\); restricting \(\tau\le n/2\) gives its matching lower bound from the cumulative sum through \(\lfloor n/2\rfloor\). Multiplying the half factor by two for the two directions gives
\[
 \mathbb E\binom{Z_n}{k}\sim(L\log n)^{k-1}.
\]
Together with \(\Pr(Z_n>0)\sim 1/(L\log n)\), all conditional raw moments of \(Z_n/(L\log n)\) converge to \(k!\) (terms of lower falling-factorial degree are lower order). These are the moment-determining exponential moments. This proves the conditional law in (1).
# Normal order of the Chalk–Moser coprime-square function, with arbitrary adversarial windows

Research draft, December 18, 2026.

For integers \(x,H\ge1\) let \(f_H(x)\) be the least positive integer \(m\) such that for every integer \(y\in[x,x+H]\) there exist \(0\le i,j<m\) with \(\gcd(x+i,y+j)=1\). Let \(f_\infty(x)\) use all \(y\ge x\). For \(x\) uniform among the integers in \([X,2X)\), we prove
\[
 \frac{f_{H(X)}(x)}{\log\log\min(X,H(X))}
          \ \longrightarrow\ 1\quad\text{in probability} \tag{1}
\]
for **every** choice of positive integer \(H(X)\to\infty\), also allowing \(H(X)=\infty\). In particular \(f_\infty(x)\sim\log\log x\) in natural density. For fixed \(0<a\le1\), the restriction \(x\le y\le x+\lfloor\exp((\log x)^a)\rfloor\) gives normal order \(a\log\log x\).

This treats the function in [Erdős, *On an Elementary Problem in Number Theory*, Canad. Math. Bull. 1 (1958), pp.5–8](https://doi.org/10.4153/CMB-1958-002-9) ([author archive, p.5](https://www.renyi.hu/~p_erdos/1958-06.pdf#page=1), [publisher’s extract](https://www.cambridge.org/core/journals/canadian-mathematical-bulletin/article/on-an-elementary-problem-in-number-theory/AE51B28BC5E3C79E58C6C3ED7122395C)). There \(f=f_\infty\), and the printed sentence after (3) says \(f(x)/\log\log x\to0\) outside a zero-density set, without proof. For the displayed definition this claim cannot hold; (1) gives the exact replacement. Erdős's CRT grid is credited below. His separate pointwise lower and upper orders concern exceptional \(x\) and are not contradicted or closed here. [Erdős’s 1966 review, Part II, problem 4, printed pp.149–150](https://www.renyi.hu/~p_erdos/1966-20.pdf#page=15), repeats the pointwise estimates without the printed density claim. [Moshchevitin’s 2024 slides, p.5](https://ntrg.math.unideb.hu/Moshchevitin2024Talk.pdf#page=5), review the same pointwise bounds. Targeted searches did not locate a correction of the density statement or the sharp window law. The theorem uses integer \(x,y\) and the original quantifier “every \(y\ge x\)” in the unrestricted case.

## 1. A uniform short-list concentration fact

Write \(\omega_Z(n)=\sum_{p\le Z}{\bf1}_{p\mid n}\), using distinct primes. If \(2\le Z\le X^{1/10}\), \(L_Z=\sum_{p\le Z}1/p=\log\log Z+O(1)\) by Mertens, and \(x\) is uniform on \([X,2X)\), then for every fixed integer shift \(i\) (the bound is uniform in \(i\))
\[
  \mathbb E\bigl(\omega_Z(x+i)-L_Z\bigr)^4
                 \ll 1+L_Z^2. \tag{2}
\]
To prove it, expand the fourth power of the sum of \(1_{p\mid x+i}-1/p\). For each prime quadruple, compare the expectation of its centered-factor product with that for independent Bernoulli variables of means \(1/p\), using the same variable for repetitions of a prime. Expanding that product into at most \(2^4\) terms reduces to counting multiples of a product of distinct primes in an integer interval of length \(X+O(1)\). Dividing by the interval's sample size differs from the product of reciprocal primes by \(O(1/X)\), uniformly in shifts, even for repetitions before expansion. Thus the error summed over quadruples is \(O(Z^4/X)=o(1)\). In the independent centered fourth moment, the only surviving terms are four copies of one variable or two copies each of two variables, giving \(O(L_Z+L_Z^2)\). This proves (2).

In particular if \(m=O(L)\), \(L\to\infty\), and \(L_Z=L+o(L)\), then all \(m\) quantities \(\omega_Z(x+i)\), \(0\le i<m\), lie in \([(1-\eta)L,(1+\eta)L]\) except on a probability \(O_\eta(1/L)\), for each fixed \(\eta>0\). Indeed the shift union bound in (2) is \(O_\eta(m/L^2)\). Any given \(x+i\le3X\) has at most a bounded absolute number of distinct primes greater than \(X^{1/10}\), by their product.

## 2. Lower bound: fit the CRT grid inside the allowed window

Let \(L=\log\log\min(X,H)\), with \(\min(X,\infty)=X\), and fix \(0<\epsilon<1/2\). Set \(m=\lfloor(1-\epsilon)L\rfloor\) and \(Z_-=\min(X^{1/10},H^{1/m^2})\), omitting the second entry of the minimum for \(H=\infty\). For sufficiently large \(X\) this cutoff tends to infinity and \(\log\log Z_-=L+O(\log L)\): the two possible logarithmic values are \(\log\log X-\log 10\) and \(\log\log H-2\log m\). Applying (2) with \(\eta=\epsilon/2\) shows that with probability tending to one **every** row \(x+i\), \(0\le i<m\), has at least \((1-\epsilon/2)L\) distinct prime factors \(\le Z_-\). Deleting the \(\pi(m)=o(L)\) primes \(\le m\) still leaves at least \(m\) primes in each row, for all sufficiently large \(L\).

For each row choose \(m\) distinct remaining primes \(p_{ij}\) indexed by columns. All the \(m^2\) primes are distinct: a prime \(>m\) cannot divide two different row integers of difference less than \(m\). The Chinese remainder theorem imposes \(y\equiv -j\pmod{p_{ij}}\) simultaneously, exactly the grid idea used in Erdős's 1958 pointwise examples. Here the first row coordinate \(x\) is **typical and fixed**; only \(y\) is chosen. The modulus is \(\prod_{i,j}p_{ij}\le Z_-^{m^2}\le H\) for finite \(H\). Thus there is an allowed integer \(y\) between \(x\) and \(x+H\) in the chosen residue class; for \(H=\infty\) simply take one at least \(x\). All \(m^2\) gcds then exceed one, proving \(f_H(x)>m\) on the high-probability event.

## 3. Upper bound: one row with negligible small-prime coverage

Now set \(m=\lceil(1+\epsilon)L\rceil\). When \(H<\infty\) put \(Z_+=\min(X^{1/10},H+m)\), and otherwise put \(Z_+=X^{1/10}\). In either case \(\log\log Z_+=L+O(1)\). If \(H+m\le X^{1/10}\), this is because \(H\) is eventually much larger than \(m=O(\log\log H)\); if \(H+m>X^{1/10}\) then \(\log\log H\ge\log\log X-O(1)\). By (2), with probability tending to one each of the \(m\) rows has at most \((1+\epsilon/2)L\) distinct prime factors \(\le Z_+\). In the case \(Z_+=X^{1/10}\), the total count can exceed this by only \(O(1)\).

We now choose a particular row independently of \(y\). Put \(z=\sqrt{\log m}\) and \(Q=\prod_{p\le z}p\). The elementary bound \(Q\le z^z=m^{o(1)}\) suffices, so \(Q\le m\) eventually. Choose \(n_x=x+i(x)\), where \(0\le i(x)<Q\) is the first offset with \(n_x\equiv1\pmod Q\). This row has no prime divisor \(\le z\). For each prime \(p>z\),
\[
       \mathbb P(p\mid n_x)\le 1/p+O(Q/X).
\]
Indeed each progression point \(n_x=1+kQ\) has at most \(Q\) preimages \(x\), all its possible \(k\) form an interval of length \(X/Q+O(1)\), and the condition \(p\mid1+kQ\) specifies one residue class modulo \(p\). Consequently
\[
 \mathbb E\sum_{\substack{z<p\le m\\p\mid n_x}}\frac1p
        \ll \sum_{p>z}\frac1{p^2}+\frac{Qm}{X}=o(1).
\]
By Markov's inequality the sum is \(o(1)\) in probability. For **every** interval of \(m\) consecutive candidate column values \(y+j\), these small primes can cover at most
\[
       \sum_{\substack{z<p\le m\\p\mid n_x}} (m/p+1)
           \ \le m\,o(1)+\pi(m)=o(m)
\]
columns on a high-probability event depending only on \(x\), uniformly in \(y\). Primes \(>m\) each cover at most one column. If a column argument \(y+j\ne n_x\) shares a prime with \(n_x\), that prime divides their difference. For finite \(H\) the difference is at most \(H+m\) in absolute value. Thus in the case \(Z_+=H+m<X^{1/10}\) all useful large primes counted for unequal arguments are within \(Z_+\); in all other cases the total prime count differs from the truncated one by \(O(1)\). The possibility \(y+j=n_x\) contributes at most one extra covered column and does not need a cap on its prime factors.

Combining the two high-probability events, the number of potentially noncoprime columns in the selected row is at most \((1+\epsilon/2)L+o(L)+O(1)<m\), uniformly for every allowed \(y\). This proves \(f_H(x)\le m\), completes (1), and includes \(H=\infty\). The statement in natural density follows by dyadic decomposition, since \(\log\log x=\log\log X+o(1)\) uniformly on \([X,2X)\). For the continuous prescription \(H(x)=\lfloor\exp((\log x)^a)\rfloor\), monotonicity of \(f_H(x)\) in \(H\) sandwiches a dyadic block between its two endpoint windows; both have the stated scale.

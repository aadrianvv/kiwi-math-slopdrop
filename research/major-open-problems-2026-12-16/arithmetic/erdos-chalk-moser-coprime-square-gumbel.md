# Reflected Gumbel law for the Chalk–Moser coprime-square function

Research draft, December 18, 2026. Use the integer \(f_H(x)\) of the companion notes, the least square side allowing a coprime pair for every \(y\in[x,x+H]\). Sample \(x\) uniformly on the integers of \([X,2X)\), and let \(H=H(X)\to\infty\), allowing infinity. Put
\[
 L=\log\log\min(X,H),\qquad
 a_L=\sqrt{\frac{L}{2\log L}},\qquad
 c_L=L-\sqrt{2L\log L}
      +a_L\left(\frac32\log\log L+\gamma+\frac12\log\pi\right),
\]
where \(\gamma\) is Euler's constant.

**Theorem.** Uniformly in the sense of every admissible choice of \(H(X)\), for each \(s\in\mathbb R\)
\[
       \mathbb P\!\left(\frac{f_H(x)-c_L}{a_L}>s\right)
                       \longrightarrow \exp(-e^s).
       \tag{1}
\]
Thus the exact fluctuation law is reflected Gumbel. This is an addendum to the two companion notes on normal order and sharp second order, which give the primary context for [Erdős, CMB 1 (1958), DOI 10.4153/CMB-1958-002-9](https://doi.org/10.4153/CMB-1958-002-9). It is not a worst-case bound.

## 1. Modeling at two roughness scales

Use \(M=\lceil2L\rceil\) rows, \(Y=\min(X,H)^{1/L^6}\), and the modeled prime counts \(N_i\) from \(L^4<p\le Y\), as in the second-order proof. Take the two roughness cutoffs
\[
              z_-=\sqrt L/(\log L)^3,\qquad
              z_+=\sqrt L(\log L)^3,\qquad
              Q_\pm=\prod_{p\le z_\pm}p .
\]
The proof of the labeled-pattern coupling in the second-order note applies unchanged conditional on \(x\bmod Q_+\): it used only that the conditioning primes are below \(L^4\), are coprime to every modeled prime, and \(Q_+=X^{o(1)}\), the last following already from \(Q_+\le z_+^{z_+}\). Thus in total variation the array of \(N_i\) and the residue can be replaced by independent iid Poisson \(\mu=L+O(\log L)\) counts and a uniform residue mod \(Q_+\). Both rough-row sets are functions of that residue. The residual count estimate of the second-order note is unchanged: for \(B=\min(3X,H+M)\), or \(B=3X\) when \(H=\infty\), all \(M\) rows have at most \(K\log L\) distinct prime factors in \(\{p\le L^4\}\cup\{Y<p\le B\}\) with probability tending to one, for a sufficiently large fixed \(K\).

For \(m\sim L\) and sign \(\pm\), write \(U_\pm(m)=\{i<m:\gcd(x+i,Q_\pm)=1\}\). Under a uniform residue their row counts satisfy
\[
    |U_\pm(m)|\sim n_L,\qquad n_L=\frac{2e^{-\gamma} L}{\log L},
        \quad\text{in probability}. \tag{2}
\]
Indeed the fixed-small-prime truncation and averaged pair Euler product proof of §2 in the second-order note only used \(z\to\infty\) and \(m\prod_{p\le z}(1-1/p)\to\infty\). Apply it separately for \(z_-,z_+\). The exact Mertens product asymptotic is \(e^{-\gamma}/\log z_\pm\), and \(\log z_\pm\sim(\log L)/2\). This yields (2).

Let \(q_L>0\) solve \(n_L\overline\Phi(q_L)=1\), where \(\overline\Phi\) is the standard normal upper tail, and put \(a=\sqrt L/q_L\), \(c=L-\sqrt L q_L\). For fixed \(s\), if \(k=c+sa+o(a)\) is rounded to an integer, then
\[
           \mathbb P\{\mathrm{Poisson}(\mu)\le k\}
                            \sim e^s/n_L . \tag{3}
\]
For the complete prefactor let \(w=(\mu-k)/\sqrt\mu=q_L-s/q_L+o(1/q_L)\). Stirling gives point mass at \(k\) asymptotic to \((2\pi L)^{-1/2}e^{-w^2/2}\): the entropy exponent differs from \(w^2/2\) by \(O(w^3/\sqrt L)=o(1)\). For \(j\le C\sqrt\mu/w\) with \(C\) fixed, the ratio of mass at \(k-j\) to mass at \(k\) is
\[
     \prod_{\ell=0}^{j-1}(k-\ell)/\mu
          =e^{-jw/\sqrt\mu}(1+o(1))
\]
uniformly, by expansion and \(j^2/L=O(1/w^2)\). Beyond this block the ratio is bounded by \((k/\mu)^j\), so its sum is at most \(O(e^{-C}\sqrt\mu/w)\). Sum the block and let \(C\to\infty\); the total tail is the point mass times \((1+o(1))\sqrt\mu/w\). The normal Mills estimate gives (3). Rounding or changing the comparison from \(<\) to \(\le\) changes \(k\) by \(O(1)=o(a)\) and so does not affect it.

Given either rough set in the independent model, its minimum has the usual iid survival. Consequently (2)–(3) give
\[
     \mathbb P\{N_i\ge c+sa+o(a)\text{ for every }i\in U_\pm(m)\}
                  \longrightarrow e^{-e^s},
       \qquad m=\lfloor c+sa\rfloor ,
       \tag{4}
\]
including strict interpretations of the integer threshold. Joint TV transfer also gives (4) in the real model.

## 2. A coprime-square sandwich with errors below the fluctuation scale

Fix \(m=\lfloor c+sa\rfloor\sim L\). For the upper bound take any \(z_+\)-rough row with \(N_i\le m-d_L\), where
\[
       d_L=\left\lceil K\log L\,(m/z_++3)+2\right\rceil=o(a).
\]
On the high-probability residual count event from §1, every column of a given \(y\)-interval with a common prime \(>m\) and a different row/column argument is accounted for by the modeled count plus at most \(K\log L\) residual primes. A large prime blocks at most one column and is at most \(B\) for different arguments. Small common primes are all greater than \(z_+\) and block at most \(K\log L\,(m/z_++1)\) columns. There may be one equal-argument column, adding at most one. The bound \(d_L\) makes the number of blocked columns less than \(m\). This seals the upper side uniformly in every allowed \(y\).

For the lower bound, first impose the residues \(y\equiv0\bmod Q_-\). Any nonrough row has a prime \(p\le z_-\), which then blocks at least \(\lfloor m/p\rfloor\ge \lfloor m/z_-\rfloor\) columns. Uniformly over all \(M\) rows, \(N_i\ge L-O(\sqrt{L\log L})\) with probability tending to one by the Poisson coupling and (5) in the second-order note with any constant \(>1\) and a union bound. The modeled-cell deficit of any row is therefore \(O(\sqrt{L\log L})\), whereas \(m/z_-\asymp\sqrt L(\log L)^3\). Every nonrough row has enough modeled prime factors to block all of its remaining columns, regardless of how the other small primes affect that row. If all \(z_-\)-rough rows satisfy \(N_i\ge m\), they can block every one of their columns too.

Concretely, assign to each still-unblocked cell a distinct modeled prime from its row, and impose \(y\equiv-j\bmod p\) for column \(j\). A modeled prime cannot divide two different rows and is coprime to \(Q_-\); thus CRT applies to these and the prescribed small-prime residues. At most \(m^2\) modeled primes were used. For finite \(H\) the modulus is at most \(Q_-Y^{m^2}\le H\) eventually: \(\log Q_-\le z_-\log z_-=o(\log H)\), since \(\log H\ge e^L\), and \(m^2\log Y\le (m^2/L^6)\log H=o(\log H)\). Some permissible \(y\) satisfies the congruences, and all \(m^2\) gcds exceed one. If \(H=\infty\) there is no modulus restriction.

The two implications squeeze \(\mathbb P(f_H(x)>m)\) between the lower-side survival in (4) at \(m\), minus \(o(1)\), and the upper-side survival at \(m-d_L\), plus \(o(1)\). Both tend to \(e^{-e^s}\). Finally the normal Mills inversion gives
\[
 q_L=\sqrt{2\log n_L}
       -\frac{\log\log n_L+\log(4\pi)}
              {2\sqrt{2\log n_L}}
       +o(1/\sqrt{\log L}).
\]
Substituting \(\log n_L=\log L-\log\log L+\log2-\gamma\) yields \(c=c_L+o(a_L)\) and \(a/a_L\to1\). This proves (1).

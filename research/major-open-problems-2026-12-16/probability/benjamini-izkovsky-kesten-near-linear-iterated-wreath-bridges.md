# Nearly linear bridge displacement on a fixed amenable Cayley graph

This companion strengthens the quantitative negative answer to [Benjamini–Izkovsky–Kesten, Open problem 2](https://arxiv.org/pdf/math/0605050#page=8). It does not replace the exact order for all times in the finite-lamp \(\mathbb Z^d\)-base companion. Here the gain to almost linear scale on a single fixed graph is along a deterministic subsequence, not all times.

Let \(G_0=\mathbb Z\wr\mathbb Z_2\), and recursively \(G_j\) be the lamplighter group with base \(G_{j-1}\) and lamp group \(\mathbb Z_2\), with simple random walk on a fixed finite Cayley generating set as in Erschler's return theorem. For every fixed \(j\ge1\) there is a constant \(c_j>0\) and a sequence of lengths \(N\to\infty\), multiples of four, for which the simple random walk bridge at its midpoint has
\[
  \mathbb P\!\left(d(e,X_{N/2})\le c_j\,R_j(N)\mid X_N=e\right)
     \le \exp(-c_j R_j(N)),\qquad
  R_j(N)=\frac{N}{(\log_j N)^3\prod_{\ell=1}^{j-1}\log_\ell N}.
\tag{1}
\]
Here \(\log_\ell\) is the iterated natural logarithm. In particular already \(G_2\) has bridge midpoint displacement at least \(cN/[\log N(\log\log N)^3]\) on the same deterministic subsequence, exceeding \(N/(\log N)^{1+\epsilon}\) for each fixed \(\epsilon>0\), with probability tending to one. The maximum is of course at least the midpoint.

**Priority and input.** [Erschler, *Isoperimetry for wreath products of Markov chains and multiplicity of selfintersections of random walks* (2006), Theorem 2(3), printed p. 571](https://link.springer.com/content/pdf/10.1007/s00440-005-0495-7.pdf#page=12) gives \(-\log p_{2n}(e,e)\asymp n/(\log_j n)^2\) on these exact groups, in the coarse two-sided sense of its §2 notation. We also credit its §7 and Theorem 3 for the bridge square identity and the order \(n^{1/3}\) random-loop drift in the one-level \(\mathbb Z\)-base case. The result here extracts nearly linear *bridge* displacements from the return estimate by summing dyadic decrements, without a sharp return constant or a derivative estimate. Unconditioned drift results do not give (1).

Write \(\psi(m)=-\log p_{2m}(e,e)\). By reversibility \(p_{2m}(e,x)\le p_{2m}(e,e)\): write convolution at time \(m\), apply Cauchy–Schwarz, and use the identical time-\(m\) \(L^2\) norms of all starts. The bridge denominator at length \(4m\) is \(p_{4m}(e,e)\), so for a Cayley ball of radius \(r\) and at most \(C^r\) vertices (increase \(C\) to absorb prefactors for \(r\ge1\)),
\[
 \mathbb P(d(e,X_{2m})\le r\mid X_{4m}=e)
   \le \exp(r\log C -2\psi(m)+\psi(2m)).
\tag{2}
\]
For \(u_k=\psi(2^k)/2^k\), the doubled even-time return inequality \(p_{4m}(e,e)\ge p_{2m}(e,e)^2\) gives \(u_k\ge u_{k+1}\). Amenable return asymptotics give \(u_k\to0\), and the lower bound above gives \(u_k\ge C_j g_j(k)\) for all large \(k\), where \(g_1(x)=x^{-2}\) and \(g_j(x)=(\log_{j-1}x)^{-2}\) for \(j>1\). There must be infinitely many \(k\) with
\[
 u_k-u_{k+1}\ \ge\ (C_j/2)(g_j(k)-g_j(k+1)):
\]
otherwise sum the reverse strict inequalities from \(k\) to infinity, contradicting \(u_k\ge C_jg_j(k)\). The right-hand model difference is comparable to \(k^{-3}\) when \(j=1\) and to \(1/[k(\log_{j-1}k)^3\prod_{\ell=1}^{j-2}\log_\ell k]\) for \(j>1\), by differentiating \(g_j\) and comparing on \([k,k+1]\). For \(m=2^k\) on this subsequence, \(2\psi(m)-\psi(2m)=2^{k+1}(u_k-u_{k+1})\) is therefore at least a constant times \(R_j(4m)\). Insert \(r=\lfloor c R_j(4m)\rfloor\) in (2) with sufficiently small \(c\); adjust the constant in (1) to absorb rounding. No upper occupancy bound sharper than the deterministic linear bound or full-sequence lower bound is claimed.

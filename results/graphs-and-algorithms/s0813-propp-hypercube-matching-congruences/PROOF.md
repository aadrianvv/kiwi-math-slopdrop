# Propp's hypercube matching count modulo powers of two, and its prime-line analogue

For a prime \(p\), let \(F_p(n)\) count partitions of \(\mathbb F_p^n\) into affine coordinate lines (each line has \(p\) points). For \(p=2\) it counts perfect matchings of the ordinary \(n\)-cube. For every integer \(s\ge1\),
\[
\boxed{\quad n\ge (p-1)\binom{s+1}{2}
\quad\Longrightarrow\quad
F_p(n)\equiv n^{p^{s-1}}\pmod {p^s}.\quad}
\tag{1}
\]
In particular, at \(p=2\) the right-hand side is \(0\) for even \(n\) and \(1\) for odd \(n\), giving convergence on the two parity classes in the 2-adic metric. For general \(p\) it is the reduction modulo \(p^s\) of the Teichmüller lift of \(n\bmod p\) (and zero when \(p\mid n\)). The same method gives an exact finite quotient formula modulo \(p^s\) for every \(n\), including before the bound in (1).

**Historical scope.** [Propp, Enumeration of Matchings (1999), Problem 19 and ensuing progress, p. 278](https://faculty.uml.edu/jpropp/matchings.pdf#page=24) records Lovász's mod-two translation-orbit parity proof, and specifically says similar reasoning should give residues modulo any higher power of two. This note proves that modular prediction, with a uniform quantitative simplification for all large \(n\), not the separate request for an ordinary exact product or count at arbitrary size. The paper's [2015 author update, pp. 31–32](https://faculty.uml.edu/jpropp/eom.pdf#page=32) repeats the modular prediction and separately cites Clark–George–Porter's asymptotic for the magnitude. [OEIS A005271](https://oeis.org/A005271) lists the ordinary exact initial counts. Targeted searches did not locate the higher-power stabilization theorem or its prime-line extension. The initial orbit idea is explicitly Lovász's.

## 1. Quotient formula

Encode a line partition by its direction function \(f:\mathbb F_p^n\to[n]\): membership in a line in direction \(i\) is encoded by
\[
f(x)=i\ \Longrightarrow\ f(x+c e_i)=i\quad\text{for every }c\in\mathbb F_p.
\]
Conversely this condition makes the indicated coordinate lines a partition. Translation acts on these direction functions; a stabilizer \(H\) of codimension \(d\) yields an orbit of size \(p^d\), so only \(d<s\) contributes modulo \(p^s\).

Fix \(d\) and \(V=\mathbb F_p^d\). Such functions are \(g\circ L\) for a surjection \(L:\mathbb F_p^n\to V\) with kernel \(H\) and a function \(g:V\to[n]\) having trivial translation period. Each partition direction function of stabilizer codimension \(d\) is represented by exactly \(|\mathrm{GL}(d,p)|\) such pairs, corresponding to isomorphisms \(\mathbb F_p^n/H\to V\). For a nonempty fiber block \(A\subseteq V\), let \(P_A=\{v:A+v=A\}\), its translation-period subspace. Trivial period for \(g\) is equivalent to \(\bigcap_{A\in\mathcal P}P_A=\{0\}\) for its nonempty fiber partition \(\mathcal P\).

Let \(k=|\mathcal P|\). Assign distinct coordinate directions to its blocks in \((n)_k\) ways. Write \(v_i=L(e_i)\). The line condition is exactly \(v_i\in P_A\) for the direction label \(i\) of \(A\); there is no restriction for unused labels. For a subspace \(W\le V\) of dimension \(r\), the number of such choices with all \(v_i\in W\) is
\[
p^{r(n-k)}\prod_{A\in\mathcal P}|W\cap P_A|.
\]
Möbius inversion on subspaces to impose surjectivity gives the exact number of functions with stabilizer codimension \(d\):
\[
\frac{1}{|\mathrm{GL}(d,p)|}
\sum_{\substack{\mathcal P\text{ a partition of }V,\ k=|\mathcal P|\le n\\
                 \bigcap_AP_A=\{0\}}}
(n)_k\sum_{W\le V}(-1)^{d-\dim W}p^{\binom{d-\dim W}{2}}
       p^{(\dim W)(n-k)}\prod_{A\in\mathcal P}|W\cap P_A|.
\tag{2}
\]
This uses the standard subspace-lattice Möbius number \(\mu(W,V)=(-1)^u p^{\binom u2}\) for \(u=d-\dim W\), obtainable by induction from the Gaussian binomial theorem. Sum (2) over \(0\le d\le\min(n,s-1)\) for the exact residue. In particular for each fixed modulus the finite subspaces and partitions in this recipe do not depend on \(n\), except for the simple cutoffs. The division is of an integer numerator by its exact group multiplicity.

## 2. Only the zero image contributes in the stable range

Write \(G_d=\prod_{j=1}^d(p^j-1)\), \(G_0=1\); then \(|\mathrm{GL}(d,p)|=p^{\binom d2}G_d\). For \(d\ge1\), \(1\le k\le p^d\) has base-\(p\) digit sum at most \((p-1)d\), and \((n)_k=k!\binom nk\). Thus
\[
v_p((n)_k)\ \ge\ v_p(k!)\ \ge\ k/(p-1)-d .
\]
For \(W\) of positive rank \(r\), the valuation of its summand after dividing by \(|\mathrm{GL}(d,p)|\) is therefore at least
\[
k/(p-1)-d+r(n-k)-\binom d2
\ \ge\ n/(p-1)-d-\binom d2 .
\]
All ignored factors have nonnegative valuation. Under (1) this is at least \(s\) for every \(d<s\). The \(d=0\) quotient has no positive rank terms. Hence all terms except \(W=\{0\}\) vanish modulo \(p^s\), also viewed as rational congruences in the localization with \(p\)-integral denominators.

For \(W=\{0\}\) every compatible column vector is zero, so the residual factor \(\sum_\mathcal P (n)_k\) is the number of all \(g:V\to[n]\) with trivial period. This is
\[
\sum_{e=0}^d {d\brack e}_p(-1)^e p^{\binom e2} n^{p^{d-e}},
\]
by another subspace Möbius inversion: a function invariant under an \(e\)-dimensional subspace has \(p^{d-e}\) independent values. The scalar \(\mu(0,V)/|\mathrm{GL}(d,p)|=(-1)^d/G_d\). Put \(r=d-e\) and use \({d\brack e}_p=G_d/(G_e G_r)\). Then the sum over \(d<s\) gives the polynomial
\[
P_s(n)=\sum_{r=0}^{s-1}\frac{(-1)^r n^{p^r}}{G_r}
  \sum_{e=0}^{s-1-r}\frac{p^{\binom e2}}{G_e}
=\sum_{r=0}^{s-1}
  \frac{(-1)^r p^{\binom{s-r}{2}}}{G_r G_{s-1-r}}n^{p^r}.
\tag{3}
\]
The inner sum telescopes to \(p^{\binom{M+1}{2}}/G_M\) if its upper index is \(M\), since \(G_M=G_{M-1}(p^M-1)\). Also \(P_s(1)=1\) exactly: in the pre-reindexing expression a one-color function has full period, so only \(d=0\) contributes.

For any integer \(n\), Fermat's congruence and iteration of \(p\)-th powers give \(n^{p^r}\equiv n^{p^{s-1}}\pmod {p^{r+1}}\) for \(r<s\). Multiplying by the corresponding coefficient in (3) upgrades this to modulo \(p^s\), because \(r+1+\binom{s-r}{2}\ge s\). Thus \(P_s(n)\equiv P_s(1)n^{p^{s-1}}\pmod{p^s}\), proving (1).

**Checks.** The accompanying [independent replay](propp-hypercube-prime-line-congruences-replay.js) compares (2) with the seven known binary counts modulo \(2^s\) for \(1\le s\le4\), and with small directly enumerated coordinate-line covers for \(p=3,5\). It also checks the stabilization against (2) in 20 instances for \(p=2,3,5\). None of these checks is used in the proof.
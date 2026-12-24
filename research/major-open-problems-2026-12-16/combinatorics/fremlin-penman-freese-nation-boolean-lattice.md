# An alternate derivation of the Fremlin–Penman limit \(2/\sqrt3\)

**Priority correction (18 December 2026). Unranked alternate derivation; not a new closure.** [Alman–Li, FOCS 2025, arXiv Appendix C, Lemma C.1 and Theorem C.2](https://arxiv.org/pdf/2509.14489#page=55) already prove the exact maximum local OR-cover degree base for disjointness. Their proof of the upper bound also credits Nederlof–Węgrzycki (2021). This is the same exponent as the Freese–Nation problem: after complementing the second endpoint, disjointness becomes inclusion. Any sound rectangle of comparable pairs has one common intermediate set (the union of the lower sets), which can be added to endpoint lists at cost at most twice the maximum local degree. Conversely each hub (Y) in Freese–Nation lists gives a sound rectangle by pairing all vertices below it listing (Y) with all above it listing (Y), with local degree at most the maximum list length. Thus the parameters agree up to a factor of two. [This later circuit survey, Example 9.12](https://arxiv.org/pdf/2612.05835#page=67) makes the local-cover interpretation and the exact antecedent explicit. The derivation below is retained only as an exposition in the original poset notation.

## 1. Problem, scope, and prior

Let \(B_d=(2^{[d]},\subseteq)\), and let \(L_d\) be the least integer \(L\) for which there are lists \(f(X)\subseteq B_d\) of size at most \(L\), such that for every \(X\subseteq Z\) there is a common listed set \(Y\) with \(X\subseteq Y\subseteq Z\). The convention of D. H. Fremlin and D. B. Penman is \(\operatorname{FN}(B_d)=L_d+1\). Their [BCC18.1 (July 2001), final question in Cameron's conference compilation, pp. 48–49](https://webspace.maths.qmul.ac.uk/p.j.cameron/bcc/allprobs.pdf#page=49), also in [the editor's contemporaneous conference report, pp. 1–2](https://www.researchgate.net/publication/2405769_Problems_from_the_Eighteenth_British_Combinatorial_Conference), asks for \(\lim_{d\to\infty}\operatorname{FN}(B_d)^{1/d}\) and gives the prior interval \([2/\sqrt3,\sqrt[3]3]\).

**Theorem.** There are absolute constants \(C,c>0\) such that for every positive \(d\),
\[
 c(2/\sqrt3)^d\le \operatorname{FN}(B_d)\le (d+1)^C(2/\sqrt3)^d.
\]
In particular the limit asked for is \(2/\sqrt3\). The matching upper rate and the lower rate are both prior by the translation above.

The rank-specific hub sampling adapts [Bhattacharyya–Grigorescu–Jung–Raskhodnikova–Woodruff (2009), *Transitive-Closure Spanners of the Hypercube and the Hypergrid*, Lemma 3.1](https://eccc.weizmann.ac.il/report/2009/046/download/#page=5). Their objective is **total** number of edges, unlike the maximum list length here. A hub need not list the vertices who list it. Related rectangle covers for the disjointness matrix also optimize **total** size, e.g. [Chistikov–Iván–Lubiw–Shallit (2016)](https://arxiv.org/abs/1509.07588). The optimization below balances the *per-endpoint* costs; Appendix C of Alman–Li already treats this objective in the equivalent disjointness formulation.

## 2. Rank-pair arithmetic and the construction

For integers \(0\le i\le k\le j\le d\), put
\[
 H_{ijk}=\binom{j-i}{k-i},\quad
 A_{ijk}=\frac{\binom{d-i}{k-i}}{H_{ijk}}=
           \frac{\binom{d-i}{j-i}}{\binom{d-k}{j-k}},\quad
 B_{ijk}=\frac{\binom{j}{k}}{H_{ijk}}=
           \frac{\binom{j}{i}}{\binom{k}{i}}.
\]
Define
\[
 \Lambda_d=\max_{0\le i\le j\le d}\ \min_{i\le k\le j}\ \max(A_{ijk},B_{ijk}).
 \tag{1}
\]
We show \(L_d\le 21(d+1)^3\Lambda_d\). For this purpose fix \(i,j\), and choose \(k\) attaining the minimum, with \(M=\max(A_{ijk},B_{ijk})\ge1\). Independently select every \(k\)-set as a hub with probability \(p=\min(1,10(d+1)/H_{ijk})\). For each \(i\)-set \(X\), list all selected hubs containing \(X\); for each \(j\)-set \(Z\), list all selected hubs contained in \(Z\). There are \(H_{ijk}\) possible hubs for every pair \(X\subseteq Z\) of the specified ranks. If \(p=1\), coverage is certain and each list has size at most \(10(d+1)M\). Otherwise the probability any pair is missed is at most \(3^d e^{-10(d+1)}\), since there are \(3^d\) ordered comparable pairs in the cube in all.

Each individual list in the latter case is a sum of independent indicators of mean at most \(T=10(d+1)M\). Its probability of exceeding \(2T\) is at most \(e^{-(2\log 2-1)T}\), by applying Markov's inequality to \(2^{\text{list size}}\). There are at most \(2^{d+1}\) lists for this pair of ranks; the two failure probabilities summed are less than one. So a successful choice exists for each rank pair. For \(i=j\), necessarily \(k=i\), and the construction just lists \(X\) at itself. Here no two distinct \(X,Z\) of that rank are comparable. Taking the union of the lists over the at most \((d+1)^2\) rank pairs proves the claimed upper bound.

For the lower bound, let \(N_{ij}\) count comparable pairs of ranks \(i,j\). Suppose every list has size at most \(L\). Pairs witnessed by a rank-\(k\) hub are at most \(L\binom di\binom{d-k}{j-k}=L N_{ij}/A_{ijk}\), by first counting the possible lower endpoint incidences and then all upper endpoints of one incidence. Counting upper endpoint incidences instead gives the bound \(L N_{ij}/B_{ijk}\). Hence
\[
 1\le L\sum_{k=i}^j\frac{1}{\max(A_{ijk},B_{ijk})}.
 \tag{2}
\]
In particular when \(d=6r,i=2r,j=4r\), the two ratios are equal at \(k=3r\) to \(M_r=\binom{4r}{r}/\binom{2r}{r}\). For \(k\ge3r\), successive \(A\)-ratios grow by \((d-k)/(j-k)\ge3\) wherever the next ratio is defined. The \(B\)-ratios behave by reflection for \(k\le3r\). Thus (2) gives \(L_{6r}\ge M_r/2\), and Stirling yields \(M_r\sim\sqrt{2/3}\,(2/\sqrt3)^{6r}\). For dimensions between multiples of six use monotonicity of \(L_d\): restricting to a coordinate subcube with other bits fixed to zero preserves the whole interval between any comparable endpoints there, so outside labels may be discarded.

## 3. The entropy balance and its exact maximum

Set \(x=i/d,\ y=(j-i)/d,\ z=1-j/d,\ u=(k-i)/d,\ v=y-u\). Write \(\phi(t)=t\log t\), with \(\phi(0)=0\). The logarithms of \(A_{ijk}\) and \(B_{ijk}\), divided by \(d\), differ by \(O(\log(d+1)/d)\), uniformly over the ranks, from
\[
 \begin{split}
 A(u)&=\phi(y+z)-\phi(y)+\phi(v)-\phi(v+z)
      =\int_v^y\log(1+z/t)\,dt,\\
 B(u)&=\phi(y+x)-\phi(y)+\phi(u)-\phi(u+x)
      =\int_u^y\log(1+x/t)\,dt .
 \end{split}
 \tag{3}
\]
This follows from the uniform log-binomial estimate \(\log\binom mk=m[-(k/m)\log(k/m)-(1-k/m)\log(1-k/m)]+O(\log(m+1))\) (with the zero-size case interpreted as zero). Rounding a continuous hub fraction to the nearest admissible rank also changes (3) by \(O(\log(d+1)/d)\), uniformly, because \(\phi\) has that modulus at distance \(1/d\). Thus it suffices to compute
\[
 \max_{\substack{x,y,z\ge0\\ x+y+z=1}}
 \min_{0\le u\le y}\max(A(u),B(u)).
 \tag{4}
\]

At the boundary \(x y z=0\), the inner minimum is zero by using an endpoint (if \(y=0\), the only choice). In the interior, \(A(u)\) increases strictly and \(B(u)\) decreases strictly, so the minimizing \(u\) is their unique crossing and is interior. Fix \(y\), and view \(z=1-y-x\). We show the balanced value is strictly decreasing when \(x>z\); symmetry then gives a maximum at \(x=z\).

At the crossing for \(x>z\) one has \(u>v\), since at \(u=v\) the second integral in (3) is larger. In addition \(x/u>z/v\). To prove this, for the moment hold \(u,v,z\) fixed and let \(x_0=uz/v\). Write \(r=u/v>1\), \(\kappa=z/v>0\), and \(f(s)=\log(1+\kappa/s)\) on \([1,\infty)\). When \(x=x_0\), the two integrals in (3) are
\[
 v\int_1^{1+r} f(s)\,ds,\qquad vr\int_1^{1+1/r} f(s)\,ds.
\]
The first is strictly bigger: set \(t=1+r^2(s-1)\) on \(1\le s\le1+1/r\). There \(s\le t\le rs\), and \(t f(t)\ge s f(s)\) because \(w\log(1+\kappa/w)\) is increasing in \(w>0\) (differentiate and use \(\log(1+a)>a/(1+a)\) for \(a>0\)). Consequently \(r^2 f(t)\ge r f(s)\), with strict inequality in the interior. Since \(B\) increases with \(x\) when \(u,v\) are held fixed, equality \(A=B\) forces \(x>x_0\).

Now write
\[
 \alpha=\log(1+x/u),\quad\beta=\log(1+z/v),\quad
 p=\log(1+u/(v+z)),\quad q=\log(1+v/(u+x)).
\]
The last result gives \(\alpha>\beta\), and \(u>v,\ x>z\) give \(p>q\). The partial derivatives of \(A\) in \(u,x\) (with \(y\) fixed and \(z=1-y-x\)) are \(\beta,-p\), and those of \(B\) are \(-\alpha,q\). Implicit differentiation of the crossing gives \(du/dx=(p+q)/(\alpha+\beta)\), so the derivative of its value is
\[
 -p+\beta\frac{p+q}{\alpha+\beta}
 =\frac{\beta q-\alpha p}{\alpha+\beta}<0.
\]
This proves the claimed maximum at \(x=z=(1-y)/2\), where \(u=v=y/2\). The value there is
\[
 \phi((1+y)/2)-\phi(y)+\phi(y/2)-\phi(1/2),
\]
whose derivative is \(\tfrac12\log((1+y)/(4y))\). It is maximized at \(y=1/3\), and substitution gives \(\log(2/\sqrt3)\). This evaluates (4), establishes \(\Lambda_d\le (d+1)^{O(1)}(2/\sqrt3)^d\) via the uniform estimate and rounding, and completes the proof.

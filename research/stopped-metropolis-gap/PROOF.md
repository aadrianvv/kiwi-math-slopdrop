# Sharp relaxation for a geometrically stopped random-walk target

Research manuscript, 15 December 2026. The proof does not depend on computational checks.

## 1. Statement and the question

[Aldous, “Metropolis on Cayley graphs” (March 2009)](https://www.stat.berkeley.edu/~aldous/Research/OP/cayley.html) takes simple random walk on a finite Cayley graph, stops it at \(T_p-1\) for an independent geometric \(T_p\) on \(\{1,2,\ldots\}\) with parameter \(p\), and uses its resulting law as the Metropolis stationary measure. The last item (labelled (ii) a second time on the source page; called (iii) here) asks for a decreasing upper bound on the relaxation time in terms of \(p\) and graph parameters. The source's \(\tau(\infty)\) is not defined. The bound below only needs the degree, so makes no choice between its possible interpretations.

Let \(P\) be a finite irreducible reversible Markov kernel with stationary probability \(\pi\), a starting vertex \(o\), and at least two states. Fix a real \(d\ge2\) such that \(P(x,y)\ge1/d\) whenever \(x\ne y\) and \(P(x,y)>0\). Holding probabilities are unrestricted. For \(0<p<1\), put \(r=1-p\) and let
\[
 \mu_x=p\sum_{j=0}^{\infty}r^j P^j(o,x),\qquad
 u_x=\mu_x/\pi_x,\qquad
 M(x,y)=P(x,y)\min(1,u_y/u_x)\quad(x\ne y).
\]
The diagonal makes \(M\) stochastic. This is the usual Metropolis–Hastings kernel with proposal \(P\) and target \(\mu\), because \(P\) is reversible. Write \(1=\lambda_1(M)>\lambda_2(M)\ge\cdots\ge\lambda_{\min}(M)\), and use the right-gap convention \(\tau_+=1/(1-\lambda_2(M))\), as in the direct comparison with Aldous's question.

Define
\[
 a=\frac{d-\sqrt{d^2-4(d-1)r^2}}{2(d-1)r},\qquad b=(d-1)a,\qquad g_d(p)=\frac{(1-\sqrt b)^2}{d}.
 \tag{1}
\]
Here \(a\) is the smaller root of \(a=(r/d)(1+(d-1)a^2)\), and \(0<a\le b<1\).

**Theorem.** The relaxation time satisfies
\[
 \tau_+\ \le\ \frac1{g_d(p)}=\frac{d}{(1-\sqrt b)^2}.
 \tag{2}
\]
The same upper bound also holds for the absolute relaxation time \(1/\bigl(1-\max\{\lambda_2(M),|\lambda_{\min}(M)|\}\bigr)\). For each integer \(d\ge2\) and each fixed \(p\in(0,1)\), (2) is the exact supremum already over finite connected simple \(d\)-regular Cayley graphs, for either convention. In fact along every sequence of these graphs of girth tending to infinity, both relaxation times converge to the displayed bound.

In particular (2) applies to simple random walk on any finite connected graph of maximum degree at most \(d\), using Hastings adjustment when the graph is not regular. For fixed integer \(d\), its right side is strictly decreasing in \(p\). Its sharp small-\(p\) asymptotics are
\[
 \frac1{g_2(p)}\sim\frac4p,\qquad
 \frac1{g_d(p)}\sim\frac{4(d-2)^2}{d\,p^2}\quad(d\ge3).
 \tag{3}
\]
As \(p\uparrow1\) the bound tends to \(d\). The assertions are for \(p>0\); on each particular Cayley graph at \(p=0\), the question defines the target to be uniform and the chain is the original walk. The universal envelope need not stay finite as \(p\downarrow0\) when graph size is unbounded. The excluded degree-one Cayley graph is \(K_2\), where the other eigenvalue is \(-r\), so \(\tau_+=1/(2-p)\le1\) and the absolute relaxation time is \(1/p\).

This is an answer to item (iii), not to be counted again as a nonmonotonicity or impossibility example for the other items. [Ferudun, *On Aldous's Question about the Metropolis Chain on Cayley Graphs*, 9 October 2026, §7 Remark 7.1](https://eulersolve.org/papers/amr-096-0008/paper.pdf?v=c5507e4880c4#page=15) addresses the first two items, gives lower constraints on a decreasing envelope, and explicitly leaves item (iii) open; its comparison upper bound (14) uses \(\tau(0)\max\mu/\min\mu\) and is not decreasing. Its degree-\(d\) endpoint limit and known complete-graph calculation are not new here. This question also differs from the [Aldous–Fill extremal problem for ordinary random walk on regular graphs](https://arxiv.org/abs/2609.06818): in our result \(p>0\) and the stationary law is the stopped law, not the uniform law.

## 2. Resolvent ratios

The row probability \(\mu\) is positive on all states and satisfies \(\mu-r\mu P=p\delta_o\). Write \(w_{xy}=\pi_xP(x,y)=w_{yx}\). Dividing the resolvent equation by \(\pi\) and using reversibility gives
\[
 u_x-r(Pu)_x=\frac{p}{\pi_o}\mathbf1_{\{x=o\}},\qquad
 u_x=\frac{p}{\pi_o}\,\mathbb E_x\sum_{j\ge0}r^j\mathbf1_{\{X_j=o\}}.
 \tag{4}
\]
Consequently \(o\) is the unique maximum of \(u\): a maximum at any other vertex contradicts \(u_x=r(Pu)_x\) since \(r<1\).

For adjacent \(x,y\), the following holds:
\[
 a\ \le\ \frac{u_x}{u_y}\ \le\ a^{-1}.
 \tag{5}
\]
To see this first note from the signs of \(r(d-1)a^2-da+r\) at \(0\) and \(1/(d-1)\) that the smaller root is positive and less than \(1/(d-1)\). Use graph distance in the connected undirected graph of positive off-diagonal transitions and let \(H_y\) be the first hit of \(y\). From any vertex at distance \(k>0\), a step gets one closer with probability at least \(1/d\), and all other steps increase distance by at most one. Since \(a<1\),
\[
 r(Pa^{\operatorname{dist}(\cdot,y)})(z)
 \ \ge\ \frac r d\bigl(a^{k-1}+(d-1)a^{k+1}\bigr)=a^k .
\]
The bounded stopped submartingale \(r^{n\wedge H_y}a^{\operatorname{dist}(X_{n\wedge H_y},y)}\) gives \(\mathbb E_x[r^{H_y};H_y<\infty]\ge a^{\operatorname{dist}(x,y)}\), by bounded convergence. The contribution after \(H_y\) in (4) is \(\mathbb E_x[r^{H_y};H_y<\infty]u_y\), by the strong Markov property of the proposal walk. This gives the first inequality of (5) for neighbors, and exchanging \(x,y\) gives the second.

## 3. A one-way flow with uniformly geometric remaining length

Orient each nonzero edge current from larger \(u\) to smaller \(u\). For \(u_x>u_y\) put
\[
 J_{xy}=r w_{xy}(u_x-u_y),\qquad c_{xy}=w_{xy}\min(u_x,u_y)=\mu_xM(x,y).
\]
Equal-height edges carry no current. If \(I_x,O_x\) denote the incoming and outgoing currents, respectively, then (4) gives
\[
 O_x-I_x=p(\mathbf1_{\{x=o\}}-\mu_x).
 \tag{6}
\]
The directed graph is acyclic, \(I_o=0\), and \(I_x=O_x+p\mu_x>0\) off the root.

Put
\[
 \kappa=\frac r d(a^{-1}-1).
\]
Two key bounds are
\[
 I_x\le\kappa\mu_x\quad(x\ne o),\qquad J_{xy}\le d\kappa c_{xy}.
 \tag{7}
\]
Indeed write \(v_y=u_y/u_x\). At nonroot \(x\) these ratios are in \([a,a^{-1}]\) for all positive-probability steps (also \(v_x=1\) if there is a holding step), and \(\sum_y P(x,y)v_y=1/r\). On that interval the convex function \((v-1)_+\) is bounded above by its endpoint chord, \(\frac{a^{-1}-1}{a^{-1}-a}(v-a)\). Thus
\[
 \frac{I_x}{\mu_x}
 =r\sum_y P(x,y)(v_y-1)_+
 \le \frac{r(a^{-1}-1)}{a^{-1}-a}(1/r-a)
 =\kappa,
\]
since \(d/r=a^{-1}+(d-1)a\). The current-to-conductance inequality follows at once from (5), using \(u_y\) in the denominator on the oriented edge \(x\to y\). One further identity, including its normalization, is
\[
 (1-b)\kappa
 =\frac r d\,[a^{-1}+(d-1)a-d]=p .
 \tag{8}
\]

Make a random directed path \(Y_0=o,\ldots,Y_L\) as follows. On the initial vertex stop with probability \(\mu_o\), or take each outgoing edge with probability \(J_{oy}/p\). At any other reached vertex \(x\), stop there with probability \(p\mu_x/I_x\), or take \(x\to y\) with probability \(J_{xy}/I_x\). These probabilities sum to one by (6). The path is finite by acyclicity. In decreasing \(u\)-order, induction shows that the unconditional probability to traverse \(x\to y\) is exactly \(J_{xy}/p\), the visit probability at \(x\ne o\) is \(I_x/p\), and the terminal law is \(\mu\). In particular all these probability statements concern the constructed path, not the proposal walk. At each nonroot state the survival probability, conditional on the entire path so far, is at most \(1-p/\kappa=b\), by (7)–(8).

For \(1<\theta<1/b\) and real \(f\), apply weighted Cauchy–Schwarz on this path:
\[
 |f(Y_L)-f(o)|^2
 \le\frac{1}{1-\theta^{-1}}
   \sum_{i=1}^L\theta^{L-i}|f(Y_i)-f(Y_{i-1})|^2.
\]
On any history through the \(i\)-th edge, \(i\ge1\), the remaining length is stochastically dominated by a geometric number of continuations with tail \(b^k\) at \(k\ge0\). Thus its conditional \(\theta\)-moment is at most \((1-b)/(1-b\theta)\). Each oriented edge with current occurs at most once per path. Taking expectations and using (7) and (8) gives
\[
 \begin{split}
 \operatorname{Var}_{\mu}f
 &\le \mathbb E|f(Y_L)-f(o)|^2\\
 &\le
 \frac{1-b}{p(1-\theta^{-1})(1-b\theta)}
   \sum_{x\to y} J_{xy}|f(y)-f(x)|^2\\
 &\le
 \frac{d}{(1-\theta^{-1})(1-b\theta)}
   \sum_{\{x,y\}}c_{xy}|f(y)-f(x)|^2 .
 \end{split}
 \tag{9}
\]
The last sum is over unordered non-loop edges and is \(\langle f,(I-M)f\rangle_\mu\), not twice that form. Take \(\theta=1/\sqrt b\). The Poincaré variational characterization proves (2).

A direct proof of the same Poincaré bound is also useful. Put \(F=f-f(o)\) and \(t=1/\sqrt b\). From \(2F_xF_y\le tF_x^2+F_y^2/t\) on each oriented edge and (7),
\[
 d\kappa\,\langle F,(I-M)F\rangle_\mu
 \ge \sum_{x\ne o}\big[(1-1/t)I_x+(1-t)O_x\big]F_x^2 .
\]
By (6) and (8) the bracket is at least \(\kappa\mu_x[(1-1/t)+b(1-t)]=\kappa\mu_x(1-\sqrt b)^2\): the coefficient of \(I_x\) after substituting \(O_x=I_x-p\mu_x\) is nonpositive, and \(I_x\le\kappa\mu_x\). This proves the pinned inequality controlling \(\sum_x\mu_x|f(x)-f(o)|^2\), which dominates the variance.

## 4. Negative eigenvalues: the same envelope

This section is not needed for the right-gap convention in §1. It bounds the bottom eigenvalue without a laziness assumption.

Write \(D=\operatorname{diag}(M(x,x))\), \(H=I-M+2D\), and \(h_x=u_x^{-1/2}\). For a real vector \(f\), \(\langle f,(I+M)f\rangle_\mu\ge\langle |f|,H|f|\rangle_\mu\): the diagonals coincide and \(M\) has nonnegative off-diagonal entries. For any real \(g\), expanding squares gives the ground-state identity
\[
 \langle g,Hg\rangle_\mu
 = \sum_{\{x,y\}}c_{xy}h_xh_y\left(\frac{g_x}{h_x}-\frac{g_y}{h_y}\right)^2
   +\sum_x\mu_x\frac{(Hh)_x}{h_x}\,g_x^2.
 \tag{10}
\]
Here
\[
 \frac{(Hh)_x}{h_x}
 =2P(x,x)+\sum_{y\ne x}P(x,y)\left[2-\min(1,v_y)(1+v_y^{-1/2})\right],
 \qquad v_y=u_y/u_x.
 \tag{11}
\]
This follows from \((Hh)_x/h_x=1+D_{xx}-\sum_{y\ne x}M(x,y)h_y/h_x=2-\sum_{y\ne x}M(x,y)(1+h_y/h_x)\).

For \(v\ge1\) the bracket is \(1-v^{-1/2}=(v-1)/(v+\sqrt v)\). For \(v\le1\) it is \(2-v-\sqrt v\ge0\). By (5), the bracket is at least \((v-1)_+/(a^{-1}+a^{-1/2})\). At \(x\ne o\), the proposal mean of \(v_y-1\) is \(p/r\), hence
\[
 \frac{(Hh)_x}{h_x}\ \ge\ \frac{p}{r(a^{-1}+a^{-1/2})}
 =\frac{(1-\sqrt a)(1-b)}{d}
 \ \ge\ \frac{(1-\sqrt b)^2}{d}.
 \tag{12}
\]
For the identity use \(r=da/(1+(d-1)a^2)\) and \(p=(1-a)(1-b)/(1+(d-1)a^2)\); for the inequality use \(b\ge a\) and \(1-b\ge1-\sqrt b\).

At \(o\) all \(v_y\le1\), and the bracket is at least \(1-v_y\). Including the holding contribution in (11) gives
\[
 \frac{(Hh)_o}{h_o}
 \ge 2P(o,o)+\sum_{y\ne o}P(o,y)(1-v_y)
 =P(o,o)+D_{oo}.
 \tag{13}
\]
With \(m=\mu_o\), the identity (4) gives \(D_{oo}=P(o,o)+(p/r)(1/m-1)\). The row resolvent gives \(m\le p+rmP(o,o)+r(1-m)\), so \(m^{-1}-1\ge r(1-P(o,o))\). It follows \(D_{oo}\ge p\). Also \(p\ge p/[r(a^{-1}+a^{-1/2})]\), since the denominator is \(d(1+\sqrt a)/(1+(d-1)a^2)\ge1\). Thus (12) is a lower bound for \((Hh)_o/h_o\) too. Equation (10) proves \(1+\lambda_{\min}(M)\ge g_d(p)\). Combined with (9), this gives the absolute-gap version of (2).

## 5. Sharpness along finite large-girth Cayley graphs

Fix integer \(d\ge2\) and \(p\in(0,1)\). On the infinite \(d\)-regular tree started at \(o\), the discounted transform of time to hit a specified neighbor is exactly \(a\). Indeed, if it is \(A\), first-step decomposition gives \(A=(r/d)(1+(d-1)A^2)\): a step to any of the other \(d-1\) neighbors requires a return and then the desired hit, whose transforms multiply. As \(0<A\le r<1\), this is the smaller root. The tree's geometric-time probability at a vertex of depth \(k\) is \(\mu_o a^k\): a walk from there must first hit all \(k\) successive ancestors on the way to \(o\), and the walk transition is symmetric. Thus its depth distribution is \(\pi_k^*=\mathcal C b^k\) for \(k\ge1\), with constant \(\mathcal C=\mu_o d/(d-1)>0\).

Metropolis accepts a proposal to the parent with probability one and to a child with probability \(a\). From each layer \(k\ge1\) the total probability to step outward is \(b/d\), so the total (one unoriented count) conductance to layer \(k+1\) is \(\mathcal C b^{k+1}/d\). Fix an integer \(K\ge2\), and for \(N\ge1\) take a radial test equal to \(b^{-k/2}\) on layers \(K\le k\le K+N-1\), zero elsewhere. Its second moment is \(\mathcal C N\), and its mean is bounded independently of \(N\) by \(\mathcal C b^{K/2}/(1-\sqrt b)\). Each of its \(N-1\) interior layer gaps contributes exactly \(\mathcal C g_d(p)\) to the Dirichlet form. The two end gaps contribute \(\mathcal C/d\) and \(\mathcal C b/d\). Thus its Rayleigh quotient tends to \(g_d(p)\) as \(N\to\infty\).

On a sequence of finite \(d\)-regular graphs of girth tending to infinity, use an arbitrary root and the same fixed-\(K,N\) test inside its tree ball. For that fixed finite support and all adjacent vertices, the stopped laws converge entrywise to those on the infinite tree. Indeed for any fixed number \(j_0\) of steps, the walks up to \(j_0\) see isomorphic rooted balls for all sufficiently large girth; the unmatched tails in the stopped weights have total mass \(r^{j_0+1}\) each. Because \(P(x,y)=1/d\) on the finite and infinite edges, the Metropolis edge conductances are the same function \(\min(\mu_x,\mu_y)/d\) of these original normalized probabilities. The test is zero elsewhere, so its variance and its whole Dirichlet form converge without a further normalization. Letting girth tend to infinity first and then \(N\to\infty\) gives \(\limsup(1-\lambda_2(M))\le g_d(p)\). Equation (9) gives the reverse bound on each graph. The sharpness for absolute relaxation follows by squeezing between right-gap relaxation and its proved absolute upper bound.

For completeness there exist finite simple connected \(d\)-regular Cayley graphs of arbitrarily large girth for *each* \(d\ge2\), with no group-generation theorem needed. Given integer \(m\ge2\), form the set of all words of length at most \(m\) in \(d\) involutive letters, reduced by forbidding consecutive identical letters. For each letter define an involution of this finite set: use left multiplication by the letter (prepending it or cancelling the first letter) whenever both words are in the set, and fix unmatched boundary words. Let \(G_m\) be the finite permutation group these \(d\) involutions generate. A nonempty reduced product of length at most \(m\), applied to the empty word, builds a nonempty reduced word one letter at a time, in reverse application order as appropriate. In particular it is not the identity. The generators are nontrivial and distinct, and their Cayley graph has no cycle of length at most \(m\), since a simple cycle would give a reduced relation of that length. This proves the existence assertion and supplies the finite Cayley sharpness sequence.

Finally \(b\) is strictly increasing in \(r\), either by the expression (1) or by the tree hitting transform (for integer \(d\)). The identity
\[
 p=\frac{(1-b)(d-1-b)}{d-1+b^2}
\]
gives \(1-b\sim\sqrt{2p}\) for \(d=2\) and \(1-b\sim dp/(d-2)\) for \(d\ge3\), proving (3). The small-\(p\) statements are about the exact supremum; they do not interchange \(p\downarrow0\) with a limit on fixed graphs.

## References and scope

- David Aldous, [Metropolis on Cayley graphs](https://www.stat.berkeley.edu/~aldous/Research/OP/cayley.html), first written March 2009 according to the source, index entry (1.9). The last item is separately identified in §1; the geometric stopping convention and positive spectral gap agree with the direct comparator.
- Alper Ferudun, [On Aldous's Question about the Metropolis Chain on Cayley Graphs: Non-Monotonicity of the Relaxation Time](https://eulersolve.org/papers/amr-096-0008/), 9 October 2026, DOI [10.5281/zenodo.23264844](https://doi.org/10.5281/zenodo.23264844), especially [§1.1 and §7 Remark 7.1, (14)](https://eulersolve.org/papers/amr-096-0008/paper.pdf?v=c5507e4880c4#page=15). The current result does not claim their (i)–(ii) answers and does not use them.
- Aldous–Fill, [*Reversible Markov Chains and Random Walks on Graphs*, Ch. 4 §4.4](https://www.stat.berkeley.edu/users/aldous/RWG/Book_Ralph/Ch4.S4.html), for the standard path/Poincaré framework; no claim is made that Cauchy–Schwarz or current decomposition alone is new. The exact bound comes from the common sharp resolvent ratio controlling both edge congestion and remaining directed path length.

A bounded current literature screen by original source link, title, geometric-stop Metropolis, personalized PageRank and resolvent-target keywords, and public code indexes did not identify the sharp envelope above. The result concerns the local Metropolis–Hastings sampler, not the teleporting PageRank chain, even though the two can share a target. This is an exact size-uniform envelope, not a formula for the gap of each fixed finite graph or for a specified graph and \(p=0\).

# Wired spanning forests of uniformly transient tree networks are one-ended

**Scope and priority.** [Hutchcroft, *Interlacements and the Wired Uniform Spanning Forest* (2018), Question 7.5, p.23](https://projecteuclid.org/journals/annals-of-probability/volume-46/issue-2/Interlacements-and-the-wired-uniform-spanning-forest/10.1214/17-AOP1203.pdf#page=23) asks whether uniform positive singleton capacity and a positive lower bound on edge conductances force every WUSF tree to be one-ended. Here we prove this for all locally finite **tree networks**, without either a lower or upper edge-conductance bound. More generally, on any transient weighted tree, every excessive (nonforward) WUSF ray has ambient singleton capacity tending to zero. The general-network question is not asserted. [Benjamini–Lyons–Peres–Schramm (2001), Theorems 11.1–11.2](https://doi.org/10.1214/aop/1008956321), already supply the arbitrary-tree one-endedness criterion in the resistances used below and the Wilson/percolation reduction, also given in Lyons–Peres Exercise 10.47 (2013 manuscript numbering). The new step is the pathwise length estimate from the changing ambient singleton capacities, plus the corresponding cutoff. [Keller–Lenz–Schmidt–Wojciechowski, *Note on uniformly transient graphs*, Theorem 2.1](https://arxiv.org/abs/1412.0815), already identify uniform positive capacities with the finite-energy zero-boundary embedding into functions vanishing at infinity; we include the short voltage argument needed here. We found no exact prior for the stated tree-network implication in targeted searches.

## 1. Voltage and a length on the tree

Let $(T,c)$ be a locally finite transient tree with $0<c(e)<\infty$ at every edge. Fix a vertex $o$, root the tree there, and let $V(x)=P_x(T_o<\infty)$, with $V(o)=1$. Denote the effective conductance from a vertex $x$ to infinity in the full network by $t(x)>0$. For an edge $e=(v,w)$ from parent to child, write $c=c(e)$, let $C$ be the conductance from $w$ to infinity in its descendant side of $T-e$, and let $A$ be the conductance from $v$ to infinity in the other side. Zero is allowed for $C$ or $A$. Series/parallel reduction gives
\[
  p_e=P_w(T_v<\infty)=\frac{c}{c+C},\qquad V(w)=p_e V(v),\qquad
  t(v)=A+\frac{cC}{c+C},\quad t(w)=C+\frac{cA}{c+A}.
\]
In particular
\[
  \frac{t(w)}{t(v)}=\frac{c+C}{c+A}. \tag{1}
\]
The voltage-$1$ current from $o$ along $e$ is $i_e=c[V(v)-V(w)]=C V(w)$. It is a nonnegative conserved flow of total strength $t(o)$. The classical percolation network has resistances
\[
 r_e=V(w)^{-1}-V(v)^{-1},\qquad
 \ell_e=r_e i_e=\frac{C^2}{c+C}. \tag{2}
\]
At $C=0$ both $r_e$ and $i_e$ vanish, and the length is zero.

We will use the following pointwise consequence of the Dirichlet principle. If $x_n$ leaves all finite sets and has $t(x_n)\ge\delta>0$ along a subsequence, then $V(x_n)\to0$ on that subsequence. Indeed $|u(x)|^2t(x)\le\mathcal E(u)$ for compactly supported $u$, and by energy closure also for $u$ in the zero-boundary energy space (each point evaluation is continuous). The finite wired exhaustion voltages $V_R$, extended by zero, converge to $V$ in energy. To see the convergence directly, their energies are the wired capacities $t_R(o)\downarrow t(o)$; for nested exhaustions $S\ge R$, $\mathcal E(V_S,V_R)=t_S(o)$ by harmonicity of $V_S$ off $o$ on the support of $V_R$. Thus they are energy-Cauchy and their pointwise limit is the hitting probability $V$. Outside the finite support of $V_R$, the displayed point bound applied to $V-V_R$ proves the assertion. Along a rooted ray $V$ is nonincreasing, so a subsequential zero limit is a full zero limit.

## 2. Any ambient-capacity-visible ray has infinite length

Here an ambient-capacity-visible ray means a rooted infinite ray $(x_n)$ with $\limsup_n t(x_n)>0$. Suppose on such a ray that $\sum_e\ell_e<\infty$. For any $\delta>0$ set $a_\delta(x)=\log(\max(t(x),\delta))$. We first bound positive increments along the ray:
\[
  [a_\delta(w)-a_\delta(v)]_+\le 4\ell_e/\delta. \tag{3}
\]
If the left side is positive, then $t(w)>\delta$ and $C>A$ by (1). When $c\le C$, use $t(w)\le2C$ and $\ell_e\ge C/2$, so the increment is at most $2C/\delta\le4\ell_e/\delta$. When $c>C$, we have $t(w)<2C$ and $C>\delta/2$, while the increment is at most $\log(1+C/c)\le C/c\le 2\ell_e/C$. This proves (3). A lower bound on $a_\delta$ and the summability in (3) imply that $a_\delta(x_n)$ converges to a finite limit. Choose $\delta$ with $\limsup t(x_n)>2\delta$. This convergence implies $t(x_n)\ge\delta$ eventually; from now on discard the finite initial prefix and take ordinary logarithms.

The positive log increments are summable by (3), and their negative parts are summable since $\log t$ is bounded below. For an edge with $C\le\delta/4$, $A\ge3\delta/4$ because $t(v)\ge\delta$. Its negative log increment is at least $\log[(c+3\delta/4)/(c+\delta/4)]$. At $c\le\delta$ this is at least $\log(7/5)$, so only finitely many such edges occur. At $c>\delta$ it is at least $2\delta/(7c)$ by $\log(1+x)\ge x/(1+x)$. Thus $\sum_{C\le\delta/4}\log(1+C/c)<\infty$, using $\log(1+C/c)\le(\delta/4)/c$ away from the finite exceptions. For $C>\delta/4$, the edges with $c\le C$ are again finite in number because $\ell_e\ge C/2>\delta/8$; on the others $\log(1+C/c)\le 2\ell_e/C\le8\ell_e/\delta$. Altogether $\sum_e-\log p_e<\infty$, so $\lim V(x_n)>0$. This contradicts the last paragraph of §1. In particular no positive lower bound on any $c(e)$ was used.

## 3. A root-past length tail, and one-endedness

For any transient weighted tree as above, put $S(x)=\sum_{e\in[o,x]}\ell_e$. We claim that in the oriented WUSF
\[
 P\big(\exists x\in\operatorname{past}(o): S(x)\ge L\big)
           \le\frac{2}{1+L/t(o)} \qquad(L>0). \tag{4}
\]
Start Wilson's algorithm rooted at infinity with $o$. Conditional on its forward ray, the past of $o$ is dominated by independent percolation of parameters $p_e$ rooted at $o$ (the arc into its forward ray is not part of the past). For a direct argument process vertices in breadth-first order after $o$. If a child $w$ has an arc $w\to v$ to its parent in the final forest, the simple loop-erased path that first adds that arc must start on the descendant side of the cut edge $(v,w)$. No strict descendant is processed before $w$; after $w$'s turn both $v$ and $w$ are installed, so a later walk cannot add their edge. Thus that arc can only be installed by the preassigned independent walk starting at $w$, and it forces that walk to hit $v$. These hitting indicators over the children are independent Bernoulli variables of parameter $p_e$ and independent of the first walk from $o$. Every vertex of the past is joined to $o$ by these reverse-parent arcs, which proves the claimed domination. This is the tree instance of the classical Wilson reduction credited above.

For the comparison percolation, first crossing of $S\ge L$ yields a deterministic antichain, possibly infinite. Restrict to any finite subset $F$ of it, and let $\mu_e$ be the induced edge flow of a unit measure on $F$. Put
\[
 d_e=\min(S(w),L)-\min(S(v),L).
\]
Then $0\le d_e\le\ell_e$, $\sum_e\mu_e d_e=L$, and, omitting $r_e=0$ where also $d_e=0$,
\[
  \sum_e \frac{d_e^2}{r_e}\le\sum_e i_e d_e\le t(o)L .
\]
The final inequality telescopes by flow conservation up to each level: the truncated sum equals the sum of incoming currents times $\min(S(x),L)$ at the last level and is at most $t(o)L$. Cauchy–Schwarz gives $\sum_e r_e\mu_e^2\ge L/t(o)$. The [Lyons independent tree capacity bound](https://doi.org/10.1214/aop/1176989540), equivalently the finite-antichain version of BLPS's percolation criterion, bounds the hitting probability of $F$ by at most twice its capacity for kernel $V(x\wedge y)^{-1}$ and energy $1+\sum r_e\mu_e^2$. Exhaust the antichain by finite subsets to get (4). In particular all rooted past rays have finite $S$ a.s.; applying §2 at each of countably many possible roots proves that every excessive WUSF ray has ambient singleton capacities tending to zero. Every component has its forward end, so if every ambient ray has positive limsup of singleton capacity (in particular under uniform transience), there are no other ends. This proves the claimed scope of Question 7.5.

For comparison with the isoperimetric sufficient conditions of Lyons–Morris–Schramm and Hutchcroft: one can start with an unweighted 3-regular tree and attach, at the $k$th vertex on a fixed ray, a finite pendant star with $k^4$ leaves by one unit edge. Uniform transience is preserved, but the connected sets formed by the path from the root to that vertex plus its star have boundary $O(k)$ and weighted volume at least $k^4$. Thus they defeat every anchored increasing profile in Hutchcroft's theorem with $\int^\infty f(t)^{-2}dt<\infty$ (which forces $f(t)/\sqrt t\to\infty$). This example only illustrates the difference of hypotheses: its WUSF can also be handled by the forced pendant edges and the known regular-tree case.

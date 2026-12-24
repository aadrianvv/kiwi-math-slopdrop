# No support restriction on renewal gaps in the exact half-loaded queue tail

Research companion, 18 December 2026. In [the exact renewal extension](foss-half-loaded-queue-exact-renewal-extension.md), drop the assumption that the interarrival law has unbounded support: **all three exact equivalents there hold for every nonnegative iid independent renewal gap law \(T\) of mean one satisfying \(P(T>x)=o(P(B>x))\)**. In particular constant gaps and arbitrary bounded gap distributions are permitted. Keep iid independent nonnegative service requirements \(B\) of mean one and regularly varying tail \(p(x)=P(B>x)\) with index \(-\alpha\), \(\alpha>1\). The stationary waiting time is at arrival epochs. This is an extension within the same exact regularly varying answer to [Foss's 2009 problem (i)](https://old.math.nsc.ru/LBRT/v1/foss/Open_Erlang_Revised.pdf#page=4), not a separate ranked problem.

The unbounded-support convention in Blanchet–Murthy's [*Tail asymptotics for delay in a half-loaded GI/GI/2 queue with heavy-tailed job sizes*](https://arxiv.org/pdf/1502.04431) is used for their regeneration presentation; their Appendix A proof of Lemma 16 in particular uses a one-step killing probability from a bounded set. The following compact trials and stopped outer estimate replace both inputs. No result from that appendix is needed for the bounded-gap extension.

## 1. Compact trials and the outer drift

Write \(Q_k=(U_k,V_k)\) for the sorted prearrival workloads and \(L_k=U_k+V_k\). Add the fresh service \(B\) to the smaller workload, subtract the independent fresh gap \(T\) from both, take positive parts, and sort. From \(Q_0=(u,v)\), the one-step increment in \(L\) is
\[
 \Delta=B-2T+(T-u-B)_++(T-v)_+.
\]
Choose a fixed \(R\) with \(E(T-R)_+<\tfrac12 E\min(T,B)\). This is possible since \(ET<\infty\) and \(E\min(T,B)>0\) by independence and the positive means. When \(v>R\), the increment on the same fresh pair satisfies
\[
 \Delta\le D_R:=B-2T+(T-B)_++(T-R)_+,\qquad
 ED_R=-E\min(T,B)+E(T-R)_+<0 .
 \tag{1}
\]
In particular \(D_R\le B\) and \(D_R^-\le 2T\). The entrance time \(\tau_R\) to \(V\le R\) from \(v>R\) has mean at most \(C(u+v)\), by stopping the negative drift of nonnegative \(L\) first at \(\tau_R\wedge n\) and sending \(n\to\infty\).

There is an \(\varepsilon_1>0\) with \(P(B\le1-\varepsilon_1)>0\), since \(EB=1\) and \(B\) is not the constant one; also \(P(T\ge1)>0\) by \(ET=1\). On a pair satisfying both inequalities, each updated workload before sorting is at most the positive part of its prior value less \(\varepsilon_1\). Thus from \(v\le R\) a block of \(J=\lceil R/\varepsilon_1\rceil+1\) such pairs guarantees entrance to zero, including a return when starting at zero. The probability \(q>0\) of this block is independent of the entrance history. In a trial from the compact set, pay up to \(J\) steps and, if still alive after those steps, the time to the next compact entrance. Its expected duration is uniformly bounded by the entrance bound and \(E L_J\le2R+J EB\). Here and below the path is stopped upon reaching zero, but for upper bounds it can also be exposed through \(J\) fresh pairs. Reaching the next trial before zero has conditional probability at most \(1-q\). Summing the expected trial costs and adding the initial entrance proves the same linear bound \(C(1+v)\) for the mean entrance/return to zero as in the renewal extension. Starting from zero these cycles are iid with finite mean and give its arrival-epoch regenerative ratio.

## 2. A large workload before regeneration

For every fixed \(0<d_+<1/2\), uniformly for \(0\le u\le v\le d_+ b\),
\[
 P_{u,v}\!\left(\max_{k<\tau_0}V_k>b\right)\le C_{d_+}(v+1)p(b),
 \tag{2}
\]
where \(\tau_0\) is entrance to zero, or first return if starting from zero.

First start with \(R<v\le d_+ b\) and stop on \(\tau_R\). A service exceeding \(\varepsilon_0 b\) on a step up to and including \(\tau_R\) has probability at most \(E\tau_R\,p(\varepsilon_0 b)\): eligibility of the step is determined before its service, and the expected count therefore factors predictably. On the remaining paths through the first crossing or compact entrance, each total increment is bounded by an iid capped increment \(\widehat D=D_R\wedge(\varepsilon_0 b)\) on the same pair. Fix \(c>0\) with \(c(1-2d_+)>\alpha+1\), and set \(\lambda=c\log b/b\). Choose \(\varepsilon_0>0\) sufficiently small. Then for all large \(b\),
\[
 E e^{\lambda\widehat D}\le 1+\lambda E\widehat D+o(\lambda)\le1.
 \tag{3}
\]
Indeed the negative Taylor remainder divided by \(\lambda\) is bounded by \(D_R^-\) and tends to zero pointwise; use dominated convergence. The positive remainder is at most \(C\lambda^2 b^{c\varepsilon_0}E[(B\wedge(\varepsilon_0 b))^2]\). For any fixed \(\zeta>0\), the last moment is \(O(b^{(2-\alpha)_++\zeta})\) by integration of the tail and regular variation. Choose \(c\varepsilon_0+\zeta+(2-\alpha)_+<1\) and apply (1). The exponential of the capped increment sum is consequently a nonnegative supermartingale. A crossing of \(V>b\) requires \(L>b\), and the starting total is at most \(2d_+b\). The maximal supermartingale bound gives
\[
 P\left(\sup_{k\ge0}\sum_{i=1}^k \widehat D_i>(1-2d_+)b\right)
 \le b^{-c(1-2d_+)}=o(p(b)).
\]
Together with the large-mark charge this proves the outer estimate \(C(v+1)p(b)\) through the first compact entrance.

From any compact state run the \(J\)-step trial of §1. A service \(>\varepsilon_0 b\) in it has probability \(O(p(b))\). Otherwise choose \(\varepsilon_0\) also so small that \(2R+J\varepsilon_0 b\le d_+b\) for large \(b\). Thus no large workload occurs in the block and its endpoint, if outside the compact set and still alive, is within range of the outer estimate. Its unconditional expected total is bounded by \(2R+J EB\), so the outer estimate, averaged on these eligible endpoints, adds only \(O(p(b))\). This bound is uniform per trial conditional on the history at its start. The number of trial starts is dominated in tail by the same geometric bound with parameter \(q\); the complete compact contribution is \(O(p(b))\). Adding the initial outer estimate proves (2).

## 3. Overshoot and reset

On a first step that crosses \(V>b\) from \(V\le b\), the unserved coordinate cannot exceed \(b\). Hence crossing is exactly the condition \(X=B-T>b-U\) and the new maximum is \(U+X\), with \(0\le b-U\le b\). Independence and regular variation give \(P(X>x)\sim p(x)\): the upper bound is trivial, and \(P(T\le \delta x)P(B>(1+\delta)x)\) gives the matching lower bound on sending \(\delta\downarrow0\). By integrating this tail, \(E[X\mid X>t]\le C(1+t)\) uniformly for \(t\ge0\), using a fixed positive tail lower bound also on bounded \(t\)-ranges. Thus the mean larger workload at a crossing is \(O(b)\), uniformly conditional on the eligible past and crossing. The linear mean return estimate and (2) now give
\[
 {\cal R}_b(u,v)\le C(v+1)b\,p(b),\qquad v\le 3b/8,
\]
exactly the small-state reward estimate needed in the three manuscripts.

The first \(V>b/8\) crossing from zero before regeneration has probability \(O(p(b))\) by (2) at level \(b/8\). If subsequently a reset to \(V\le3b/8\) occurs before the first \(U>b/4\) crossing, no target waiting reward has occurred yet, and the conditional expected future reward at that reset is \(O(b^2p(b))\) by the previous display. The reset contribution is \(O(b^2p(b)^2)\). These restart arguments use only stopping times, not future conditioning. They supply the exact remaining renewal inputs; none of the stopped clock, no-mark or fluid estimates in the renewal extension requires unbounded gap support.

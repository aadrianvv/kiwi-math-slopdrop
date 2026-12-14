# The sharp power thresholds for sparse subbases

> **Research draft.** Not independently reviewed. No claim of priority or formal verification.

This addendum strengthens [the sparse subbasis theorem](PROOF.md). The hypotheses and counts use exactly \(h\) terms, with repetitions allowed.

**Theorem.** For any \(2\le j\le h\), let \(A\subseteq\mathbb N_0\) be an asymptotic basis of order \(h\). Suppose (1) of the linked proof holds with
\[
 \eta>\frac1{h-j+2}.
\]
In particular this hypothesis holds whenever the natural density \(d(A)\) exists and exceeds the displayed threshold. Then \(A\) contains an asymptotic basis \(B\) of order \(h\) with
\[
 |B\cap[0,x]|\ll_{A,h} (x\log(2x))^{1/j}\qquad(x\ge1).
\]
The density threshold and the power \(1/j\) are both sharp. This does not settle the necessity of the logarithm.

**Proof.** The case \(j=2\) is the linked theorem. For \(j\ge3\), we strengthen its lemma to require \(k\ge j\). Suppose the strengthened lemma fails. Perform the Fourier construction in Sections 1.1–1.2 there, with (3) and (4) only for \(j\le k\le h\). Retain \(K,P,\lambda,f_t,z_*,C,D,R,A_q,\rho_q\) from that proof; no pair inequality is needed.

Choose positive times \(u_1,\ldots,u_j\) with sum \(\lambda\), all Lebesgue points of the \(L^2(P)\)-valued fiber function and satisfying (6). Almost every choice of the first \(j-1\) times in the open simplex works by Fubini. Put
\[
 V=\{z:(f_{u_1}*\cdots*f_{u_j})(z)>0\}.
\]
Then
\[
 z_*\notin V+(h-j)(C\cup D). \tag{1}
\]
Indeed, if membership held using \(r\) points of \(C\) and \(h-j-r\) points of \(D\), replace the latter by actual fixed anchor phases using openness of \(V\). Choose sufficiently small phase neighborhoods of the \(r\) germ points so that the fiber convolution remains uniformly positive. The same holds for small \(L^2\)-perturbations of all \(j\) bounded fibers, by a telescoping expansion, Cauchy–Schwarz on two factors and the \(L^1\) bounds on the rest.

For a small \(\delta>0\), take the \(r\) additional times positive of sum \(d<\delta\), or \(d=0\) if \(r=0\). Vary the first \(j-1\) principal times independently within \(\delta\) of their chosen values and take the last by subtraction from \(\lambda-d\). The bad volume where any of these \(j\) fibers fails the perturbation bound is \(o(\delta^{j-1})\), uniformly in \(d\). For the last fiber this follows by holding all but one free time fixed and using the Lebesgue point bound on the interval of radius \(j\delta\) about \(u_j\). As in Section 1.3 of the linked proof, integration against the positive masses of the germ neighborhoods at times in \((0,\delta/r)\) if \(r>0\) now contradicts (4) for \(k=j+r\). This proves (1).

Choose compact sets \(X_i\subseteq R\) of measure greater than \(1/(h-j+2)\) with \(\sum_i X_i\subseteq V\). To see this, choose compact subsets of the positive sets of \(f_{u_i}\) retaining more than the displayed mass, taking only points where local averages of the indicator of the positive set tend to one along the common shrinking sequence of neighborhoods in Section 1.3. The first two points then give a strictly positive two-factor convolution. To add any further point, the previous convolution is positive on a neighborhood and the next fiber has positive integral in every neighborhood of its chosen point. Induct on the number of factors.

The proper compact sumset \(\sum_i X_i+(h-j)(C\cup D)\) has open stabilizer by Kneser as before, since the total of the input measures exceeds one. Write \(g\) for the index of the full stabilizer and \(m=\lfloor g/(h-j+2)\rfloor+1\). Each \(X_i\) projects to at least \(m\) classes of \(\mathbb Z/g\mathbb Z\) inside \(A_g\), while \(C\cup D\) projects exactly to \(A_g\). We must have \(|A_g|\ge m+1\), since equality with \(m\) would give all projections equal to \(A_g\) and the projected sum full. By finite Kneser the projected sum therefore has size at least
\[
 jm+(h-j)(m+1)-(h-1)=hm-j+1
 \ \ge\ (h-j+2)m-1\ \ge\ g.
\]
The middle inequality is \((j-2)(m-1)\ge0\). This contradiction proves the strengthened lemma.

### Sampling

For \(N\le n<2N\) fix \(j\le k\le h\) and \(s\in(h-k)F\) from the lemma. As in the linked proof there remain \(\gg N^{k-1}\) tuples with the variable labels in \([\delta N,2N]\) for a fixed \(\delta>0\). Tuples with repeated labels contribute \(O_h(N^{k-2})\), since after identifying a repeated pair there is one linear equation in at most \(k-1\) variables. Dividing by \(k!\) therefore leaves a family of \(\gg N^{k-1}\) distinct \(k\)-subsets of \(A\cap[\delta N,2N]\) with sum \(n-s\).

Retain each available label independently with probability
\[
 p=C(\log N)^{1/j} N^{-1+1/j}.
\]
For a fixed target the expected number of fully retained sets is \(\mu\gg N^{k-1}p^k\). Two distinct sets intersecting in \(\ell\) points, \(1\le\ell<k\), have \(2k-\ell\) variables with two independent sum constraints, giving \(O_h(N^{2k-\ell-2})\) such ordered pairs. Thus the sum \(\Delta\) of their joint inclusion probabilities satisfies
\[
 \Delta\ll_h\sum_{\ell=1}^{k-1} N^{2k-\ell-2}p^{2k-\ell}
 \ll_{A,h}\frac{\mu^2}{Np}.
\]
[Janson's inequalities I and II](https://ocw.mit.edu/courses/18-226-probabilistic-methods-in-combinatorics-fall-2022/mit18_226_f22_lec16-17.pdf#page=2) bound the probability of missing the target by \(\exp(-\frac12\min(\mu,\mu^2/\Delta))\), with the usual infinite quotient when \(\Delta=0\). Here \(\mu\gg C^j\log N\) for \(C\ge1\) and \(Np\gg N^{1/j}\). For \(C\) sufficiently large the probability is below \(N^{-3}\). A union bound over the targets and Markov's inequality give a selection of \(O((N\log N)^{1/j})\) labels serving all of them. Take the union over dyadic scales with \(F\) as in the linked proof.

### Sharpness

For \(1\le q\le h\), put \(A=q\mathbb N_0\cup\{1\}\). It is an asymptotic basis of order \(h\): use at most \(q-1\) copies of 1, one multiple of \(q\), and pad with zeros. In any representation of a sufficiently large number congruent to \(q-1\bmod q\), at least \(q-1\) summands equal 1 when \(q\ge2\). For \(q=1\) this lower bound is vacuous. Counting sums up to \(x\) now forces any order-\(h\) subbasis of \(A\) to have \(\gg x^{1/(h-q+1)}\) labels up to \(x\). Taking \(q=h-j+1\) shows optimality of the power strictly above the threshold. Taking \(q=h-j+2\) shows failure of the conclusion at equality. \(\square\)

### A residue criterion for the fixed-anchor lemma

Suppose \(d(A)>1/h\) and the natural density of \(A\) in each arithmetic progression exists. Let \(S_q\) be the residue classes mod \(q\) on which \(A\) has positive density, and \(A_q\) all represented classes. For \(3\le j\le h\) the strengthened fixed-anchor lemma above holds if and only if
\[
 jS_q+(h-j)A_q=\mathbb Z/q\mathbb Z\qquad\text{for every }q. \tag{2}
\]
Necessity follows because a missing residue forces at least one of the \(k\ge j\) variable labels in any candidate tuple to lie in the zero-density classes. Fixing such a label leaves \(O(n^{k-2})\) choices for the rest, hence only \(o(n^{k-1})\) tuples for each fixed choice of anchors.

For sufficiency repeat the preceding proof using only the density bound \(>1/h\). At almost every positive interior time the fiber has positive integral in every class in \(S_q\) and zero integral in the other classes, simultaneously for all \(q\), by the same restriction-to-intervals calculation as (6). Use the sets of all density points along the chosen shrinking sequence instead of compact \(X_i\) initially, retaining their projections to every class in \(S_q\). One may reduce to compact subsets preserving the needed projections as follows. Fix \(1/h<\eta'<d(A)\), and choose compact subsets retaining integrals above \(\eta'\). In any obstruction the index \(g\) is bounded by \((h-2)/(h\eta'-1)\): the projected proper aperiodic sum has size at most \(g-1\) and strictly greater than \(h\eta'g-(h-1)\). Enlarge the compact subsets by finitely many of the chosen points so they also project onto every class in \(S_q\) for every \(q\) up to this bound. Now the projected sum in the proof is full by (2), a contradiction. This proves the equivalence.

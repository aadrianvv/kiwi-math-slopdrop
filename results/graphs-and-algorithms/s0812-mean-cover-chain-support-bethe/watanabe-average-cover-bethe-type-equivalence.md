# Coefficientwise extremality in the mean for graph covers, via one-sheet Bethe recursion

**Independent-set consequence.** Let \(G\) be any finite bipartite graph and let \(L\to G\) be an \(M\)-sheet cover obtained by independently uniform edge permutations. For every prescribed number of occupied sheets at every base vertex,
\[
 {\mathbb E}_L\bigl[\#\{\text{independent sets of that profile in }L\}\bigr]
 \ \le\ \#\{\text{such sets in }G^{\sqcup M}\}. \tag{1}
\]
This holds for every \(M\), all mixed occupations, and with no restriction on the treewidth of the base. It is the **uniformly averaged** form of [Watanabe 2011, Conjecture 1, equation (4)](https://arxiv.org/pdf/1109.2445v3#page=2), not the original fixed-cover conjecture. In particular, it does not bound the maximum number of DP-colorings over all covers. The expected number for that singleton special case is \(M^{|V|}(1-1/M)^{|E|}\).

We prove a general finite-profile equivalence: for a hard-support factor model, the coefficientwise average comparison at every sheet number is equivalent to the Bethe variational lower bound for **every reweighting respecting that support**. Chain supports in the Boolean cube satisfy this premise by [Ruozzi 2012, Corollary 4.2](https://arxiv.org/pdf/1202.6035v2#page=8). The exact mean-type count is [Vontobel, arXiv:1012.0065v2, Lemma 29](https://arxiv.org/pdf/1012.0065v2#page=14), with a direct count below; its Bethe-entropy asymptotics and partition function connection are his Theorems 30 and 33. Taking out one base assignment is closely related to the **perfect-matching** coefficient recursion of [Huang–Kashyap–Vontobel, arXiv:2306.02280, Lemma 23 and Appendix F](https://arxiv.org/pdf/2306.02280#page=17). Their theorem addresses a different model. [Watanabe 2026, arXiv:2610.14892, §§1.2 and 1.4](https://arxiv.org/html/2610.14892v1#S1) establishes fixed-cover results for treewidth-two, chordal-bipartite, and seam-composed bases; it distinguishes positive evaluations from coefficientwise inequalities. Neither its fixed-cover conclusions nor Ruozzi's numerical cover comparison is being re-asserted as new. A targeted search did not find the averaged independent-set theorem or the supportwise equivalence stated below.

## 1. Hard supports, empirical types, and exact mean count

A finite factor model has variables \(v\), finite alphabets \(\mathcal S_v\), and factors \(a\) with scope \(V_a\) and allowed assignments \(\mathcal A_a\subseteq\prod_{v\in V_a}\mathcal S_v\). Unary restrictions are allowed. Write \(d_v=|\{a:v\in V_a\}|\) before adding potentials. An \(M\)-cover of the incidence graph has \(M\) copies of every variable and factor, with independent uniform permutation transports on the incidences in the random model. The trivial cover has all incidences paired with the same labels.

A profile \(N\) specifies each variable's empirical counts \(N_v(s)\) and each factor's empirical counts \(N_a(t)\), all with total \(M\) on their respective alphabets. It is **consistent** if each incidence has matching marginals, that is,
\[
 \sum_{t\in\mathcal A_a:\ t_v=s}N_a(t)=N_v(s)
 \qquad (a,\ v\in V_a,\ s\in\mathcal S_v).
\]
An inconsistent profile has count zero in every cover. Put \(C_M(N)\) for its actual count in the trivial cover and \(B_M(N)\) for its expected count in the random cover. For consistent \(N\),
\[
 B_M(N)=
 \prod_a \binom{M}{(N_a(t))_t}
 \prod_v \binom{M}{(N_v(s))_s}^{\,1-d_v}. \tag{2}
\]
Indeed, order every variable's multiset of symbols along its sheets and independently every factor's multiset of local assignments along its sheets. In one incidence the permutation must align two words of the \(v\)-type, which has probability the reciprocal of its multinomial coefficient. Taking the product over incidences and then summing over words gives (2). For each realized variable assignment and cover, the factor words are determined, so this reasoning counts assignments once. In particular (2) is positive for every consistent profile.

## 2. Removing one sheet is the Bethe-normalized model

For each legal single base assignment \(x\), let \(N-x\) decrease by one the corresponding component at every variable and factor. Set the lower-size coefficient to zero if this would make any component negative. By reading the first sheet,
\[
 C_M(N)=\sum_{x\text{ legal}} C_{M-1}(N-x).
\]
For \(M\ge2\), the factorial ratios in (2) give
\[
 \frac{B_{M-1}(N-x)}{B_M(N)}
 =\prod_a \mu_a(x_{V_a})\prod_v \mu_v(x_v)^{\,1-d_v},
 \qquad \mu=N/M, \tag{3}
\]
for all \(x\) whose used variable and factor components are positive. To sum (3), restrict each variable alphabet to states with \(\mu_v(s)>0\), and set the term to zero whenever a used factor component is zero. Removing a state with zero count discards no assignment relevant to the recursion. In particular one never divides by \(\mu_v(s)=0\); deterministic variables simply have a one-state alphabet, and isolated variables have exponent \(1\).

Equip the base with new potentials
\[
 \psi_a(t)=\mu_a(t),\qquad
 \psi_v(s)=\mu_v(s)^{\,1-d_v}\quad(\mu_v(s)>0)
\]
and zero weight for excluded variable states. In the Bethe variational objective the entropy convention is
\[
 H_B(\nu)=\sum_a H(\nu_a)+\sum_v (1-d_v)H(\nu_v).
\]
Here unary potentials may be treated as separate unary factors: their entropy term cancels the degree increment at the variable, giving exactly the displayed convention. At the consistent choice \(\nu=\mu\), the expected log potential is \(-H_B(\mu)\), term by term. Zeros of \(\psi_a\) are harmless as \(\mu_a\) charges none of them. Thus this model has Bethe log-partition at least \(0\). If the Bethe variational lower bound holds for every reweighting supported on the given relation family, its actual partition function is at least \(1\). This is exactly the sum of the ratios (3). Induction now gives
\[
 C_M(N)\ge\sum_x B_{M-1}(N-x)\ge B_M(N).
\]
The base case \(M=1\) is equality (only the identity cover). Notice that the induction uses the Bethe lower bound for each new empirical reweighting, not a positive-evaluation inequality for one unchanged potential family.

Conversely, suppose the mean-type comparison holds for all \(M\) on the hard-support model. Reweight by arbitrary nonnegative potentials supported there, and take any rational locally consistent belief \(\nu\) that puts no weight on zero potentials. Along multiples \(M\) of its denominators, the single type \(N=M\nu\) contributes to \(Z^M\) at least its mean-count lower bound (2) times its weight. Stirling and \(M\)-th roots give
\[
 \log Z \ge H_B(\nu)+
 \sum_a\sum_t\nu_a(t)\log\psi_a(t)+
 \sum_v\sum_s\nu_v(s)\log\psi_v(s).
\]
The locally consistent polytope after excluding zero weights is rational, so such beliefs are dense there. Entropy is continuous on each closed simplex; the nonzero potential logs are finite. Maximization proves the Bethe bound for the reweighting. If there is no allowed consistent belief, the bound is vacuous. This proves the equivalence for arbitrary finite alphabets; it does not say that its premise holds for all supports.

## 3. Boolean chains, implications, and the independent-set statement

Suppose the variables are Boolean and every allowed factor relation is a chain in the coordinatewise order (possibly after one fixed coordinate complement at each variable, used consistently at all incident factors). Every nonnegative function supported on such a chain is log-supermodular: two positive inputs are comparable, and if either input has weight zero the inequality is automatic. Excluded Boolean states may be assigned unary weight zero. Thus Ruozzi's nonnegative Boolean theorem applies to the model in (3) for **every** profile, giving the finite average comparison at every joint variable-and-factor empirical type. One application is any finite system of directed implications \(x_u\le x_v\); acyclic systems include order-ideal/up-set counting for arbitrary finite posets presented by their covers.

For independent sets in a bipartite base, keep the occupancy bits on one side and complement on the other. Every edge becomes the implication relation \(\{00,01,11\}\); its empirical type is uniquely determined by the two vertex counts (and is impossible if it gives a negative entry). A graph edge with a uniform transport has the same law as the composite transport through the factor node in the incidence-graph cover, because its two incidence permutations are independent and composition gives a uniform permutation. Different edge transport blocks are independent. This proves (1) for exactly the original graph-cover law.

The Boolean chain-support hypothesis is not a claim about all empirical profiles of an arbitrary attractive model. For example, put full Boolean-pair supports on a triangle and prescribe, on two sheets, the local edge type containing one \(01\) and one \(10\) on every edge. The trivial coefficient is zero (no proper two-coloring), but a cover which is a six-cycle has a positive coefficient. The initial full-support constant potentials are log-supermodular; the empirical reweighting in (3) is not. Thus one cannot apply the induction using only log-supermodularity of the initial weights.

The related [matching-cover reservoir argument](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/3354ebe13de0c252aa5e91e571d1fe92b492ba41/research/major-open-problems-2026-12-16/combinatorics/watanabe-matching-cover-mean-and-reduction.md) gives the finite average for all bipartite matching profiles and reduces the **fixed** all-matching statement to the open fixed perfect conjecture. The same averaged matching conclusion also follows from our equivalence using the weighted monomer–dimer Bethe lower bound: variables are edge indicators, each vertex factor allows the empty or one incident edge, and \(N_v\) at this factor is fixed by the incident edge occupancies. With a positive empty local weight, every reweighting of a vertex factor groups into a constant and edge weights; if an empty weight is zero, approximate it from above and evaluate at each feasible belief, which assigns that empty state no mass. Neither the Bethe argument nor the fixed-matching reduction proves (1) without the uniform-cover average.

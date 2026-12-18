# Sharp oscillation of uniform induced ages at every hereditary entropy

**Companion to the Cameron BCC12.5 induced-age construction.** For each integer \(r\ge2\) there is a countably infinite connected simple graph whose induced age has labelled and unlabelled speeds \(2^{(1-1/r+o(1))\binom n2}\) and the following property. Along two subsequences, the uniformly random \(n\)-vertex induced-age graph converges in cut distance in probability to \(W_{r,0}\) and \(W_{r,1}\), respectively. Here \(W_{r,\tau}\) equals \(1/2\) between \(r\) equal parts, and equals \(\tau\) on each diagonal part. This holds for either labelled or unlabelled sampling. In particular the limits of expected edge density on the two subsequences are \((1-1/r)/2\) and \((1+1/r)/2\), the largest possible oscillation at that entropy. The \(r=1\) case is the main Cameron induced-age construction; for entropy 1 there is no possible oscillation by the same sharp bound. This is not a claim about string graphs or about the intended convention in the 1989 source.

## 1. Single host and counts within a colour part

Use the batches of cubic expanders from Sections 2–3 of the main note, but stipulate girth \(>2N_{j-1}\) (same fixed-girth counting at stage \(j\)). Discard the universal vertex for now, and allow infinitely many copies of each finite type in each batch. Write \(\mathcal P\) for the resulting induced age, including the empty graph. Earlier bounds do not require any finite multiplicity. As in the main note, all sizes \(N_j\) are chosen even after \(N_{j-1}\) is fixed. At odd stages the batches are the uncomplemented cubic graphs, and at even stages they are their complements.

Let \(\mathcal Q_r\) consist of finite graphs admitting an ordered partition into \(r\) parts, empty allowed, such that the internal graph of each part belongs to \(\mathcal P\), with arbitrary cross edges. It is the induced age of one countable graph: place a countably infinite supply of each base type in each of \(r\) parts, with the disjoint union rule internally. Enumerate every finite admissible partitioned graph up to isomorphism. At each step realize the internal graphs using fresh finite base blocks in each part, and set the cross edges among these selected vertices according to the desired finite graph. Different steps use disjoint blocks, so none of the cross assignments conflict. Set remaining cross edges present. Reserve one untouched vertex in each of the first two parts; all its cross edges are then present, and the two reserved vertices together ensure connectedness. Every induced subgraph of the host belongs to \(\mathcal Q_r\) by the part partition, and the construction realizes every member.

Write \(D=3/2\). In the counting estimates below use \(b=0\) for labelled and \(b=1\) for unlabelled, and denote by \(\mathcal P_s\) either sample space. For all \(s\ge1\) there is an absolute constant \(C\) with
\[
|\mathcal P_s|\le \exp\big((D-b)s\log s+Cs\big).
\tag{1}
\]
For unlabelled counting, each piece is bounded-degree or its complement, and the main note's bound (2) with edge parameter \(D\) and ordered compositions give (1). For labelled counting multiply the unlabelled bound by \(s!\). Set the right-hand side to 1 for \(s=0\).

At scale \(N=N_j\) set \(\epsilon=\epsilon_j=1/(j+2)\) and let \(\kappa_j>0\) be as in (3) of the main note. If \(|s-N|\le \epsilon N/4\), the count of elements of \(\mathcal P_s\) with **no** representation containing a stage-\(j\) piece of size \(>(1-\epsilon)N\) is at most
\[
\exp\big((D-b-\kappa_j)s\log s+C_j s\big).
\tag{2}
\]
Indeed, for every representation all current pieces have size \(\le(1-\epsilon)N\), so the main note's expansion inequality (3) holds on every connected component of each uncomplemented piece, with degree parameter \(D-\kappa_j\). Earlier pieces have size \(\le N_{j-1}\). Later pieces are still forests or their complements: their underlying girth is \(>2N\) and \(s<2N\). Thus the same composition upper bound applies to this \(s\) and gives (2). The constant \(C_j\) does not depend on \(N_j\) or future choices. The full stage-\(j\) family contributes \(\exp((D-b)N\log N-C_j N)\) types as a lower bound, enlarging \(C_j\), by the main note's regular-graph estimate.

## 2. Entropy and concentration of the part sizes and their giant pieces

Let \(n=rN\). For a part size vector \(s=(s_1,\ldots,s_r)\) the number of potential cross edges is
\[
M(s)=\frac12(n^2-\sum_i s_i^2)
    =M_0-\frac12\sum_i(s_i-N)^2,\qquad
M_0=\tfrac12(1-1/r)n^2.
\tag{3}
\]
For any choice of the internal types there are at most \(2^{M(s)}\) cross choices. This applies in the labelled model on each ordered vertex partition (there are at most \(r^n\)), and also in the unlabelled model: for each ordered choice of unlabelled types fix canonical labellings in the parts, and their \(2^{M(s)}\) bit arrays surject onto the relevant colour-preserving isomorphism types. Erasing colours cannot increase the count. In this case sum over at most \((n+1)^r\) size vectors.

For the lower bound at \(n=rN_j\), use a balanced partition and only full stage-\(j\) graphs within parts. In the labelled model a single fixed partition and arbitrary cross bits give distinct graphs. In the unlabelled model first count partitioned isomorphism types for each ordered tuple of internal unlabelled graphs. Every internal type is a connected cubic graph or its complement; its automorphism group has the same order as in the underlying connected cubic graph, at most \(N(3!)^N\). Hence each cross-edge orbit for this ordered tuple has size at most \(\exp(O(n))\), and at least \(2^{M_0}/\exp(O(n))\) distinct partitioned types occur. Different tuples remain distinct before erasing the colours. The loss at erasure is at most \(r^n\), since an uncoloured \(n\)-vertex graph has at most \(r^n\) colourings. Thus for each convention,
\[
|\mathcal Q_{r,n}|
 \ge 2^{M_0}\exp\big((D-b)n\log N-C_{j,r}n\big).
\tag{4}
\]

For general \(n\) the maximum of \(M(s)\) is \(\tfrac12(1-1/r)n^2+O_r(1)\). Using (1) and the representation count gives the upper speed \(2^{(1-1/r)\binom n2+O_r(n\log n)}\) for either convention. Every edgeless graph belongs to \(\mathcal P\), so all subgraphs of a balanced complete \(r\)-partite graph occur in \(\mathcal Q_r\). This gives the corresponding lower speed, after at most \(n!\) loss in the unlabelled model, proving the stated limiting entropy.

At \(n=rN_j\), first count representations whose size vector has \(|s_i-N|>\epsilon N/4\) for any \(i\). By (3) the cross-bit loss is at least \((\epsilon N)^2/32\). The internal-count and partition factors relative to (4) contribute only \(\exp(O_{j,r}(n))\): use (1) and \(\sum_i s_i\log s_i\le n\log n=n\log N+n\log r\). Hence their fraction tends to zero if \(N_j\) is chosen sufficiently large. Now for representations having all part sizes in the specified range, suppose an internal graph in at least one part has no representation with a giant current piece. Apply (2) there and (1) elsewhere. Relative to (4) this loses \(\exp(-\kappa_j(N/2)\log(N/2)+O_{j,r}(n))\) or more, using \(s_i\ge N/2\); the cross factor is at most \(2^{M_0}\). Choose \(N_j\) sufficiently large after \(N_{j-1}\) to make both bounds small, for example \(<2^{-j}\). A graph with no good representation must be included in this count, since it has at least one representation and each fails one of these tests.

## 3. Cut norm and sharpness

Still at \(n=rN_j\), call cross edges poor if the normalized discrepancy
\[
\frac1{n^2}\max_{A,B\subseteq[n]}
\left|\sum_{\substack{x\in A,\; y\in B\\ x,y\ \text{in different parts}}}
       (\mathbf 1_{\{xy\in E\}}-1/2)\right|
\tag{5}
\]
is more than \(\epsilon\). For a fixed representation of the parts and internal types, count its all-bit cross assignments by putting the independent fair measure on the \(M(s)\) bits. Each summand in the fixed \(A,B\) statistic is an independent centered bit with multiplicity 0, 1 or 2. A bounded-sum tail bound and a union over at most \(4^n\) pairs \(A,B\) give a poor proportion \(\le 2\cdot 4^n\exp(-c\epsilon^2n^2)\), absolute \(c>0\). This is a bound on numbers of representations, not a claim of independent bits once a uniform graph has been sampled. Apply (1), (3) and the partition upper count, then divide by (4). The fraction of graphs with a poor representation is \(\exp(-c\epsilon^2n^2+O_{j,r}(n))\) at most, hence \(\le2^{-j}\) by the choice of \(N_j\). These bounds are available in each counting convention. Existence of at least one balanced representation with good giant pieces and (5) small now holds with probability \(1-O(2^{-j})\).

In such a representation all part sizes equal \(N+O(\epsilon N)\). Each contains a stage-\(j\) piece of size \(>(1-\epsilon)N\), in which at most \(O_d(N)\) unordered pairs deviate from the phase value \(\tau_j=0\) for odd \(j\), \(\tau_j=1\) for even \(j\). In each part \(O(\epsilon N^2)\) pairs lie outside the giant piece. Change the internal graphon to \(\tau_j\) on every diagonal part at \(L^1\) cost \(O_r(\epsilon+1/n)\); the continuous cut norm of the remaining discrepancy from cross value \(1/2\) is at most \(\epsilon\) by (5), since a step kernel's bilinear supremum occurs at unions of vertex intervals. Relabel the parts onto consecutive intervals and move boundaries to the equal lengths; their step graphons differ on a set of area \(O_r(\epsilon)\). The triangle inequality now gives cut distance \(O_r(\epsilon+1/n)\) to \(W_{r,\tau_j}\), proving the claimed subsequences. For each fixed \(r\) the stage choices are possible, since \(\epsilon_j,\kappa_j\) and all constants above are fixed before choosing \(N_j\). If desired, impose these choices for the finitely many \(r\le j\) at stage \(j\); one sequence of batches then works for every \(r\).

Finally [Hatami–Janson–Szegedy, Theorem 1.9 and definition (1.8)](https://arxiv.org/pdf/1312.5626#page=7) identify all entropy-maximizing graph limits of a hereditary class having entropy \(1-1/r\): each is represented by a graphon whose off-diagonal blocks on \(r\) equal parts are \(1/2\), with only the diagonal blocks contributing any variation in edge density. [Janson–Uzzell, Theorem 6.1 and Remark 6.2](https://arxiv.org/pdf/1403.2911#page=11) show that uniform labelled and unlabelled graph limits concentrate near this set of maximizers. Therefore for any hereditary class with that entropy, the asymptotic edge-density range is contained in \([(1-1/r)/2,(1+1/r)/2]\), in probability and hence for averages. Our two limits are both endpoints; no larger oscillation is possible. For entropy 1 the maximizer is the constant \(1/2\) graphon. These prior results supply the general upper bound and do not supply a class attaining both endpoints as typical subsequential limits. Janson–Uzzell also discuss oscillation as a theoretical possibility for string graphs but conjecture convergence there; the constructed ages are separate classes. A targeted search for uniform hereditary graphon nonconvergence/oscillation did not locate this sharp construction. The high-girth scheduling antecedents are credited in the main note.

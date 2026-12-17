# Positive probability of 2-torsion at every supercritical LM density

**Theorem.** For each fixed \(c>c_2\), where \(c_2\simeq2.75381\) is the Linial–Peled real top-homology threshold in dimension two, the random Linial–Meshulam complex \(Y=Y_2(n,c/n)\) satisfies
\[
  \liminf_{n\to\infty}\Pr\bigl(H_1(Y;\mathbb Z)
                  \text{ has nonzero 2-primary torsion}\bigr)>0.
\]
This is at each fixed *supercritical* density, not a birth-time statement, whp occurrence, or Cohen–Lenstra law. This strengthens the known refutation of the supercritical no-torsion claim in [Łuczak–Peled's conjecture as stated in KLNP, Conjecture 1](https://arxiv.org/pdf/1710.05683#page=2) to the entire fixed supercritical range. [Shuyang Xu's Zenodo v2 record](https://zenodo.org/records/23644679) independently advertises a positive lower bound for each \(c\ge58/5\), with a five-face motif and a complementary-cycle integral filling. The present proof uses rational filling of a six-edge boundary, sufficient because we also protect a mod-2 cocycle; it does not rely on any Xu result. [Mészáros's determinantal-hypertree torsion example](https://arxiv.org/abs/2404.02308) is a different law. No priority claim is made for the use of an isolated nonorientable strip itself.

## 1. A dense rational shadow using only unreserved edges

Give each edge an independent Bernoulli-\(\epsilon\) red mark, independent of all triangle birth clocks; call the other edges blue. Here \(\epsilon>0\) is a small fixed number depending on \(c\). Only expose the triangles all three of whose edges are blue in the first stage. Choose \(c_0\in(c_2,c)\). At time \(c_0/n\), the unmasked complex has \(\beta_2(\mathbb Q)\ge b n^2\) whp for a fixed \(b>0\), by [Linial–Peled's supercritical top-Betti theorem](https://annals.math.princeton.edu/2016/184-3/p03). The number of red edges is at most \(2\epsilon\binom n2\) whp, so the number of potential triangles touching them is at most \(2\epsilon\binom n2(n-2)\). Conditional on those marks, the number of such triangles born by \(c_0/n\) is binomial of mean \(\le \epsilon c_0 n^2\); take \(\epsilon\) small enough that this is less than \(bn^2/4\). The count is \(\le bn^2/2\) whp by a binomial tail. Deleting a triangle lowers nullity by at most one. Hence the masked complex at \(c_0/n\) has \(\beta_2(\mathbb Q)\ge bn^2/2\) whp.

For a blue-only sampled set \(S\), write
\[
 \mathcal Q(S)=
 \{f\text{ an all-blue triangle}: \partial f\in
             \operatorname{span}_{\mathbb Q}(\partial S)\}.
\]
It includes the already sampled triangles and is genuinely increasing. Conditional on the red/blue split, the all-blue triangles arrive in a uniform order. At a face addition the increase in rational top Betti is exactly 1 if that triangle belongs to the previous \(\mathcal Q\), otherwise zero.

Fix a constant \(K_0\) so the all-blue triangle count by \(c_0/n\) is at most \(K_0 n^2\) whp. Our bound on the number of red edges also implies there are at least \(n^3/20\) possible all-blue triangles for sufficiently small \(\epsilon\) and large \(n\), since a red edge excludes at most \(n-2\). Stop the success-counting process if \(|\mathcal Q|\ge\delta n^3\), and count zero successes thereafter. For each of the first \(K_0 n^2\) additions before stopping, the conditional probability of raising top Betti is at most
\[
 \frac{\delta n^3}{n^3/20-K_0 n^2}\le 40\delta .
\]
This holds conditional on the entire previous ordering/choices and the edge marks, as long as that initial cardinality bound holds. Choose \(\delta>0\) such that \(40\delta K_0<b/4\). The success count before stopping is stochastically dominated by \(\operatorname{Bin}(\lfloor K_0 n^2\rfloor,40\delta)\), so the probability it reaches \(bn^2/2\) is exponentially small. If the masked complex at \(c_0/n\) had the stated large Betti but had not reached the shadow threshold, its counted dependent additions would contradict this tail. Therefore \(|\mathcal Q(S)|\ge\delta n^3\) whp for the blue-only first-stage set \(S\) revealed up to \(c/n\), by monotonicity. **No** second-stage red-touching face has been exposed or used in finding this shadow.

## 2. A dense shadow link with many precisely colored six-cycles

For a vertex \(u\), let \(L_u\) be the graph on the other vertices whose edges \(ij\) mean \(uij\in\mathcal Q(S)\). All its edges are blue. Summing its edge counts over \(u\) gives \(3|\mathcal Q(S)|\), so choose (deterministically from the first stage) a \(u\) with \(|E(L_u)|\ge3\delta n^2\).

We need the even six-cycle on labels \(a_0,a_1,a_2,b_0,b_1,b_2\) in the order written, all as \(L_u\) edges, with the six distinct edges
\[
 a_0b_0,\ a_1b_1,\ a_2b_2,\ b_0a_1,\ b_1a_2,\ b_2b_0
 \tag{R}
\]
all red. None of (R) is a cycle edge. There are \(\Omega(n^6)\) ordered copies satisfying both requirements, uniformly for **any** dense \(L_u\), even one chosen depending on the red graph. To see it, the adjacency matrix of \(L_u\) has \(\operatorname{tr}A^6\ge(2|E(L_u)|/n)^6\) by the all-ones Rayleigh lower bound on its largest eigenvalue. This is the ordered six-cycle homomorphism count and gives \(\Omega(n^6)\) before the red constraints. The red adjacency kernel is cut-close to the constant \(\epsilon\), whp: for each pair of vertex subsets use Hoeffding on the independent edge bits (each coefficient at most two) and union-bound the \(4^n\) pairs. The diagonal convention costs only \(O(n)\) in the unnormalized cut norm. Replace each red factor in the joint pattern count by \(\epsilon\) one at a time. Fixing the other four variables, the other factors on the two endpoints split into a product of two \([0,1]\)-valued functions of the individual endpoints: there is no second factor on that same unordered pair. The normalized cut error bounds the pairing by layer cake. Thus the total substitution error is \(o(n^6)\), uniformly without any independence assumption about \(L_u\). The main term is \(\epsilon^6\) times the uncolored cycle count. Noninjective assignments or those using \(u\) contribute \(O(n^5)\), so discard them.

For each resulting candidate site's oriented boundary
\(B=(a_0,a_1,a_2,b_0,b_1,b_2,a_0)\), considered as an integer edge cycle, we have \(B\in\operatorname{span}_{\mathbb Q}\partial S\). Indeed cone each oriented boundary edge to \(u\). Every cone triangle is in the rational shadow, and the sum of their oriented boundaries is \(B\), as the radial edges cancel.

## 3. Protected Möbius-strip insertion

For each candidate site set \(a_3=b_0,b_3=a_0\). Its six designated triangles are
\[
 (a_i,b_i,a_{i+1}),\quad (b_i,a_{i+1},b_{i+1})\qquad (i=0,1,2).
\]
They triangulate the Möbius strip obtained by identifying the ends of three consecutive squares with a twist. Each triangle contains exactly one boundary edge from \(B\) and two private interior edges from (R); in particular all are red-touching and were not exposed in the first stage. In the independent second-stage sample require all six present and **no other triangle touching any of its six private edges**. Conditional on the first stage and its marks, the probability for an individual site is at least
\[
  (c/n)^6(1-c/n)^{6(n-2)}=\Omega_c(n^{-6}).
\]
It is at most \((c/n)^6\). The forbidden triangles all touch a red edge, so none were already sampled in the first stage.

On this event define an \(\mathbb F_2\) edge cochain \(q\) equal to 1 precisely on the site's six private edges and zero elsewhere. It is a cocycle on the complete final random complex: the six strip triangles each have two such edges, and every other sampled triangle avoids them. Let \(P\) be the top boundary path \(a_0\to a_1\to a_2\to b_0\), \(Q\) the bottom path \(b_0\to b_1\to b_2\to a_0\), and \(r\) the rung \(a_0\to b_0\). The integral cycle \(z=r+Q\) pairs to 1 with \(q\). Adding the oriented strip triangles, oriented consistently *before* identifying the strip's ends, yields integer boundary \(P-Q-2r=B-2z\); the initial and final rungs are opposite after the twist and each contributes \(-r\). Equivalently, the three oriented quadrilaterals \([a_i,a_{i+1},b_{i+1},b_i]\) have internal matching edges that cancel, and the twist identifies the last vertical edge with the first in the subtracting direction just displayed. Since \(B\) is a rational boundary already in \(S\), \(z\) is a rational boundary in \(Y\). Its integral homology class is finite order, and its mod-2 cocycle pairing is nonzero, so its order is even. This establishes nonzero integral 2-primary torsion. We never need to assert that the rational filling of \(B\) was integral.

## 4. Constant probability uniformly over good first stages

Condition on a good first stage as in §§1–2. Let \(X\) count the successful ordered sites. There are at least \(c_*n^6\) and at most \(n^6\) candidates, so \(\mathbb EX\ge c_{**}>0\) with constants depending on the fixed densities, not the stage. For a pair of sites with \(k\) common vertices and \(t\) common designated triangles, the joint event probability is at most \((c/n)^{12-t}\); imposed absences can only lower this, even if they conflict. The number of pairs of ordered labelings with \(k\) common vertices is \(O(n^{12-k})\). Always \(t\le k\): for \(k\le4\) this follows from \(\binom{k}{3}\le k\); for \(k=5\), every vertex of the fixed strip occurs in at least two of its triangles, so at most four designated triangles remain; for \(k=6\) at most six do. Thus \(\mathbb EX^2=O_c(1)\) after summing the finitely many overlap cases, uniformly over first stages. Cauchy–Schwarz gives \(\Pr(X>0)\ge(\mathbb EX)^2/\mathbb EX^2\ge c_{***}>0\). Good first stages have probability tending to one, proving the claimed lower limit.

**Scope warnings.** In contrast to the subcritical mod-2 lower-threshold proof, this is a supercritical existence estimate of positive probability, not torsion absence, or independence of primes, or a typical rank. It applies for fixed \(c>c_2\), because the marking density is chosen using a fixed positive real-Betti margin; the abundance estimate degrades when \(c\downarrow c_2\). It does not establish a torsion burst inside a shrinking window or whp even at fixed \(c\).
# A twelve-path, locally non-Sidorenko graded graph of height three

*Research draft. Independently checked; no external peer review.*

*Scope and priority.* Pemantle–Peres, [*Domination between trees and application to an explosion problem* (Ann. Probab. 1994), Conjecture 2](https://www2.math.upenn.edu/~pemantle/papers/explosions.pdf#page=4), and Pemantle, [*Tree-indexed processes* (Statistical Science 1995), Conjecture 3](https://projecteuclid.org/journals/statistical-science/volume-10/issue-2/Tree-Indexed-Processes/10.1214/ss/1177010038.pdf#page=12), asked whether independent paths maximize the chance of at least one path whose iid labels meet a common target. The unrestricted conjecture already has an external negative answer through its height-two Sidorenko case: credit [OpenAI's September 23, 2026 Sidorenko preprint](https://github.com/openai/math/tree/main/preprints/A-counterexample-to-Sidorenkos-conjecture-September-23-2026). We do not claim first disproof. The distinct result here is a 16-vertex rooted, 12-path **height-three** example that fails even with weighted tests arbitrarily close to constant, with an explicit passage to literal iid-label events. We did not locate an earlier height-three all-path construction in targeted searches for the two conjectures, their Sidorenko formulation, and counterexamples for layered or all-path hypergraphs. [Conlon–Lee–Sidorenko, *Extremal numbers and Sidorenko's conjecture*, §§3.1–3.2](https://arxiv.org/abs/2307.04588), supply distinct loose-triangle and tight-cycle hypergraph counterexamples; their general negative examples need not be the family of **all** graded paths of a graph. No tree-domination theorem is contradicted.

## 1. Precise comparison and the fixed graph

Recall that a graded path has one vertex per level, in increasing level order. If there are $M$ full paths, independent paths have probability $(\mu^h(F))^M$ that every label-word is in the no-target set $F=B^c$. The proposed inequality is that the probability of this event on the original graph is at least $(\mu^h(F))^M$. The root label is not read. At height two, the weighted form of this is the two-part-kernel version of Sidorenko’s inequality; the indicator form follows by random block rounding of a strict weighted counterexample (independent rounding of individual refined blocks, and collision probability tending to zero).

We give one rooted graph $G$ with levels
\[
 \{\rho\},\quad \{x_0,x_1,x_2\},\quad (y_j)_{j\in\mathbb Z/6},\quad (z_j)_{j\in\mathbb Z/6}.
\]
Connect the root to all three $x$'s. With the cyclic word $i=(0,1,1,2,2,2)$, the only other edges incident to $y_j$ are $x_{i_j}y_j$, $y_jz_j$, and $y_jz_{j+1}$. These rules specify a simple graph and exactly twelve graded paths: $x_{i_j},y_j,z_j$ and $x_{i_j},y_j,z_{j+1}$ for each $j$. Every forced recombination is already in this list. The maximum degree is four with the root, three in the unrooted three-layer graph.

**Claim.** For every $p\in(0,1)$ and every $\eta>0$, there is a bounded weighted no-target test $f$, with $0\le f\le1$, $\int f=p$ on three independent labels, and $\|f-p\|_\infty<\eta$, such that the expectation of the product over the twelve paths is strictly below $p^{12}$. There is also a literal no-target set $F$ with $\mu^3(F)=p$ that violates the proposed inequality on this very graph; one may take $\mu$ uniform on $[0,1]$. At $p=1/2$ we give explicit finite fair-bit labels.

## 2. Exactly one signed term survives

Each vertex can carry the full tuple of independent marks used below; the same iid law applies on every level, with the test reading separate coordinates according to the position in its word. Let $t=128$. The $x$-mark $I$ has probabilities
\[
 (\mu_0,\mu_1,\mu_2)=(1-t^{-3}-t^{-8},\,t^{-3},\,t^{-8}).
\]
The $y$-mark $U$ is a fair sign, and the $z$-mark $Z$ is a triple of independent fair signs. Put
\[
 v_0=(1,-1,0),\quad v_1=(0,1,-1),\quad v_2=(-1,0,1),\qquad
 W(I,Z)=t^I\langle v_I,Z\rangle.
\]
Thus $E_Z W(I,Z)=0$, $|W|\le 2t^2$, and
\[
 K(a,b)=E_Z[W(a,Z)W(b,Z)]=2 t^{a+b} A(a,b),\qquad
 A(a,a)=1,\quad A(a,b)=-1/2\ \ (a\ne b).
\]
For $\varepsilon>0$ small enough, $f=p(1+\varepsilon U W)$ satisfies all the one-path requirements. Conditional on the $x$ and $z$ marks, integrate $U$ independently at each $y_j$. The weighted twelve-path probability becomes
\[
 p^{12}\,E\prod_{j=0}^5
   \big(1+\varepsilon^2 W(I_{i_j},Z_j)W(I_{i_j},Z_{j+1})\big).
\]
Every nonempty proper subset of the six cycle factors contains a boundary vertex $z_j$ appearing once. Its average vanishes by the centered $Z_j$-mark. The all-six term couples precisely consecutive labels around the cyclic word and therefore gives
\[
 p^{12}(1+\varepsilon^{12}J),\qquad
 J= E\!\left[
 K(I_0,I_1)K(I_1,I_1)K(I_1,I_2)K(I_2,I_2)^2K(I_2,I_0)
 \right]. \tag{1}
\]
In graph language the remaining contraction is a triangle of Gram entries with respectively zero, one, and two diagonal factors. Their roles are critical: they bias the three iid marks differently.

## 3. Strict negativity by three explicit tilts

Write $s_a=t^{2a}$ and $D_h=\sum_{a=0}^2\mu_a s_a^h$. Then (1) is
\[
 J=2^6D_1D_2D_3\,E_\star[A(I_0,I_1)A(I_1,I_2)A(I_2,I_0)],
\]
where the $I_i$ are independent under the tilted law and $I_{h-1}$ has masses proportional to $\mu_a s_a^h$. The three rows of unnormalized weights are
\[
 (\mu_0,t^{-1},t^{-4}),\quad
 (\mu_0,t,1),\quad
 (\mu_0,t^3,t^4).
\]
For $t=128$, their respective coordinate 0, 1, and 2 probabilities are each at least $49/50$. In particular the labels are all distinct with probability strictly above $9/10$. The angular product equals $-1/8$ when all are distinct and is at most 1 otherwise. Its expectation is at most $-1/80$. Also $D_h\ge1$ since $s_a\ge1$. Consequently $J\le-2^6/80<0$. This proof works for every sufficiently small positive $\varepsilon$, proving the local weighted claim without any graph search or numerical certificate.

## 4. A literal iid target without extra edge randomness

Give each vertex, independently, a tag uniform in $\{1,\ldots,N\}$ and $N$ additional independent uniform $[0,1]$ marks. All of these are coordinates of the single iid vertex label. For a graded word $x,y,z$, accept the no-target test $F$ if the additional mark of $y$ at the index given by the tag of $z$ is at most $f(x,y,z)$. A single word passes with probability exactly $p$. On the event that the tags of $z_j$ and $z_{j+1}$ differ for each $j$, the twelve read marks are independent conditional on the original marks and the tags. The difference from the weighted probability is therefore at most $6/N$. Choose $6/N < p^{12}\varepsilon^{12} 2^6/80$ and use (1) to obtain the strict literal inequality.

For an exact finite fixture take $p=1/2$, $\varepsilon=(2t^2)^{-1}=2^{-15}$, and $N=2^{200}$. Every $f$-value has denominator dividing $2^{16}$, so a mark can instead be an integer uniform in $\{1,\ldots,2^{16}\}$, compared to $2^{16}f$; the ideal deficit is at least $2^{-186}/80>2^{-193}>6/N$. All input marks are functions of one fixed finite vector of independent fair bits (use 56 bits for $I$). Encode this vector as a real label. Alternatively, split the binary digits of one uniform $[0,1]$ label into disjoint subsequences to generate the independent auxiliary marks (the dyadic ambiguity is a null event). For any height above three, append unary tails to the six $z$ vertices and ignore their new labels, preserving the twelve paths and the strict comparison.

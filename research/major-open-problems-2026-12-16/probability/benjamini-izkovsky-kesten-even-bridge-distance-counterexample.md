# Even random-walk bridges can move farther: a fixed bipartite Cayley counterexample to BIK Open Problem 4

Benjamini–Izkovsky–Kesten’s Open Problem 4 ([first public preprint, 2 May 2006, p. 8](https://arxiv.org/pdf/math/0605050v1#page=8); [2007 journal version, p. 597](https://projecteuclid.org/journals/electronic-journal-of-probability/volume-12/issue-none/On-the-Range-of-the-Simple-Random-Walk-Bridge-on/10.1214/EJP.v12-408.pdf#page=8)) asks if, on a vertex-transitive graph, the distance from the root at an observation time is stochastically dominated in a simple random-walk bridge by the unconditioned distance. The answer is no **even for a single fixed simple bipartite Cayley graph of \(\mathbb Z\) and every sufficiently long even bridge length**. The first possible observation time in the bipartite class, three, suffices. In fact, given any finite set of observation times \(k\ge3\), the same fixed Cayley graph can defeat domination at each of those times.

This is about the pointwise-in-time stochastic domination question, not the separate fixed-graph diffusive-maximum conjecture. Odd cycles bridged at their odd girth already make elementary counterexamples if odd bridges are allowed; neither that parity effect nor a growing graph is used here. [Benjamini (2026), arXiv:2609.35213](https://arxiv.org/html/2609.35213), proves a different maximum/range transition on growing Ramanujan graphs and does not give the fixed-graph even-length counterexample below. A focused search for the precise pointwise domination question did not find this stronger counterexample in a primary source.

## 1. Late bridge tilt on an odd generating set

Let \(S=-S\subset 2\mathbb Z+1\) be a finite generating set for \(\mathbb Z\). Let \(X_j\) be the sums of uniform independent \(S\)-steps, \(p_j(x)=\mathbb P(X_j=x)\), \(\sigma^2=\mathbb E X_1^2\), and \(D_j=d_S(0,X_j)\) the Cayley distance. For fixed \(k\), an event \(A\) determined by \(X_k\), and \(t=n-k\to\infty\) with \(n\) even, the endpoint bridge law gives
\[
\mathbb P(A\mid X_{k+t}=0)
=\mathbb P(A)\left(1+\frac{k\sigma^2-\mathbb E[X_k^2\mid A]}{2\sigma^2 t}+O(t^{-2})\right).
\tag{1}
\]
We use this only when \(\mathbb P(A)>0\). To check the local expansion, the real even characteristic function \(\varphi(\theta)\) has modulus one exactly at \(0\) and \(\pi\) modulo \(2\pi\): symmetry forces the shared phase of the steps to be \(1\) or \(-1\), generating forces the former to be the trivial character, and all steps being odd reduces the latter to the former after subtracting \(\pi\). For \(x\equiv t\bmod2\), Fourier inversion therefore yields
\[
p_t(x)=c_t\left[1-\frac{x^2}{2\sigma^2 t}+O(t^{-2})\right],
\qquad c_t=\frac1\pi\int_{-\pi/2}^{\pi/2}\varphi(\theta)^t\,d\theta
\sim \sqrt{\frac{2}{\pi\sigma^2 t}},
\]
uniformly over the finite support of \(X_k\). Indeed the part away from zero within this half period is exponentially small, and \(\log\varphi(\theta)=-\sigma^2\theta^2/2+O(\theta^4)\) near zero. The zeroth and second even moments of the peaked Fourier weight have ratio \(1/(\sigma^2t)+O(t^{-2})\), and the absolute fourth moment divided by the zeroth is \(O(t^{-2})\). These follow by comparing with the Gaussian after rescaling: on \(|\theta|\le t^{-2/5}\) the error of the weight is bounded by \(Ct\theta^4 e^{-c t\theta^2}\), and the rest is exponentially small in \(t^{1/5}\). Taylor expand \(\cos(x\theta)\). Finally symmetry and the Markov property give the conditional law proportional to \(p_k(x)p_t(x)\), so division by its total mass gives (1).

## 2. A single graph for all \(3\le k\le K\)

Fix \(K\ge3\). Choose a large positive integer \(A_0\) depending only on \(K\), and then a large integer \(J\) depending on \(K,A_0\). Set \(m=A_0J\). Choose an odd integer \(B>K+3\), an odd \(Q>2(K+2)J\), and define
\[
S_0=\{\pm Q B^j:0\le j<m\},\quad
S_1=\{\pm(M+2j):0\le j<J\},\quad S=S_0\cup S_1,
\]
where \(M\) is odd, coprime to \(Q\), and \(M\ge100K(H+2J)\) with \(H=\max |S_0|\). It can be taken \(1\bmod 2Q\). This gives a connected simple bipartite Cayley graph: \(Q,M\in S\) generate \(\mathbb Z\), and every step switches parity. In what follows a tuple refers to the ordered steps; all such tuples of fixed length are equiprobable.

Call an endpoint low if the net sign sum of its \(S_1\) steps is zero, high otherwise. Any high endpoint has \(|X_k|\ge M-K(H+2J)\ge .99M\), and any low endpoint has \(|X_k|\le K(H+2J)\). The large separation makes these designations unambiguous by endpoint position. There is no nontrivial signed relation of total coefficient length at most \(K+2\) among the powers \(B^j\): the contribution of the highest occupied exponent is larger than the sum of all possible lower ones. Consequently, if \(\ell\) small steps sum to one or two small signed powers, after deleting up to that many unpaired terms they cancel in opposite equal pairs. With \(e=0,1,2\) allowed unpaired terms, this gives at most \(O_K(m^{(\ell+e)/2})\) choices when the parities match, since the pairing pattern has only \(O_K(1)\) possible forms. The case of zero sum uses \(e=0\).

### Odd \(k\ge3\)

Take \(A_k=\{D_k=1\}=\{X_k\in S\}\). Write \(k=2h+1\). For a low endpoint in \(A_k\), necessarily the target is small. If there are \(2j\) giant steps, their signs balance. Their total offset (the sum of their signed \(2\)-spaced indices) is congruent to zero modulo \(Q\), hence it is zero since its magnitude is less than \(Q\). If \(j=0\), there are \(O_K(m^{h+1})\) choices of the small steps. If \(j\ge1\), fixing the signs and all but one giant index determines the last index, so the number of choices is at most
\[
O_K(J^{2j-1}m^{h-j+1})=O_{K,A_0}(J^{h+j}).
\]
As \(j\le h\), the total low count is \(O_{K,A_0}(J^{k-1})\). In contrast, for all \(k\) giant steps, choose \(h+1\) plus and \(h\) minus signs, and let all indices lie in a short middle interval centered at \(J/2\) of radius \(J/(10K)\). Their signed index sum is again in \([0,J-1]\), for large \(J\), so the endpoint lies in \(S_1\). There are at least \(c_K J^k\) such high tuples for a \(c_K>0\). Thus the conditional high proportion given \(A_k\) tends to one.

### Even \(k\ge4\)

Take \(A_k=\{D_k\le2\}=\{X_k\in S+S\}\); zero belongs to \(S+S\). A low endpoint in \(S+S\) is either a sum of two small steps or of two opposite-sign giant steps. Let \(g\) and \(\ell\) denote the counts of giants and small steps in the tuple, with \(g+\ell=k\). Both are even for a low endpoint.

If the target is the sum of two small steps, the signed giant offset must again be zero by reduction modulo \(Q\). For \(g=0\) there are \(O_K(m^{k/2+1})=O_{K,A_0}(J^{k-1})\) possibilities. For \(g>0\) and \(\ell\ge2\) the bound is \(O_K(J^{g-1}m^{\ell/2+1})=O_{K,A_0}(J^{k-1})\); and \(g=k\) leaves only \(O_K(J^{k-1})\) balanced tuples with zero offset.

If the target is the sum of two opposite giants, its magnitude is at most \(2J\); the small sum must be zero, since it is a multiple of \(Q\) and differs from the target by a giant offset of magnitude at most \(2kJ\). With at least two small steps the bound \(O_K(J^g m^{\ell/2})=O_{K,A_0}(J^{k-1})\) follows. The remaining low tuples, all giant, are at most \((2J)^k\) in number. By contrast, take exactly one small step and choose \(k-1\) giant steps with net sign \(+1\), indices in the same middle interval. Their sum is a single member of \(S_1\), so adding any small step gives a high endpoint in \(S+S\). There are at least \(c_K m J^{k-1}=c_K A_0 J^k\) such high tuples. Thus making \(A_0\) sufficiently large in terms of \(K\) and then \(J\) large makes the high proportion given each \(A_k\) at least \(3/4\), simultaneously also for the odd \(k\)'s.

In both parity cases we conclude \(\mathbb E[X_k^2\mid A_k]\ge (3/4)(.99M)^2\). On the other hand the giant steps account for only \(1/(A_0+1)\) of the generating set, so
\[
k\sigma^2\le K\left[H^2+\frac{(M+2J)^2}{A_0+1}\right]<M^2/10
\]
by increasing \(A_0\) and using the separation defining \(M\). Both bounds are for the one finished graph, with \(k\) fixed. Inserting them in (1) makes \(\mathbb P(A_k\mid X_n=0)<\mathbb P(A_k)\) for every sufficiently large even \(n\). Since \(A_k\) is a graph-distance lower event, this reverses the claimed inequality. At \(k=3\) distances have just the two possibilities 1 and 3, so strict reversal also holds for the expected distance.

## 3. First possible observation time in bipartite graphs

On any connected regular vertex-transitive bipartite graph, time one has deterministic distance one. At time two the distance is either zero or two, and a bridge of even length tilts the unconditioned endpoint by \(p_{n-2}(x,0)\le p_{n-2}(0,0)\). This inequality is the Cauchy–Schwarz bound from the symmetric midpoint kernel and vertex transitivity. Thus the atom at distance zero cannot decrease at time two. The example above shows that time three is the sharp first failure in this class. Its conclusion makes no assertion about the order of the maximum distance when the bridge duration tends to infinity on the fixed graph.

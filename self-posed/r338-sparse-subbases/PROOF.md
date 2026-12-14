# Sparse subbases above the density threshold

> **Research draft.** Not independently reviewed. No claim of priority or formal verification.

**Theorem.** Let \(A\subseteq\mathbb N_0\) be an asymptotic basis of order \(h\ge2\), using exactly \(h\) terms and allowing repetitions. Suppose there is \(\eta>1/h\) such that, for all fixed \(0\le a<b\le1\),
\[
 \liminf_{N\to\infty}\frac{|A\cap[aN,bN]|}{(b-a)N}\ge\eta. \tag{1}
\]
Then there is an asymptotic basis \(B\subseteq A\) of order \(h\) with
\[
 |B\cap[0,x]|\ll_{A,h} \sqrt{x\log(2x)}\qquad (x\ge1).
\]
In particular, this holds if the natural density \(d(A)\) exists and exceeds \(1/h\). In that case the possible natural densities of sets \(W\subseteq A\) for which \(A\setminus W\) remains an asymptotic basis of order \(h\) fill the entire interval \([0,d(A)]\), **including the right endpoint**.

The hypothesis (1) is stronger than just a bound on the lower asymptotic density. This distinction matters for [Nathanson and Sárközy, *On the maximum density of minimal asymptotic bases*, Proc. AMS 105 (1989), 31–33, Theorem 2](https://www.theoryofnumbers.com/melnathanson/pdfs/nath1989-67.pdf#page=2). We discuss their statement at the end. Our proof uses Kneser's theorem for compact abelian groups; its finite version is included in the same statement.

## 1. A fixed supply of small summands

Write \(r_k(m)\) for the number of ordered \(k\)-tuples from \(A\) of sum \(m\).

**Lemma.** Under the theorem's hypotheses there are a finite \(F\subseteq A\), a constant \(c>0\) and a threshold \(N_0\) such that for each \(n\ge N_0\) some \(2\le k\le h\) and \(s\in(h-k)F\) satisfy
\[
 r_k(n-s)\ge c n^{k-1}. \tag{2}
\]
Here \(0F=\{0\}\).

For \(h=2\) this follows by intersecting \(A\cap[0,n]\) and its reflection in \(n/2\). Assume \(h\ge3\) and suppose the lemma is false. Exhaust \(A\) by finite sets and take \(c\downarrow0\). There is then a sequence \(n_i\to\infty\), chosen as rapidly increasing as necessary, on which
\[
 r_k(n_i-s)=o(n_i^{k-1})
 \quad\text{for each fixed }2\le k\le h,\quad s\in(h-k)A. \tag{3}
\]

### 1.1. A Fourier limit retaining all fixed residue classes

Let \(L_i\) be a multiple of \(i!\) with \(L_i>hn_i\) and \(n_i/L_i\to\lambda=1/(h+1)\), possible by requiring \(n_i/i!\to\infty\). On the cyclic group \(\mathbb Z/L_i\mathbb Z\), let \(f_i\) be the indicator of \(A\cap[0,n_i]\). Use probability Haar measure for Fourier coefficients and convolution throughout. Put \(\mathbb T=\mathbb R/\mathbb Z\).

Map this cyclic group by a homomorphism \(\gamma_i\) to a fixed countable product of circles. Its coordinates on \(v\) are:

* the time \(v/L_i\);
* the residues \(v/q\bmod1\) for all integers \(q\ge1\) (use a zero coordinate until \(q\mid L_i\));
* \(v\xi_{i,j}/L_i\), \(j\ge1\), where the frequencies of \(f_i\) are sorted in decreasing order of Fourier magnitude, ties broken arbitrarily, with the list padded by zeros after it ends.

By passing to a subsequence assume that for every finite integer combination of coordinates its pullback by \(\gamma_i\) is either eventually trivial or eventually nontrivial. Let \(K\) be the closed subgroup of the product cut out by all the eventually trivial combinations. The image probability measures \(\mu_i\) of uniform measures converge weakly to Haar probability on \(K\). Indeed, each ambient character has limiting integral 1 or 0 according to whether its pullback is eventually trivial or not. Equivalently, any weak limit is supported on \(K\), and every character with eventually nontrivial pullback has integral zero there, so cannot be trivial on \(K\). The characters determine the measure by Stone–Weierstrass. The same density argument and character orthogonality show that every character of \(K\) is the restriction of an ambient one.

Further pass to a subsequence with
\[
 \gamma_i(1)\to b\in K,\qquad
 \gamma_i(n_i)\to T\in K,\qquad
 \nu_i=(\gamma_i)_*(f_i\,d\mu_{\rm cyc})\ \longrightarrow\ f\,d\mu_K
\]
weakly in the last expression. Here \(0\le f\le1\) since \(0\le\nu_i\le\mu_i\). The respective time coordinates of \(b,T\) are \(0,\lambda\).

For each fixed \(3\le k\le h,\ s\in(h-k)A\), we have
\[
 f^{*k}(T-sb)=0. \tag{4}
\]
Indeed \(f_i^{*k}(n_i-s)=r_k(n_i-s)/L_i^{k-1}\) for large \(i\), with no wrap-around. For the first \(J\) Fourier terms, coefficient convergence follows from weak convergence of \(\nu_i\), and evaluation at \(n_i-s\) also converges. These \(J\) limiting characters are distinct since the frequencies are eventually distinct. The magnitude of every remaining coefficient is at most \((J+1)^{-1/2}\) by Parseval. This holds in the limit too: a character of \(K\) outside the first \(J\) has pullback eventually distinct from those \(J\). The tail in either Fourier inversion is bounded by \((J+1)^{-(k-2)/2}\) by Parseval again. Thus (3) implies (4). The convolution is continuous, so (4) has pointwise meaning.

For \(k=2\) we instead retain the inequality
\[
 f(w)+f(T-sb-w)\le1\quad\text{for almost every }w\in K,\quad s\in(h-2)A. \tag{5}
\]
In the cyclic group the two corresponding indicators overlap on only \(o(L_i)\) points by (3). Integrate their sum against any nonnegative continuous test function pulled back by \(\gamma_i\), then pass to the limit. This proves (5).

### 1.2. The compact phase group

Write \(\pi:K\to\mathbb T\) for time and \(P=\ker\pi\). Time is uniform, so \(\pi\) is onto. There exists a continuous homomorphism \(\sigma:\mathbb R\to K\) with \(\pi\sigma(t)=t\bmod1\). To see this, in the character group of \(K\) the time character has infinite order. Map it to 1 under an additive map into \(\mathbb R\), by passing to the rational vector space obtained by tensoring with \(\mathbb Q\) and extending linearly from this nonzero vector. For each coordinate character set the corresponding coordinate of \(\sigma(t)\) equal to \(t\) times its assigned real value, reduced modulo 1. All defining relations of \(K\) hold. In particular every finite residue coordinate of \(\sigma(t)\) vanishes.

Use \(w=\sigma(t)+z\) with \(0\le t<1,\ z\in P\). Haar measure is \(dt\,dm(z)\), where \(m\) denotes probability Haar measure on \(P\): this product description is invariant under translation and has total mass one. Write \(T=\sigma(\lambda)+z_*\) and \(f_t(z)=f(\sigma(t)+z)\). By (1), applied with the corresponding rescaling and using intervals strictly inside \((0,\lambda)\),
\[
 \int_P f_t\,dm\ge\eta\quad\text{for almost every }t\in(0,\lambda). \tag{6}
\]
Indeed the limit time marginal dominates \(\eta\,dt\) on every such interval. Endpoints have measure zero.

We record two facts about residue coordinates. For \(q\ge1\) let \(\rho_q:P\to\mathbb Z/q\mathbb Z\) be the residue coordinate, identifying \(a/q\bmod1\) with \(a\bmod q\). This map is onto since \(\rho_q(b)=1\). The coordinates are compatible when one modulus divides another.

**Every quotient of \(P\) by an open subgroup of index \(q\) is given by \(\rho_q\), up to isomorphism.** To prove this, any character of that quotient restricts on \(P\) from some ambient coordinate combination \(\chi\), by Stone–Weierstrass and orthogonality on \(P\). Then \(q\chi\) on \(K\) factors through time, so \(q\chi=\ell\pi\) for an integer \(\ell\), writing characters additively. Thus on the cyclic groups \(q a_i=\ell\bmod L_i\) eventually, where the pullback frequency is \(a_i\). As \(q\mid L_i\) eventually, \(q\mid \ell\). Subtracting \((\ell/q)\pi\) from \(\chi\) leaves a multiple of the \(q\)-residue coordinate: the pullback eventually has this form, and its multiple is eventually fixed since there are finitely many choices and all character relations were stabilized. Thus every character of the quotient kills \(\ker\rho_q\). The assertion follows by separation of points in the finite quotient and equality of indices.

Put \(D=\overline{\{ab:a\in A\}}\subseteq P\), and \(A_q=A\bmod q\). Then \(\rho_q(D)=A_q\), and
\[
 hA_q=\mathbb Z/q\mathbb Z,\qquad
 R=\bigcap_{q\ge1}\rho_q^{-1}(A_q)
\]
satisfies \(D\subseteq R\), and \(f_t\) is supported on \(R\) for almost every \(t\). The first assertion uses the asymptotic basis property of \(A\), and the support assertion follows from the fixed residue coordinates of the original labels. We use representatives of the functions vanishing off \(R\).

### 1.3. Two complementary fibers and the phases at time zero

Choose \(u,v>0\) with \(u+v=\lambda\) so that both satisfy (6), both are Lebesgue points of the \(L^2(P)\)-valued function \(t\mapsto f_t\), and (5) gives
\[
 f_u(w)+f_v(z_*-sb-w)\le1
 \quad\text{for almost every }w\in P,\ \text{for each }s\in(h-2)A. \tag{7}
\]
This is possible by Fubini, differentiation and countability. The stated Lebesgue point property follows also by scalar differentiation of \(t\mapsto\|f_t-g\|_2\) for a countable dense set of \(g\in L^2(P)\), using the triangle inequality.

Define
\[
 C=\bigcap_{j\ge1} \operatorname{supp}\left(
   \left(\int_0^{\lambda/j} f_t\,dt\right)dm
 \right)\subseteq R .
\]
This is compact, and \(m(C)\ge\eta\) by (6), the bound \(f_t\le1\), and continuity of measure on decreasing compact sets. For each point of \(C\), every neighborhood has positive \(f\)-mass at arbitrarily small positive times.

Let \(V=\{w\in P:(f_u*f_v)(w)>0\}\), an open set. We claim
\[
 z_*\notin V+rC+(h-2-r)D\qquad(1\le r\le h-2). \tag{8}
\]
Otherwise openness permits us to use actual fixed anchors \(sb\) in place of the sum of points of \(D\). Write \(c_1,\ldots,c_r\in C\) for the other phases. On sufficiently small neighborhoods of these phases, \(f_u*f_v\) at \(z_*-sb-\sum w_i\) is bounded below by some \(a>0\). This remains at least \(a/2\) if both of the two fibers are changed by sufficiently little in \(L^2\), by Cauchy–Schwarz. For all sufficiently small \(\delta>0\), if the additional times \(t_i\in(0,\delta/r)\) have sum \(d\), a set of positive length of \(x\in(u-\delta,u+\delta)\) has \(f_x\) close to \(f_u\) and \(f_{\lambda-d-x}\) close to \(f_v\) in this sense. Indeed the bad lengths are \(o(\delta)\) in the intervals of radii \(\delta\) and \(2\delta\) about \(u,v\), respectively. Integrating over the additional phases in the chosen neighborhoods and over these times, with the factors \(f_{t_i}(w_i)\), gives \(f^{*(r+2)}(T-sb)>0\). Each of the \(r\) neighborhood-time boxes has positive \(f\)-mass by the definition of \(C\). All time sums here are ordinary real sums inside the time chart. This contradicts (4).

Choose compact sets \(X,Y\subseteq R\) with
\[
 X+Y\subseteq V,\qquad
 \int_X f_u\,dm>1/h,\qquad \int_Y f_v\,dm>1/h. \tag{9}
\]
For justification, take the positivity sets of \(f_u,f_v\). For a sequence of symmetric neighborhoods shrinking to zero, normalized local averages of their indicators converge in \(L^1\) to the indicators by continuity of translations. On a common subsequence this holds pointwise almost everywhere. At points of the two sets where the respective averages tend to one, the sum lies in \(V\), by intersecting the two translated, reflected neighborhoods of relative density greater than one half. Now take compact subsets using inner regularity and (6).

### 1.4. The two Kneser steps

By (8) and (9) the compact set
\[
 S=X+Y+C+(h-3)(C\cup D)
\]
misses \(z_*\). Each of the \(h\) summands has Haar measure greater than \(1/h\). Therefore the stabilizer of \(S\) is open. Indeed in successive binary addition at least one step strictly loses measure compared with the sum of the two input measures. The compact-group Kneser theorem gives an open period subgroup at that step, inherited by \(S\); see [Griesmer, Proposition 1.1, quoting Kneser](https://arxiv.org/pdf/1112.6403#page=1).

Let \(g\) be the index of the full stabilizer. The quotient is \(\rho_g\) by Section 1.2. Write \(x,y,c,d\) for the sizes of the projections of \(X,Y,C,D\) to this quotient. The first three are subsets of the fourth, since \(X,Y,C\subseteq R\). The projected sumset is proper and aperiodic. Finite Kneser therefore gives
\[
 x+y+c+(h-3)d\le g+h-2. \tag{10}
\]
Here and below the finite inequality for \(h\) summands follows by successive addition: in an aperiodic final sum all intermediate sums are aperiodic as well.

Let \(m_0=\lfloor g/h\rfloor+1\). Then \(x,y,c\ge m_0\). If \(d=m_0\), all the projections equal \(A_g\) and their \(h\)-fold sum is full, a contradiction. Thus \(d\ge m_0+1\), giving from (10)
\[
 g=hm_0-1,\qquad x=y=c=m_0. \tag{11}
\]

We next show
\[
 \rho_g(X)+\rho_g(Y)+(h-2)A_g=\mathbb Z/g\mathbb Z. \tag{12}
\]
If not, quotient again by the stabilizer, to a cyclic group of order \(q\mid g\). Each of the first two projected sizes is at least \(m_1=\lfloor q/h\rfloor+1\) by (9), and the size of \(A_q\) must be at least \(m_1+1\) since otherwise all projections equal \(A_q\). Kneser's lower bound for the projected sum is now at least
\[
 2m_1+(h-2)(m_1+1)-(h-1)=hm_1-1\ge q,
\]
a contradiction.

By (12) choose classes \(i\in \rho_g(X),\ j\in \rho_g(Y)\) and fixed \(s\in(h-2)A\) with \(i+j=\rho_g(z_*-sb)\). On each occupied class the normalized mean of \(f_u\) restricted to \(X\) is greater than \(1-1/h\): the sum of all \(m_0\) such means is greater than \(g/h=m_0-1/h\), and each is at most one. The same holds for \(f_v\) on \(Y\). Reflecting class \(i\) to class \(j\) in (7) now gives an average on the left greater than \(2(1-1/h)>1\). This contradiction proves the lemma.

## 2. Sparse sampling

For each dyadic \(N\) large enough, work on \(N\le n<2N\) using (2). We may demand that all \(k\) variable labels lie in \([\delta N,2N]\), for some fixed \(\delta>0\), with at least \(c' N^{k-1}\) tuples remaining: specifying a position below \(\delta N\) costs at most \((\delta N+1)(2N+1)^{k-2}\) tuples. Take \(\delta\) small and then \(N\) large, uniformly in \(2\le k\le h\).

For each \(n\), fix \(k,s\) witnessing this bound. A positive proportion, bounded below uniformly, of the ordered \((k-2)\)-tuples drawn uniformly from \([0,2N]\) are prefixes in \(A\cap[\delta N,2N]\) with \(\gg N\) ordered two-term completions there. This follows by averaging, since no prefix has more than \(2N+1\) completions. For \(k=2\) the empty prefix works. For every \(3\le k\le h\) sample \(C\log N\) independent such candidate prefixes, rounding up. A union bound over the targets shows that for \(C\) large there is a choice serving every \(n\); keep only sampled labels in \(A\cap[\delta N,2N]\).

For each target choose a successful prefix. Its last two positions admit \(\gg N\) disjoint unordered pairs of distinct labels, since the remaining sum is fixed and at most one completion is diagonal. Select each available label independently with probability \(C'\sqrt{\log N/N}\). For \(C'\) large the probability of missing a given target is at most \(N^{-3}\). A union bound and Markov's inequality give a choice serving every target with \(O(\sqrt{N\log N})\) selected labels. Combine these with the prefix labels.

Finally take \(B\) to be the union of all these finite selections and \(F\). Only scales \(N\le x/\delta\) contribute to \(B\cap[0,x]\), so geometric summation proves the desired bound. If \(d(A)\) exists, \(A\setminus B\) has density \(d(A)\); taking any fixed fraction of this ordered sequence by index gives any desired smaller density and leaves the basis \(B\) intact.

## 3. Why the distinction of densities is necessary

The 1989 paper's [Theorem 2 and its proof, pp. 32–33](https://www.theoryofnumbers.com/melnathanson/pdfs/nath1989-67.pdf#page=3) assert that if \(d_L(A)=1/h+\epsilon\), \(\epsilon>0\), one can remove a set of any prescribed natural density strictly between 0 and \(\epsilon\), retaining a basis. The proof assumes existence of a subset of that density. As printed this is false, already at \(h=2\). Remove from \(\mathbb N_0\) all integer intervals
\[
 (4^j,5\cdot4^{j-1}]\qquad(j\ge1)
\]
and call the remaining set \(A\). Its lower density is \(11/15\): the minima of the counting ratio up to negligible endpoint errors occur just after a deleted interval, where the removed proportion tends to \((4^j-1)/(3\cdot5\cdot4^{j-1})=4/15+o(1)\). In particular \(A\) is an asymptotic two-basis by reflection. No subset of \(A\) can have positive natural density, since its counting function takes identical values at \(4^j\) and \(5\cdot4^{j-1}\).

This issue does not invalidate their minimal-basis density bound (Theorem 3). Indeed, when \(d_L(A)>1/h\), choose a sufficiently large integer \(m\) and take every \(m\)-th member of \(A\) as a set \(W\) of positive **lower** density. Then \(d_L(A\setminus W)=(1-1/m)d_L(A)>1/h\). The paper's Theorem 1 restores the basis property by adding back finitely many members of \(W\), leaving infinitely many removed. Our sparse-subset theorem above addresses the regular-density regime, not every basis of lower asymptotic density greater than \(1/h\).

**Companion:** [Sharp thresholds](THRESHOLDS.md).

# Cameron’s generalized derangements: a canonical law and sharp 1/4 bound for all polynomial-profile groups

**Research draft, 19 December 2026.** [Cameron’s homepage Problem 8](https://webspace.maths.qmul.ac.uk/p.j.cameron/oldprob.html), also [author’s PDF pp. 3–4](https://webspace.maths.qmul.ac.uk/p.j.cameron/preprints/oldprob.pdf#page=3), asks what the alternating ordered-orbit sum \(\sum_{n\ge0}(-1)^n F_n/n!\) means for an infinite oligomorphic group, especially the value \(1/2\) for order-preserving permutations of \(\mathbb Q\). The problem is also explained in [Cameron’s November 2010 account of his shift theorem](https://cameroncounts.wordpress.com/2010/11/11/derangements-1/). We do not invent a uniform measure on an infinite group.

Let \(G\) be a permutation group on a countable set, with polynomially bounded number of orbits on **unordered** \(n\)-sets (a \(P\)-oligomorphic group). Let \(F_n(G)\) count its orbits on **ordered** injective \(n\)-tuples, \(F_0(G)=1\). Set \(\mathcal F_G(x)=\sum_{n\ge0}F_n(G)x^n/n!\).

**Theorem.** There is a unique probability law of a nonnegative integer \(N_G\) with \(\mathbb E[(N_G)_n]=F_n(G)\) for every \(n\), where \((t)_n=t(t-1)\cdots(t-n+1)\). It has a finite exponential moment. The series \(\mathcal F_G\) converges for \(|x|<1\), and Cameron’s alternating sum is Abel summable to \(\delta_G=\mathbb P(N_G=0)\). A finite formula in the decorated superblocks of \(G\) is given below. In particular:
* \(N_{\operatorname{Aut}(\mathbb Q,<)}\) is geometric on \(\{0,1,\ldots\}\) with mean one, so \(\delta=1/2\).
* For every \(P\)-oligomorphic permutation group **acting transitively on a countably infinite set**, \(\delta_G\ge1/4\). Equality holds exactly when the pointwise closure, as a permutation group, is the full betweenness group \(\operatorname{Rev}(\mathbb Q)\) of the rational line.
* The fixed-point law interpretation is not uniquely extendible just from factorial moments to all oligomorphic groups: even the Rado graph group has two different laws with its same ordered-tuple orbit counts and different probabilities at zero (§4).

We use the classification by [Falque–Thiéry, arXiv:2005.05296, Corollary 4.10, Proposition 5.2, Theorem 5.22](https://arxiv.org/pdf/2005.05296). The finite-group shift, the formal modified cycle index, and the \(S_\infty\) and rational linear order generating functions are Cameron’s prior work (see [his survey, Proposition 1.6](https://webspace.maths.qmul.ac.uk/p.j.cameron/preprints/oligo.pdf#page=7)). The new statement is a genuine probability law and sharp uniform bound on the entire polynomial unordered-profile class, with reversal synchronization respected. It is not a classification of all orbital sequences or a uniqueness claim for arbitrary oligomorphic groups.

## 1. The finite quotient and its fixed superblocks

Taking the pointwise closure does not change any orbits on finite tuples or sets, so assume \(G\) closed. The finite case is simply the usual number of fixed points of a uniform element. For an infinite set, the exact classification input is the following. Besides the finite union \(E_{\rm fin}\) of finite orbits there are finitely many infinite superblocks, permuted by \(G\). A normal subgroup \(K\) of finite index acts trivially on \(E_{\rm fin}\) and is the independent direct product of its restrictions \(K_j\) to the infinite superblocks. On each, \(K_j\) is one of:
1. \(H_j\wr S_\infty\) on countably many copies of a finite fiber \(U_j\), with finite \(H_j\le\operatorname{Sym}(U_j)\);
2. the order-preserving automorphisms of a rational line;
3. the orientation-preserving automorphisms of a rational circle.

In (1), the superblock and nested system of finite fibers are \(G\)-invariant in the stated block-system sense. This follows from the one-superblock classification and its minimal finite-index subgroup [Corollary 4.10, PDF p. 23](https://arxiv.org/pdf/2005.05296#page=23) and the product statement [Proposition 5.2, PDF p. 30](https://arxiv.org/pdf/2005.05296#page=30). For the possible line/circle reversal factors, the subgroup uses the **orientation-preserving** part, not independent reversal choices: [§5.3.2 and Theorem 5.22, PDF pp. 35–36](https://arxiv.org/pdf/2005.05296#page=35), explicitly retains correlations of reversals in the finite decoration. The products below are only conditional on the finite quotient, and allow all those correlations.

For a coset \(gK\), the action on ordered \(K\)-tuple orbits is well defined. A \(K\)-orbit fixed by \(g\) cannot use any of the superblocks moved as a set by \(g\), because the tuple positions are individually labeled and \(K\) preserves the assignment of positions to superblocks. For a stable superblock, write \(T_{j,g}(x)\) for the exponential generating function counting its ordered \(K_j\)-tuple orbits fixed by \(g\), including the empty tuple. Roles in finite orbits are fixed pointwise by \(K\), so use \((1+x)^{|\operatorname{Fix}_{E_{\rm fin}}(g)|}\) for that part. Burnside over the finite group \(G/K\) and the product rule for dividing a set of labeled tuple positions between independent superblocks now give, as a formal series,
\[
   \mathcal F_G(x)=\frac{1}{[G:K]}\sum_{gK}
   (1+x)^{|\operatorname{Fix}_{E_{\rm fin}}(g)|}
   \prod_{j:\,g\text{ stabilizes }j} T_{j,g}(x).
   \tag{1}
\]
The finite part is unambiguous per coset, and any representative acts in the same way on \(K\)-orbits.

## 2. Five local laws

For a stabilized finite-fiber superblock, a representative \(g\) acts by a fiber permutation and finite permutations \(f_i\) from source to target fiber. It normalizes \(K_j\) because \(K\) is normal and its factors have disjoint supports. Conjugating the subgroup \(H_j\) on one fiber shows \(f_i\in N_{\operatorname{Sym}(U_j)}(H_j)\). Conjugating the swap of two fibers with coordinate identifications shows \(f_{i'}f_i^{-1}\in H_j\). Hence its action on \(K_j\)-orbits is that of one diagonal permutation \(f\) modulo \(H_j\), with no effect from the fiber permutation itself. This local argument also covers an element fixing this superblock but moving other superblocks.

An ordered tuple orbit is a partition of the position set into occupied fibers, with an \(H_j\)-orbit of an injective ordered subtuple in each part. A part of size \(\ell\) contributes the number of its \(H_j\)-orbits fixed by \(f\). If \(V=\operatorname{fix}_{U_j}(fh)\) for uniform \(h\in H_j\), this count is \(\mathbb E[(V)_\ell]\): average pointwise fixed ordered subtuples over the coset \(fH_j\). Indeed, a non-stable \(H_j\)-orbit contributes nothing; for a stable orbit, each tuple admits as many \(h\) fixing it after \(f\) as its stabilizer order in \(H_j\). Summing those orders over the orbit gives \(|H_j|\). Thus the labeled-partition formula gives
\[
  T_{j,g}(x)=\exp\!\big(\mathbb E[(1+x)^V]-1\big),\qquad
  T_{j,g}(z-1)=\exp\!\big(\mathbb E[z^V]-1\big).
  \tag{2}
\]
The latter is the PGF of a compound Poisson variable with rate one and nonnegative integer jump \(V\). Its probability at zero is \(e^{\mathbb P(V=0)-1}\ge e^{-1}\).

For a stabilized line or circle, a normalizer either preserves or reverses its orientation. On the line this follows by permuting the two \(K_j\)-orbits of ordered distinct pairs, and on the circle by permuting the two orbits of ordered distinct triples. A preserving line element fixes all \(n!\) tuple-order orbits. A reversing line element fixes them only in lengths 0 and 1, each once, because it reverses the order on a labeled tuple. On the circle the number of \(n\)-tuple orbits is \((n-1)!\) for \(n\ge1\) (cyclic orders of the tuple positions). Reversal fixes exactly the tuple orbits of sizes 0, 1 and 2, each once; a cyclic order on three or more distinct labeled positions cannot equal its reverse. Hence the other local functions and laws are:
\[
\begin{array}{c|c|c|c}
\text{case}&T_{j,g}(x)&T_{j,g}(z-1)&\mathbb P(N=0)\\ \hline
\text{line preserving}&(1-x)^{-1}&(2-z)^{-1}&1/2\\
\text{line reversing}&1+x&z&0\\
\text{circle preserving}&1-\log(1-x)&1-\log(2-z)&1-\log2\\
\text{circle reversing}&1+x+x^2/2&(1+z^2)/2&1/2 .
\end{array}
\]
In the preserving circle row the positive-order probabilities are \(1/(n2^n)\) for \(n\ge1\), summing to \(\log2<1\). The finite scalar factor in (1) gives a deterministic number of fixed points.

To obtain \(N_G\), pick a uniform coset \(G/K\) and, conditional on that coset, add the deterministic finite contribution and independent local variables from each stable infinite superblock, with laws (2) and the table. Thus \(\mathcal F_G(x)=\mathbb E[(1+x)^{N_G}]\) near zero and in fact on \(|x|<1\) by the displayed convergent series and the finite mixture. The law has a finite exponential moment. Any other nonnegative integer law with the same factorial moments also has a finite exponential moment: for \(0<x<1\), monotone summation of its binomial expansion gives exactly the finite \(\mathcal F_G(x)\). Hence its PGF is analytic near \(1\), is fixed by the same Taylor series there, and agrees as a probability law. Finally \(\mathcal F_G(-r)=\mathbb E[(1-r)^{N_G}]\to\mathbb P(N_G=0)\) as \(r\uparrow1\), proving the Abel interpretation. No countably additive conjugation-invariant probability on \(\operatorname{Aut}(\mathbb Q,<)\) can give this answer as the fixed-count statistic of an invariant random element: for each \(x\), conjugation by its stabilizer makes the distribution of \(g(x)\) invariant under two infinite orbits off \(x\), so that distribution is concentrated at \(x\). Countability then forces \(g\) to be the identity almost surely.

## 3. Sharp lower bound for infinite transitive groups

If \(G\) is infinite transitive on its countable point set, it has no finite-orbit part and the finite quotient acts transitively on the superblocks. Their types are all equivalent. Therefore the expected number of stable superblocks of a uniform coset is one by finite Burnside. In the compound Poisson or circle cases all local zero probabilities are bounded below by \(c=\min\{e^{-1},1-\log 2\}>1/4\); writing \(J\) for the number of stable superblocks, the group zero probability is at least \(\mathbb E[c^J]\ge c\) by convexity and \(\mathbb E J=1\). Reversal-free line superblocks similarly give at least \(1/2\).

For line blocks with possible reversal, write \(Z,W\) for the numbers of stable reversed and stable preserved blocks. The action of the stabilizer of a block on its two orientations maps onto the two-element group when reversal is possible, and this holds on every block by transitivity. Therefore \(\mathbb E Z=\mathbb E W=1/2\). Put \(p=\mathbb P(Z=0)\ge1/2\). Conditional Jensen and \(\mathbb E[W\mid Z=0]\le1/(2p)\) give
\[
  \delta_G=\mathbb E[\mathbf 1_{\{Z=0\}}2^{-W}]
       \ \ge\ p\,2^{-1/(2p)}\ \ge\ 1/4.
\]
Equality forces \(p=1/2\), \(Z=1\) on \(\{Z>0\}\), \(W=0\) on \(\{Z>0\}\), and \(W=1\) on \(\{Z=0\}\), by the expectation identities and strict convexity. Thus every coset stabilizes exactly one superblock. The identity coset stabilizes all, so there is only one superblock. With both orientations present, the closed group is then \(\operatorname{Rev}(\mathbb Q)\). Its law is the half-and-half mixture of the geometric line law and deterministic one, so equality holds. Finite transitive groups are not covered by this bound.

## 4. The moment interpretation outside the polynomial class can be ambiguous

Let \(G\) be the automorphism group of the Rado graph. Its ordered distinct \(n\)-tuple orbits are exactly all labeled graphs on \(n\) vertices by ultrahomogeneity, so \(F_n=2^{\binom n2}\). These are the ordinary moments of a lognormal variable \(\Lambda=\exp(a(W-1/2))\), \(a=\log2\), \(W\) normal of mean zero and variance \(1/a\). Multiply the density of \(W\) by \(1\pm\frac12\sin(2\pi W)\). Both give probability densities, and every moment of \(\Lambda\) is unchanged because tilting \(W\) by \(e^{naW}\) shifts its mean from zero to the integer \(n\); the periodic sine then has expectation zero by symmetry. This is the classical lognormal moment-indeterminacy construction ([Heyde 1963](https://doi.org/10.1111/j.2517-6161.1963.tb00521.x)). Mixed Poisson with these two mixing laws for \(\Lambda\) gives the same desired factorial moments. Their probabilities at zero differ by the positive constant
\[
  \sqrt{\frac{a}{2\pi}}\int_{\mathbb R}
      e^{-a u^2/2-e^{a(u-1/2)}}\sin(2\pi u)\,du.
  \tag{3}
\]
An exact numerical enclosure is below. Even without any numerical comparison, using the \(d\)-colored homogeneous random graph gives \(F_n=d^n2^{\binom n2}\) and mixing variable \(d\Lambda\); some positive integer \(d\) must give distinct probabilities at zero because otherwise the two laws of \(e^{-\Lambda}\) on \([0,1]\) would have every moment equal and hence agree.

For (3), call its integrand \(f\) without the positive square-root factor. On the horizontal lines at imaginary parts \(\pm1\), its absolute integrals are at most \(\sqrt{2\pi/a}\,\exp(a/2+2\pi)<6600\), since \(\cos a>0\) and the remaining real Gaussian is integrable. Horizontal contour displacement gives \(|\widehat f(\xi)|\le6600e^{-2\pi|\xi|}\); the vertical ends vanish by the same Gaussian bound. Applying Poisson summation at mesh \(1/8\) loses at most \(13200/(e^{16\pi}-1)<10^{-15}\). Dropping terms \(|u|>10\) loses at most \(2\int_{10}^{\infty}e^{-au^2/2}\,du\le 2\cdot 2^{-50}/(10a)<10^{-15}\). For the finite sum \(S=(1/8)\sum_{j=-80}^{80} f(j/8)\), the following exact rational certificate gives \(7\cdot10^{-8}<S<8\cdot10^{-8}\), more than enough:

```python
from fractions import Fraction as Q
from math import factorial
scale=10**24
def fl(x): return x.numerator*scale//x.denominator
def bd(lo,hi): return Q(fl(lo),scale), Q(-fl(-hi),scale)
def ex(t):
    if t<0:
        a,b=ex(-t); return bd(1/b,1/a)
    j=0
    while t>1: t/=2; j+=1
    s=sum((t**k/Q(factorial(k)) for k in range(25)),Q(0))
    lo,hi=bd(s,s+2*t**25/Q(factorial(25)))
    for _ in range(j): lo,hi=bd(lo*lo,hi*hi)
    return lo,hi
def ei(v): return ex(v[0])[0],ex(v[1])[1]
def sc(v,r): return tuple(sorted(x*r for x in v))
def mul(v,w):
    a=[x*y for x in v for y in w]; return bd(min(a),max(a))
a=2*sum((Q(1,3**(2*k+1)*(2*k+1)) for k in range(30)),Q(0))
a=bd(a,a+Q(3,3**61))
r=(Q('0.7071067811865475244008'),Q('0.7071067811865475244010'))
assert r[0]**2 < Q(1,2) < r[1]**2
zero=(Q(0),Q(0)); one=(Q(1),Q(1))
sine=[zero,r,one,r,zero,sc(r,-1),sc(one,-1),sc(r,-1)]
lo=hi=Q(0)
for i in range(-80,81):
    if i%4==0: continue
    x=Q(i,8)
    term=mul(mul(ei(sc(a,-x*x/2)),ei(sc(ei(sc(a,x-Q(1,2))),-1))),sine[i%8])
    lo+=term[0]/8; hi+=term[1]/8
assert Q(7,10**8) < lo < hi < Q(8,10**8)
```


In this certificate the log truncation is the positive series \(2\sum_{k\ge0}3^{-(2k+1)}/(2k+1)\); the stated omitted-tail bound follows by the geometric ratio \(1/9\). The exponential reduced argument is in \([0,1]\), where the positive Taylor tail is at most twice its first term; subsequent squaring, reciprocal and multiplication use directed rational bounds. Thus (3) is rigorously nonzero. Here the formal ordered-orbit series has radius zero, and this example is a warning about assigning a unique law from those moments, not a counterexample to the Abel statement.

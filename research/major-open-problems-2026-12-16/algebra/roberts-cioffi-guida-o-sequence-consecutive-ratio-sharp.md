# Roberts's consecutive ratio exists, with its sharp first correction

Let \(L(n)\) count the distinct numerical Artinian \(O\)-sequences of total mass \(n\), unrestricted in embedding dimension. This is the same census as in [the logarithmic theorem](roberts-stanley-zanello-o-sequence-count-sharp-logarithmic-asymptotic.md) and [the typical shape theorem](roberts-stanley-zanello-o-sequence-typical-limit-shape.md), whose quantitative shape estimate is used here.

**Theorem.** 
\[
 \frac{L(n)}{L(n-1)}
 =1+\frac{\pi}{2\sqrt n}+o(n^{-1/2}).
\tag{1}
\]
For a uniform \(O\)-sequence of mass \(n\), the number of trailing ones and the unused capacity in the first entry both have asymptotically independent mean-one exponential laws when scaled by \(\beta=\pi/(2\sqrt n)\). Here the unused capacity is
\[
 h_1-\min\{r\ge0: h_2\le\tbinom{r+1}{2}\},
\]
using zero padding.

**Source scope.** [Roberts's author bibliography](https://mast.queensu.ca/~robertsl/research.htm) identifies his 1994 counting question. [Cioffi–Guida, *Counting finite O-sequences of a given multiplicity* (2026), introduction and Proposition 2.6](https://doi.org/10.1007/s00200-026-00746-5) specifically discuss the consecutive quotient, crediting Roberts for asking whether it converges to a number strictly above \(1\). Stanley–Zanello's 2019 subexponential upper bound already excludes a limit above \(1\). [Cioffi–Guida–Pirozzi, Proposition 3.4 and Corollary 3.5](https://arxiv.org/pdf/2604.10354v2#page=12) prove strong Cesàro convergence to \(1\) and identify the ordinary limit if it exists. In contrast, (1) proves ordinary convergence and its first correction; it does not assert eventual monotonicity. The final-one deletion identity is Cioffi–Guida's Lemma 2.1. Restricted-partition asymptotics themselves are classical (for example [Canfield's proof of Szekeres's formula](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v4i2r6)); we give the needed uniform consecutive-partition estimate directly.

## 1. Uniform consecutive estimate for restricted partitions

Let \(p_b(M)\) count partitions of \(M\) with all parts at most \(b\), and choose \(\tau>0\) so that independent geometric variables \(G_j\), \(1\le j\le b\), with parameters \(q_j=e^{-\tau j}\) have
\[
 S=\sum_{j=1}^b jG_j,\qquad
 \mathbb{E}S=\sum_{j=1}^b\frac{j}{e^{\tau j}-1}=M .
\]
The mean decreases continuously from infinity to zero, giving unique \(\tau\) when \(M>0\). As \(\tau\to0\), uniformly for \(\tau b\) in any compact subinterval of \((0,\infty)\), we claim
\[
 \frac{p_b(M-1)}{p_b(M)}=e^{-\tau}(1+O(\tau^{3/2})).
\tag{2}
\]
Indeed the law of \(S\) has weights proportional to \(p_b(d)e^{-\tau d}\); it suffices to compare its two adjacent atoms at \(M-1,M\).

Let \(\sigma^2=\operatorname{Var}S\). The formula \(\sum j^2q_j/(1-q_j)^2\) gives \(\sigma^2\asymp\tau^{-3}\) uniformly by a Riemann sum (the rescaled summand \(u^2 e^{-u}/(1-e^{-u})^2\) extends continuously at zero). Each \(jG_j\) has centered third absolute moment \(O(\tau^{-3})\), since a geometric variable's third moment is \(O((1-q_j)^{-3})\) and \(j/(1-q_j)=O(\tau^{-1})\) in this range. Their sum is \(O(\tau^{-4})=o(\sigma^3)\). Thus the centered characteristic function at \(\theta=u/\sigma\) tends uniformly on bounded \(u\)-intervals to \(e^{-u^2/2}\) (Taylor expansion and the Lyapunov bound).

For the whole Fourier interval \(-\pi\le\theta\le\pi\), the geometric product has magnitude
\[
 |\Phi(\theta)|=\prod_{j=1}^b
   \left(1+\frac{2q_j(1-\cos(j\theta))}{(1-q_j)^2}\right)^{-1/2}.
\]
Choose fixed \(0<a_0<a_1<\inf(\tau b)\), and restrict the product to the integer block \(a_0\le\tau j\le a_1\). The negative log of the magnitude is bounded below by \(c\sum_{j\text{ in block}}(1-\cos(j\theta))\), since the parameters in this block are bounded away from zero and one. For \(|\theta|\le c_0\tau\), with \(c_0\) small, the sum is at least \(c'\theta^2\tau^{-3}\). For \(c_0\tau\le|\theta|\le R\tau\), with \(R\) fixed, its \(\tau\)-multiple is bounded below by a uniform positive constant, by the uniform Riemann sum of \(1-\cos(uv)\) over \(u\in[a_0,a_1]\), \(c_0\le|v|\le R\). For \(R\tau\le|\theta|\le\pi\), the geometric progression bound for the sum of \(e^{ij\theta}\) is at most \(\pi/|\theta|\); choosing \(R\) sufficiently large makes this less than half the block length. Thus \(|\Phi(\theta)|\le e^{-c/\tau}\) off the small arc. This controls all lattice frequencies, not just fixed nonzero \(\theta\).

Fourier inversion at the integer mean now gives \(\Pr(S=M)\sim(2\pi)^{-1/2}/\sigma\), by the centered compact convergence and these envelopes. The absolute difference of the two neighboring atom probabilities is bounded by the integral of \(|1-e^{i\theta}|\,|\Phi(\theta)|/(2\pi)\), which is \(O(\tau^3)\): on the small arc integrate \(|\theta|e^{-c\theta^2/\tau^3}\), and off it use the exponential bound. Dividing by the central atom yields (2).

## 2. Exact-mass application

Use the late Macaulay partition representation from the shape theorem, with \(b=b_1\) the start of the final zero-slope plateau and \(M=\sum_{i\ge b}h_i\) its mass. It follows from the exponential concentration of breakpoints, the \(L^1\) shape, and the zero-slope formula that for every fixed positive tolerance
\[
 \beta b\longrightarrow a=\log3,\qquad
 \beta^2M\longrightarrow d=\int_a^\infty-\log(1-2e^{-x})\,dx
 =\operatorname{Li}_2(2/3)
\tag{3}
\]
with failure probability at most \(\exp(-c/\beta)\). In particular on such good events \(b>m\) for the early cutoff \(m\), so the zero tail comes after a positive slope. Conditional on the fixed prefix, all positive plateau data and the exact total mass, it is therefore precisely a uniform partition of \(M\) with largest part at most \(b\): the downward transition to slope zero imposes no extra inequality. On good events its conditional chance of having a part \(1\) is \(p_b(M-1)/p_b(M)\).

For these \((M,b)\), let \(\tau\) be the parameter in (2). In the mean equation, \(\beta^2 M\) is a Riemann sum for
\[
 J_a(u)=\int_0^a\frac{x}{e^{u x}-1}\,dx,\qquad u=\tau/\beta .
\]
The integral depends continuously on \(a,u>0\) and decreases strictly in \(u\). At \(a=\log3\), \(J_a(1)=d\): with \(g\) from the census proof the integral is \(g(a)-a g'(a)\), which at this \(a\) equals \(\operatorname{Li}_2(2/3)\) by the complementary dilogarithm identity. For nearby cap and mass and small \(\beta\), comparing the mean at \(u=1/2,2\) bounds the root in that interval. Uniform Riemann sums there show that, by shrinking the fixed tolerances in (3), we can force \(|\tau/\beta-1|<\eta\) for any given \(\eta>0\). In particular (2) applies with uniform constants on the good event.

Thus the conditional probability of **no** final \(1\) is \(1-e^{-\tau}(1+O(\tau^{3/2}))=\tau+O(\tau^{3/2})\) there. The probability of the bad event contributes only \(O(e^{-c_\eta/\beta})=o(\beta)\), since the conditional probability is always at most one. Divide the total by \(\beta\), then let \(\eta\) tend to zero to get a limit of one. Appending a last \(1\) bijects all mass-\((n-1)\) vectors with the mass-\(n\) vectors whose final nonzero entry is \(1\). Hence \(1-L(n-1)/L(n)\sim\beta\), which is (1).

## 3. Two exact slack operations

For integers \(s=O(\sqrt n)\), (1) summed over these consecutive steps gives \(L(n-s)/L(n)=\exp(-\beta s+o(1))\), uniformly for \(\beta s\) in bounded intervals. Deleting \(b'\) final ones when available, or decreasing \(h_1\) by \(a'\) when its unused capacity is at least \(a'\), are each bijections onto all vectors of the corresponding smaller mass. For the latter operation the only restriction on changing \(h_1\) is the degree-two Macaulay inequality \(h_2\le\binom{h_1+1}{2}\). For the joint count, the two operations commute as long as \(h_2\) is still present after deleting the final ones. The exception has only \(h_0,h_1\) left before reducing \(h_1\) (or only \(h_0\)); at the fixed masses and thresholds it accounts for at most a bounded number of vectors on either side, since the originals have only the indicated prefix and \(b'\) final ones. Thus the joint upper-tail probability is \((L(n-a'-b')+O(1))/L(n)\) for \(a',b'=O(\sqrt n)\). Its limit at \(a'=\lceil x/\beta\rceil,\ b'=\lceil y/\beta\rceil\) is \(e^{-x-y}\) for \(x,y\ge0\), proving the independent exponential laws.

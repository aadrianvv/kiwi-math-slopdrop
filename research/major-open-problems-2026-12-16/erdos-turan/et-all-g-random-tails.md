# Thick infinite \(B_2[g]\) sequences via two disjoint random tails

**Theorem.** For a fixed integer \(g\ge1\), let \(0<\gamma<1\) and \(a=a_g\) be defined by
\[
        g(1-\gamma)(1+\gamma)^2=\gamma^3,\qquad
        a=\frac{\gamma^2}{1+\gamma}.
\]
There is an infinite set \(A\) of positive integers such that every integer has at most \(g\) unordered representations \(u+v\) with \(u,v\in A\) (including \(u=v\)), and for every sufficiently large \(x\),
\[
             x^a \exp(-O_g(\sqrt{\log x}))\le |A\cap[1,x]|
                          \le x^a .
\]
Here \(a_g>g/(2g+1)\), and \(a_g=1/2-3/(16g)+O(g^{-2})\). The root is unique by strict increase of \(\gamma^3/((1-\gamma)(1+\gamma)^2)\) from zero to infinity. Indeed \(g/(2g+1)=\gamma^3/(1+\gamma-\gamma^2+\gamma^3)\); comparison after cross multiplication reduces to \(1-2\gamma^2+\gamma^3=(1-\gamma)(1+\gamma-\gamma^2)>0\). Also \(1-\gamma=1/(4g)+O(g^{-2})\) and the derivative of \(\gamma^2/(1+\gamma)\) at one is \(3/4\).

The point is the improvement for general \(g\), in particular \(g\ge5\); the bound already gives \(a_5=0.466120\ldots\). We do not claim new best exponents at the small multiplicities. At \(g=1\) the Ruzsa–Cilleruelo exponent is \(\sqrt2-1\); at \(g=2\) [Davis](https://itsdavis.com/solved-conjectures/results/erdos-158-two-representations/power/) gives \(\sqrt6-2\). A separate construction attaining \(\sqrt{12}-3\) for \(g=3\) is stronger than the present formula for \(g\le4\) by inheritance when applicable. [Pliego, arXiv:2405.04154v2](https://arxiv.org/abs/2405.04154v2) gives \(g/(2g+1)\) with an **additional three-term coverage condition**, not claimed here. This concerns a uniform lower exponent for an infinite set, not just a [square-root size subsequence](https://matematicas.uam.es/~franciscojavier.cilleruelo/Papers/infinit2%20B2%5Bg%5D%20sequences.pdf) and not a solution of Erdős–Turán or of its positive square-root lower-density variant.

Relative to the reference exponent $g/(2g+1)=1/2-1/(4g)+O(g^{-2})$, this reduces the leading deficit below $1/2$ by one quarter, without transferring Pliego’s separate coverage guarantee.

We use [Cilleruelo's discrete logs](https://arxiv.org/abs/1209.0326) and [Davis's rounded triangular shifts and deletion framework](https://itsdavis.com/solved-conjectures/results/erdos-158-two-representations/power/). The new device is to stop the structured encoding early in every block. The structured product test then forces the *two* independently randomized tails of any possible bad length pair to lie in disjoint digit intervals. Between these intervals the remaining linear tests need only be as numerous as the affine dimension of the candidate tuple: that same dimension controls the tuple count. There is no assumption of independence of several divisor congruences.

## 1. Encoding

Take fixed primes \(2^i<q_i<2^{i+1}\) and primitive roots modulo them. Write
\[
 X_k=\prod_{i=1}^k q_i,\qquad U_k=X_k^a e^{-Bk},\qquad
 d_k=\min\{j:X_j\ge X_k^\gamma\}.
\]
Here \(B>0\) is a sufficiently large constant depending only on \(g\), fixed at the end. Use all primes \(p\in(U_k/2,U_k]\) as candidates in length \(k\), for all \(k\ge k_0(g,B)\) large enough that these intervals increase disjointly and their left endpoints exceed \(2^{k+1}\). The number of candidates is \(\gg_g U_k/k^2\) by the prime number theorem. The raw digits \(u_i(p)\) for \(i\le k\) are the least nonnegative discrete logs of \(p\) at \(q_i\). Put \(v_j(p)=(u_1(p),\ldots,u_j(p))\).

Use \(M_i=4q_i\), place radix \(4M_i\), and place values \(W_k=\prod_{i=1}^k 4M_i=16^k X_k\). An integer in length \(k\) has for its \(i\)-th digit, \(1\le i\le k\), the number \(M_i+D_i(p)\), where \(0\le D_i(p)<M_i\). For \(i\le d_k\) use the structured rule
\[
  D_i(p)=\big(2u_i(p)+\lfloor M_i\theta_i\cdot v_{i-1}(p)\rfloor\big)
                                                       \bmod M_i .
\]
The rows \(\theta_i\) are independent and uniform in \([0,1)^{i-1}\), **shared across all lengths**. For \(i>d_k\) take \(D_i(p)\) independent uniform in \(\{0,\ldots,M_i-1\}\), independently per candidate and per position and independently of all structured rows.

Each resulting integer lies in \([W_k/4,W_k)\). The structured prefix identifies its prime: at the first differing raw digit the previous shifts agree, while equal raw prefixes imply equality of the primes by CRT since \(X_{d_k}\ge X_k^\gamma>U_k\). There are no carries in a sum. The ranges \(\{0\},[M_i,2M_i),[2M_i,4M_i)\) distinguish zero, one and two active summands; hence each sum determines the two lengths.

## 2. Low-product restriction and tail separation

If two sums of lengths \(k\ge l\) agree, their raw digit sums agree through \(d_l\). Inductively the earlier raw sums agree, so the two sums of floors differ by at most one. Equality modulo even \(M_i\) forces the difference to be even, hence zero. The two doubled raw sums lie in \([0,M_i)\), so they coincide. Consequently the products of the candidate primes agree modulo \(X_{d_l}\).

For \(k=l\), this already gives uniqueness, since \(2a<\gamma\) and all products are less than \(X_{d_k}\). Let \(k>l\) and put
\[
   X=X_k,\quad Y=X_l=X^\beta,\quad U=U_k,\quad V=U_l.
\]
Different representations of the same integer require distinct larger primes \(p_i\) and distinct smaller primes \(w_i\). Their products \(p_iw_i\) are distinct by unique factorization. Therefore such representations require
\[
          Y^\gamma\le X_{d_l}\le UV\le (XY)^a,
          \qquad
          \beta\le a/(\gamma-a)=\gamma.
\]
In particular \(l\le d_k\). Thus the shorter random tail \(d_l<i\le l\) and longer random tail \(d_k<i\le k\) are disjoint. This conclusion is obtained *before* any probabilistic tests.

## 3. Count by rank

Fix \(s=g+1\). Count ordered \(s\)-tuples of candidate pairs on the deterministic low-product list, with the distinctness above. Set
\[
 j=\max(l,\min\{i:X_i\ge X^a\}),\qquad z=\max(\beta,a).
\]
Then \(j\le d_k\), \(X^z\le X_j\le 2^{k+1}X^z\), and \(v_j(p)\) identifies a larger prime. Sort tuples by the affine rank \(1\le t\le g\) of their \(s\) larger-prime vectors \(v_j(p)\).

For each \(t\), the number is at most
\[
                   e^{O_g(k)}\frac{(UV)^{t+1}}{Y^{\gamma t}}.    \tag{1}
\]
Indeed select \(t+1\) affinely independent larger-prime vectors from the tuple. Their products with the corresponding smaller primes are congruent modulo \(X_{d_l}\). There are at most \(X_{d_l}(2UV/X_{d_l})^{t+1}\) possibilities for these products; each identifies both primes. In their affine span some \(t\) coordinate projections jointly give an injection, by a nonzero minor of a difference matrix. Each of these coordinates has at most \(2^{k+1}\) possible integer values. Thus all remaining larger primes together cost a factor at most \(2^{(k+1)t(g-t)}\). For each such larger prime the smaller prime is forced, if it exists: it is determined modulo \(X_{d_l}\) by product congruence, and \(V<X_{d_l}\). Invertibility holds since all larger candidate primes exceed \(q_k\).

The probability for any tuple counted in (1) to give equal encoded sums is at most
\[
 e^{O_g(k)}
       X^{-g(1-\gamma)(1+\beta)-t(\gamma-z)}.                     \tag{2}
\]
First test groups \(j<i\le d_k\), where only larger summands occur and are structured. Their previous raw-vector differences have rank at least \(t\). Choose \(t\) independent differences relative to one summand. Their dot products with the fresh row \(\theta_i\) are jointly uniform modulo one by vanishing of every nonconstant Fourier character. Agreement of the encoded digits requires each dot product to lie within \(1/M_i\) modulo one of the particular target \(-2(u_i(p_r)-u_i(p_1))/M_i\), by subtracting floors. Thus the product probability using independent rows is at most \(\prod_{j<i\le d_k}(2/M_i)^t\le (X_j/X_{d_k})^t\).

Now condition on all structured rows. In the shorter random tail, the longer digits are structured, so the \(s\) independent shorter digits plus prescribed offsets must all give one value. This costs at most \(M_i^{-g}\) per position, by first exposing one digit. In the longer random tail the shorter summands are absent, and the same bound applies. These tests are independent across the two tails and positions. Their combined cost is at most \((X_{d_l}/Y)^g(X_{d_k}/X)^g\). Since \(X_{d_l}\le 2^{k+1}Y^\gamma\) and \(X_{d_k}\le 2^{k+1}X^\gamma\), the two stages give (2).

## 4. The exponent and simultaneous deletion

Let \(Z_{kl}\) count actual ordered \(s\)-tuples of distinct representations of a common sum at lengths \(k>l\). By (1) and (2), the contribution of rank \(t\) to \(\mathbb E Z_{kl}/U\) is at most
\[
 e^{O_g(k)-B(tk+(t+1)l)}X^{e_t(\beta)},\qquad
 e_t(\beta)=ta+(t+1)a\beta-\gamma t\beta
           -g(1-\gamma)(1+\beta)-t(\gamma-\max(\beta,a)).
\]
The constant in \(O_g(k)\) is independent of \(B\). For \(\beta\le a\) this exponent is
\[
 t(2a-\gamma)-g(1-\gamma)
    +\beta\big((t+1)a-\gamma t-g(1-\gamma)\big)<0
\]
since \(2a<\gamma\) and \(t\ge1\). For \(a\le\beta\le\gamma\) it simplifies to
\[
 t(a-1)+(t+1)a\beta-(g-t)(1-\gamma)(1+\beta).
\]
It increases in \(\beta\) since \(g(1-\gamma)=a\gamma/(1+\gamma)<a\). Its value at \(\gamma\) is \(a\gamma-g(1-\gamma^2)=0\), using \(a(1+\gamma)=\gamma^2\). Hence for \(B\) fixed sufficiently large the series \(\sum_k\sum_{k_0\le l<k} k^2\mathbb E Z_{kl}/U_k\) converges.

Choose one realization with the corresponding series without expectations finite. In every \(k\) delete all larger-block summands in counted tuples, at most \((g+1)\sum_l Z_{kl}\) deletions. The prime count guarantees that at least half the candidates survive for every large \(k\). No \(g+1\) representations of any integer survive since lengths are determined and equal lengths already gave uniqueness. This proves the \(B_2[g]\) condition.

Finally for \(W_k\le x<W_{k+1}\), the count lies between \(\gg_g U_k/k^2\) and \(\sum_{j\le k+1}U_j\le2U_{k+1}\). Increase \(B\) initially if necessary so \(2U_{k+1}\le X_k^a\) for all large \(k\), using \(q_{k+1}<2^{k+2}\). The lower estimate follows since \(\log x=\log X_k+O(k)\) and \(k\asymp\sqrt{\log x}\).

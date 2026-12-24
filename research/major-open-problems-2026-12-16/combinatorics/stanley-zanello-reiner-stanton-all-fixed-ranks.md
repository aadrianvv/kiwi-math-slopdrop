# Centered Gaussian-binomial differences: the Stanley–Zanello conjecture

Write \(G_{k,m}(q)={m\brack k}_q\), of degree \(k(m-k)\). A polynomial below is called symmetric about \(D/2\) when its coefficients at \(j\) and \(D-j\) agree, allowing zero endpoint coefficients.

**Theorem.** For each integer \(k\ge5\) there is \(m_0(k)\) with the following property. Suppose \(m\ge m_0(k)\), \(1\le r<k\), and \(b\ge r\) are integers, and put
\[
D=k(m-k),\qquad s=\tfrac12\bigl(D-r(b-r)\bigr).
\]
If \(s\) is a nonnegative integer, then
\[
G_{k,m}(q)-q^sG_{r,b}(q)
\]
has nonnegative, unimodal coefficients if and only if \(s\ne1\).

For \(r=k-2\) this proves the intended eventual version of [Stanley–Zanello, Conjecture 1.1(iv)](https://arxiv.org/pdf/1711.10033v2#page=2) with exactly its exceptional parameter, as described immediately after that conjecture and in their abstract. Their Theorems 2.2–2.4 settle through \(k=5\), and [Koutschan–Uncu–Wong, §4, Theorems 12–13 and Corollary 14](https://www.ricam.oeaw.ac.at/files/reports/23/rep23-03.pdf#page=8) settle the eventual cases \(k=6,7\). The statement for every finite \(m\ge k\) in the displayed wording is false: for even \(k\ge6\), take \(m=k+1\) and \(b=r=k-2\); subtracting \(q^{k/2}\) from \(1+q+\cdots+q^k\) creates a central valley even though \(s=k/2\ne1\). Their preprint first appeared in 2017 and the journal paper in 2020. It is a generalization of [Reiner–Stanton, Conjecture 9 (1998)](https://link.springer.com/content/pdf/10.1023/A%3A1008623312887.pdf#page=15). Specifically, the substitution \(m=n-1,\ b=n-1+4(R-1),\ r=k-2\), with \(R\) their parameter, gives \(s=n-3-2R(k-2)\), which is even in their domain. Our theorem establishes this original range for each fixed \(k\ge5\) and sufficiently large \(n\), not the unrestricted finite-\(n\) version (Stanley–Zanello already record its \(k=3,n=7,R=0\) counterexample).

The coefficient asymptotics have an important antecedent: [Stanley–Zanello, *Some asymptotic results on q-binomial coefficients*, Theorems 2.4 and 2.6](https://arxiv.org/pdf/1503.06367v2) derive the limiting Euler–Frobenius coefficients and the first difference at each fixed offset from the midpoint when \(k\) is even and at least six. The uniform midpoint-corrected estimate below uses the same pole at \(1\), works simultaneously at every index for either parity, and proves the later conjecture including the adjacent-rank \(r=k-1\) comparison. [Chen–Jia](https://arxiv.org/abs/2011.01467) study a different family with the same rectangular width in the two terms, and prove strict unimodality in a range of those parameters.

## 1. A uniform first-difference profile

Put
\[
A_{k,m}(j)=[q^j] (1-q)G_{k,m}(q),\qquad
P_k(j)=[q^j]\prod_{\ell=2}^k(1-q^\ell)^{-1},
\]
with negative-index coefficients zero. For \(k\ge4\) put
\[
c_k=\frac{k(k+1)-2}{4},\quad
M=m-\frac{k-1}{2},\quad
\eta_k=\max(k-4,\lfloor k/2\rfloor-1).
\]
Here \(\eta_k=k-4\) for \(k\ge5\), and \(\eta_4=1\). With \(x_+=\max(x,0)\), partial fractions give, for all integers \(j\),
\[
P_k(j)=\frac{(j+c_k)_+^{\,k-2}}{k!(k-2)!}
       +O_k\bigl((1+j_+)^{\eta_k}\bigr). \tag{1}
\]
Indeed the pole at \(q=1\) starts with
\[
\frac{1}{k!(1-q)^{k-1}}
\left(1+\tfrac12\sum_{\ell=2}^k(\ell-1)(1-q)+O_k((1-q)^2)\right).
\]
Its top two coefficient terms equal those of \((j+c_k)^{k-2}/[k!(k-2)!]\) because the next term of \(\binom{j+k-2}{k-2}\) inside the numerator has relative coefficient \((k-2)(k-1)/2\), and \((k-1)+\sum_{\ell=2}^k(\ell-1)=\sum_{\ell=2}^k\ell=2c_k\). The remaining contribution from this pole is \(O_k((1+j)^{k-4})\). A root of unity of order \(d>1\) is a pole of order at most \(\lfloor k/d\rfloor\), with coefficient growth \(O_k((1+j)^{\lfloor k/2\rfloor-1})\). This proves (1) for \(j\ge0\), and at negative \(j\) the displayed positive part is bounded in terms of \(k\) alone.

Let \(g_k\) be the density of the sum of \(k\) independent uniform random variables on \([0,1]\), extended by zero outside \([0,k]\). Inclusion–exclusion for the volume of \(\{x\in[0,1]^k:\sum_i x_i\le t\}\) yields
\[
g_k'(t)=\frac{1}{(k-2)!}\sum_{h=0}^k(-1)^h\binom{k}{h}(t-h)_+^{\,k-2}
\quad(k\ge4). \tag{2}
\]
Uniformly for integers \(0\le j\le D/2\) and \(k\ge4\) fixed we have
\[
A_{k,m}(j)=\frac{M^{k-2}}{k!}g_k'\!\left(\frac{j+c_k}{M}\right)
          +O_k(m^{\eta_k}). \tag{3}
\]
In fact the numerator of the rational formula for \((1-q)G_{k,m}\) is \(\prod_{i=1}^k(1-q^{m-k+i})\). For \(h\) indices in a subset \(I\), its corresponding shift is \(hM+\delta_I\), where \(\delta_I=\sum_{i\in I}(i-(k+1)/2)\) is bounded in terms of \(k\) and \(\sum_{|I|=h}\delta_I=0\). Substitute (1) in the numerator expansion. Taylor expansion of \(x_+^{k-2}\) at \(j+c_k-hM\) subtracts a first-order term proportional to \(\delta_I\), which cancels at each \(h\); the remaining error is \(O_k(m^{k-4})\) since the derivative is Lipschitz with constant \(O_k(m^{k-4})\) on the relevant interval of arguments of size \(O_k(m)\). This assertion holds also for \(k=4\), where the derivative of \(x_+^2\) is Lipschitz. The resulting sum equals the main term in (3) by (2); (1) bounds the total remaining coefficient error.

By convolution,
\[
g_\ell'(t)=g_{\ell-1}(t)-g_{\ell-1}(t-1).
\]
For \(\ell\ge3\) this shows inductively that \(g_\ell'(t)>0\) on \(0<t<\ell/2\): \(g_{\ell-1}\) is symmetric and strictly increasing up to its center on its support, and \(t\) lies strictly closer to that center than \(t-1\), with \(t\) inside support. The induction starts with the triangular density \(g_2\). Also, for \(k\ge4\),
\[
g_k''(k/2)=-2g_{k-1}'((k-2)/2)<0.
\]
Thus \(g_k'(t)\ge c(k/2-t)\) on \([1/3,k/2]\) for some \(c>0\) depending on \(k\). The matching upper inequality \(g_k'(t)\le C(k/2-t)\) holds on all of \([0,k/2]\), since \(g'_k\) is Lipschitz and vanishes at the midpoint.

The precise argument correction in (3) matters: if \(d=D/2-j\), then
\[
kM/2-(j+c_k)=d+\tfrac12. \tag{4}
\]
In particular the leading term of (3) remains positive even at the last left-half index. For \(k\ge5\), (3)–(4) give, uniformly for \(m/2<j\le D/2\) once \(m\) is sufficiently large,
\[
A_{k,m}(j)\ge c'_k (1+d)m^{k-3}. \tag{5}
\]
Indeed the argument of \(g_k'\) lies in \([1/3,k/2)\), and the error \(O_k(m^{k-4})\) is absorbed by the positive lower bound. For any \(r\ge4\), the upper inequality for the spline derivative, together with (3) and \(\eta_r\le r-3\), gives
\[
A_{r,b}(u)\le C_r(1+r(b-r)/2-u)(1+b)^{r-3}
\quad (0\le u\le r(b-r)/2). \tag{6}
\]

## 2. All indices and the unique excluded shift

Both Gaussian terms are symmetric about \(D/2\) after shifting. It suffices to prove
\[
A_{k,m}(j)-A_{r,b}(j-s)\ge0
\quad\text{for}\quad 0\le j\le\lfloor D/2\rfloor, \tag{7}
\]
because (7) includes nonnegativity at index zero and nonnegative first differences on the left half. By assumption \(b=O_k(m)\) uniformly in \(r,b\), and \(j-s\le r(b-r)/2\).

If \(m/2<j\le D/2\), the first term is bounded below by (5). The second is zero if \(j-s<0\). Otherwise, for \(r\ge4\) use (6) with \(r(b-r)/2-(j-s)=d\); the result is \(O_k((1+d)m^{r-3})\), lower order than (5) as \(r<k\). For \(1\le r\le3\) its absolute value is \(O(1+m)\): for \(r=1\), \((1-q)G_{1,b}=1-q^b\); for \(r=2,3\), each \(P_r(u)\) in the finite numerator expansion is \(O((1+u)^{r-2})\), since after choosing multiplicities of parts \(2,\dots,r-1\), at most one multiplicity of \(r\) works. As \(k\ge5\), these bounds are also lower order than (5).

If \(0\le j\le m/2\), the first numerator has not begun for large \(m\), and \(A_{k,m}(j)=P_k(j)\). By (1) this is \(\gg_k j^{k-2}\) for \(j\) sufficiently large, while the absolute value of the second term is \(O_k((1+j)^{\max(r-2,0)})\) by the same elementary counting in its numerator expansion (and the separate \(r=1\) formula). Thus (7) holds for every \(j\ge J_k\) in this range, for a finite \(J_k\) independent of \(m,r,b\).

For \(j<J_k\) there is nothing to prove if \(j<s\). If \(s\le j<J_k\), the centering identity forces \(b\to\infty\) uniformly as \(m\to\infty\), because \(r\) is in a fixed finite set and \(s\) is bounded. For large \(m\) the second numerator is therefore inactive too, so its first difference here is \(P_r(j-s)\), where \(P_1\) counts only the empty partition. For \(s=0\) or \(s\ge2\), fix a partition of \(s\) into parts from \(\{2,3\}\) (empty for zero) and adjoin it to any partition counted by \(P_r(j-s)\). This is an injection into the partitions counted by \(P_k(j)\), since \(2,3\le k\) and the added multiset is fixed. This proves (7) at every remaining index.

Finally if \(s=1\), the first three coefficients of the difference are \(1,0,1\) for sufficiently large \(m\). Indeed the first Gaussian coefficients there are \(1,1,2\), while \(b-r\to\infty\) and the second, after shifting, starts \(0,1,1\) for every \(r\ge1\). The valley is incompatible with unimodality, completing the exact classification.

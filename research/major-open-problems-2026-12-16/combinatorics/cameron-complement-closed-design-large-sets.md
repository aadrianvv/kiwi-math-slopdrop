# Complement-closed large sets of linear-strength designs

**Theorem.** For every sufficiently large integer \(m\), put \(t=\lfloor m/100\rfloor\). There is an odd integer \(\ell\ge \exp(m/20)\) and a partition of all \(m\)-subsets of a \(2m\)-set into \(\ell\) simple \(t\)-designs of the same size, each of which separately contains the complement of each of its blocks. Each part has \(\binom{2m}{m}/\ell\) blocks and each \(t\)-set occurs in \(\binom{2m-t}{m-t}/\ell\) of them. In particular there is a complement-closed design of strength greater than one whose number of blocks is a proper divisor of \(\binom{2m}{m}\).

This gives the large-\(m\) answer to [Peter J. Cameron's old problem list, Problem 79 (list dated 2013)](https://cameroncounts.github.io/web/QM/oldprob.html), with linear strength and an exponential number of parts, not just one proper-divisor design. The original asks for every \(m>3\); no finite-exception analysis is claimed here. Earlier work in this campaign produced a Fourier reduction and a particular finite example; this result instead gives whole large-set partitions for every sufficiently large \(m\). The proof uses the general theorem of [Lovett, Rao Karingula and Vardy, *Probabilistic existence of large sets of designs*, JCTA 176 (2020), 105286](https://doi.org/10.1016/j.jcta.2020.105286) ([arXiv Theorem 9, PDF p. 6](https://arxiv.org/pdf/1704.07964#page=6)), which partitions ordinary systems of tests. The additional requirement here is that two complementary blocks must always go into the **same** part. Focused searches on Problem 79 and block-complement-closed large sets did not find this application or the resulting range. A large set whose two designs are exchanged by a point permutation (sometimes called self-complementary) is not the same condition.

## 1. Passing the tests to complementary pairs

Write \(v=2m\), \(\mathcal A=\binom{[v]}m\), and \(\mathcal B=\{\{B,B^c\}: B\in\mathcal A\}\), so \(|\mathcal B|=|\mathcal A|/2\). For every \(S\subseteq[v]\) of size at most \(t\), let \(f_S(B)=1_{\{S\subseteq B\}}\). Let \(W\subseteq\mathbb Q^{\mathcal A}\) be their span. The tests of size precisely \(t\) already span \(W\): summing their indicators over \(t\)-sets containing \(S\) gives \(\binom{m-|S|}{t-|S|}f_S\). The complement involution \(\kappa\) acts on \(W\), since
\[
 f_S(B^c)=\sum_{R\subseteq S}(-1)^{|R|} f_R(B).
\]
On \(\mathcal B\) use the space \(V\) spanned by \(\phi_S(\{B,B^c\})=f_S(B)+f_S(B^c)\). Thus \(V\) is exactly the complement-invariant part of \(W\) after folding the coordinates into pairs. Constants belong to \(V\); the point permutation group is transitive on \(\mathcal B\) and preserves \(V\). Selecting independent tests gives an integer basis of \(V\) with \(\ell_\infty\) bound \(c_2=2\), and \(d=\dim V\le \binom vt\le(ev/t)^t\).

We use the bound \(c_3\le (4ev/t)^{2t}\) for an \(\ell_1\)-bounded integer spanning set of \(W^\perp\), proved for the ordinary inclusion tests in [Kuperberg, Lovett and Peled, *Probabilistic existence of regular combinatorial structures*, §3.3, PDF pp. 19–21](https://arxiv.org/pdf/1302.4295#page=19). To obtain the same bound for \(V^\perp\), map \(g\in W^\perp\) to \(Pg\), where \((Pg)(\{B,B^c\})=g(B)+g(B^c)\). It annihilates \(V\), since lifted tests are in \(W\). The map is onto over \(\mathbb Q\): for \(h\in V^\perp\), its lift \(g(B)=h(\{B,B^c\})/2\) annihilates \(W\) because \(f(B)+f(B^c)\) is a paired test for every \(f\in W\), and \(Pg=h\). It preserves integrality on integer inputs and does not increase \(\ell_1\) norm. The images of the bounded integer spanning set of \(W^\perp\) therefore span \(V^\perp\) and give the required bound. No assertion about generating the entire integer kernel as a lattice is needed.

## 2. Divisibility without dividing a symmetric weight by two

Suppose \(\ell\) is odd and
\[
 \ell\ \bigm|\ \binom{2m-s}{m-s}\qquad(0\le s\le t).                     \tag{1}
\]
The Wilson–Graver–Jurkat lattice theorem for ordinary inclusion tests ([KLP, Theorem 3.7, PDF p. 19](https://arxiv.org/pdf/1302.4295#page=19)) gives integer weights \(a(B)\) on \(\mathcal A\) with \(\sum_B a(B)f(B)=\ell^{-1}\sum_B f(B)\) for every \(f\in W\). Indeed its divisibility criterion is exactly integrality of these lower incidence counts when the prescribed top index is \(\binom{2m-t}{m-t}/\ell\). The complement weight \(a(B^c)\) has the same property since \(\kappa\) preserves \(W\) and the uniform sums. So does the complement-invariant **integer** weight
\[
 a_*(B)=\frac{\ell+1}{2}\,[a(B)+a(B^c)]-1.
\]
Here twice the desired uniform moments are multiplied by \((\ell+1)/2\) and then the full uniform moments are subtracted. On a pair \(\{B,B^c\}\) use its common value \(a_*(B)\), not their sum. This gives the exact integer lattice point \(\ell^{-1}\sum_{C\in\mathcal B}\phi(C)\) in the paired test lattice. Also \(\ell\) divides \(|\mathcal B|\) by (1) at \(s=0\) and oddness.

## 3. The large-set theorem and the scale

The cited arXiv Theorem 9 of Lovett–Rao Karingula–Vardy gives an equal partition into \(\ell\) subsets with the desired paired test moments if, in addition to the verified hypotheses,
\[
 |\mathcal B|> C\,d^6\ell^7c_3^3
                     \log^3(d c_2c_3\ell)                               \tag{2}
\]
for an absolute constant \(C\).

Choose \(\ell\) by multiplying distinct primes in \((m,3m/2)\) until the product first crosses \(e^{m/20}\). This is possible for all sufficiently large \(m\) by the prime number theorem, since the sum of their logarithms is asymptotic to \(m/2\). We have
\[
 m/20\le \log\ell\le m/20+\log(3m/2).
\]
Every selected prime is greater than both denominator-factorial arguments \(m\) and \(m-s\) in \(\binom{2m-s}{m-s}\), but below \(2m-s\) for \(s\le t\). Thus their product satisfies (1). With \(t=\lfloor m/100\rfloor\), the logarithm of the right side of (2) is at most
\[
 6t\log(ev/t)+6t\log(4ev/t)+7\log\ell +O(\log m)
 \ \le\ m\left[\frac{12\log(200e)+6\log4}{100}+\frac7{20}+o(1)\right].
\]
The bracket tends to \(1.18898\ldots<\log4\), while \(\log|\mathcal B|=m\log4+O(\log m)\). This verifies (2). Expand each part of the paired partition into its two blocks per selected pair. They are distinct, each expanded part is closed under block complement, and its counts for every \(S\) of size at most \(t\) are exactly \(\binom{2m-|S|}{m-|S|}/\ell\). This proves the theorem.

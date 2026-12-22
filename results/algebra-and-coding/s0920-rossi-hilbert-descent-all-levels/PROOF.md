# Arbitrarily large Gorenstein Hilbert drops at every prescribed level

Research manuscript, 19 December 2026 UTC. Independently checked; no external peer review.

**Theorem.** For every \(h\ge2\) and every field \(K\), there exist infinitely many one-dimensional Gorenstein numerical semigroup domains \(K[[S]]\) with arbitrarily large positive \(H_S(h-1)-H_S(h)\). More precisely, for fixed \(h\) the maximum of this difference over symmetric numerical semigroups of embedding dimension at most \(R\) satisfies
\[
                            \Theta_h(R^{h-1})\qquad(R\to\infty).
\]
For \(h\ge3\), the lower bound is attainable at *each exact* sufficiently large embedding dimension \(R\). In fact the upper bound applies to all Noetherian local rings of embedding dimension at most \(R\).

**Priority.** The original negative answer to Rossi is due to [Oneto–Strazzanti–Tamone, *One-dimensional Gorenstein local rings with decreasing Hilbert function*, Theorem 3.3](https://arxiv.org/pdf/1602.00334#page=11) (2016 preprint, 2017 publication). Their prescribed-level theorem proves arbitrarily large drops outside the two progressions \(\{14+22k,35+46k:k\ge0\}\), in various kinds of rings including numerical semigroup domains; their Example 3.9 already supplies an isolated drop at level \(14\). We use their level-two domains as seeds. The new conclusions are the absence of all exceptional levels for arbitrarily large drops in domains, and the sharp embedding-dimension power. The normal-form argument below is in the spirit of [Jafari–Zarzuela Armengou, Propositions 3.8 and 3.12](https://arxiv.org/abs/1303.3789) for specific gluings, but here the gluing multiplier on the auxiliary side is its multiplicity, a minimal generator, so we verify the formula directly. No new claim is made about four-generated semigroups.

## 1. A shift multiplier for symmetric semigroups

For a numerical semigroup \(S\) of multiplicity \(m\), let \(\operatorname{ord}_S(x)\) be the longest expression of \(x\) as a sum of nonzero elements, with \(\operatorname{ord}_S(0)=0\). Then \(H_S(n)\), the dimension of \(\mathfrak m^n/\mathfrak m^{n+1}\) in \(K[[S]]\), counts the elements of order \(n\), since monomials form a basis for this quotient. Write \(\mathcal H_S(z)=\sum_{n\ge0}H_S(n)z^n\). Also \(H_S(n)\le m\): two distinct elements in the same residue class modulo \(m\) have different orders, since adding \(k m\) increases order by at least \(k\).

Fix \(q\ge3\), and set \(T_q=\langle q,q+1,\ldots,2q-2\rangle\). Its Apéry set modulo \(q\), the set of least elements in the \(q\) residue classes, is
\[
                    \{0,q+1,\ldots,2q-2,3q-1\}.
\]
Indeed the only missing residue among \(0,q+1,\ldots,2q-2\) is \(q-1\); \(2q-1\) is not in the semigroup and \(3q-1=(q+1)+(2q-2)\) is. These least elements have respective orders \(0,1,\ldots,1,2\), and
\[
      \operatorname{ord}_{T_q}(w+kq)=\operatorname{ord}_{T_q}(w)+k
                    \quad(w\in\operatorname{Ap}(T_q,q),\ k\ge0),
\]
since the displayed construction gives the lower bound and division by \(q\) gives the same upper bound. Complementing in \(3q-1\) permutes this Apéry set, so \(T_q\) is symmetric.

Choose \(b\in S\) with \(b>m\) and \(\gcd(b,q)=1\), which is possible by cofiniteness, and put \(S'=qS+bT_q\). This is a numerical semigroup of multiplicity \(qm\): its generators have greatest common divisor one, and its two summands have multiplicities \(qm,qb\). Every element has a unique normal form \(qs_0+bw\) with \(s_0\in S\), \(w\in\operatorname{Ap}(T_q,q)\), by reducing the auxiliary term modulo \(q\) and absorbing multiples of \(bq\). Another representation \(qx+by\) with \(x\in S\), \(y\in T_q\) therefore has \(y=w+kq\), \(x=s_0-kb\) for \(k\ge0\). Splitting any nonzero summand in \(S'\) into its two components if both are nonzero shows that the maximum length at a fixed such pair is \(\operatorname{ord}_S(x)+\operatorname{ord}_{T_q}(y)\). Since
\[
 \operatorname{ord}_S(s_0)\ge\operatorname{ord}_S(x)+k\operatorname{ord}_S(b)
                    \ge\operatorname{ord}_S(x)+k,
\]
this length is maximized at the normal form. It follows that
\[
             \mathcal H_{S'}(z)=\mathcal H_S(z)\bigl(1+(q-2)z+z^2\bigr),
             \qquad \nu(S')=\nu(S)+q-2 .                         \tag{2}
\]
Here \(\nu\) is the embedding dimension.

Subtracting \(qm\) in the unique normal form also gives
\[
 \operatorname{Ap}(S',qm)
       =\{qa+bw:a\in\operatorname{Ap}(S,m),\,w\in\operatorname{Ap}(T_q,q)\}.
\]
In particular, symmetry of \(S\) is preserved. To see the Apéry criterion being used, if \(W\) is the largest Apéry element at multiplicity \(m\), the Frobenius number is \(W-m\). When the Apéry set is stable under \(a\mapsto W-a\), writing any integer as \(a+km\) identifies its reflection about \(W-m\) as \((W-a)-(k+1)m\), so exactly one lies in the semigroup. The converse follows by the same reflection and the minimality of each representative. Thus the product description preserves the criterion. By [Kunz's symmetry criterion](https://doi.org/10.1090/S0002-9939-1970-0265353-7), every symmetric ring used here is Gorenstein over any field.

One extra consequence of (2) is approximate translation of an entire Hilbert profile. If \(S^{(k,q)}\) is obtained from \(S\) by \(k\) successive operations with the same \(q\), then
\[
 \sup_{n\in\mathbb Z}
 \left|q^{-k} H_{S^{(k,q)}}(n)-H_S(n-k)\right|
                       \ \le\ 2km/q ,
\]
where the functions are zero at negative indices. Indeed, divide each multiplier in (2) by \(q\) and view its coefficients as a probability law on \(\{0,1,2\}\) with mass \(1-2/q\) at \(1\). With probability at least \(1-2k/q\) all \(k\) shifts equal one; any remaining difference is at most \(m\).

## 2. Optimal power at every level

The specific level-two seeds in the proof of [Oneto–Strazzanti–Tamone, Theorem 3.3](https://arxiv.org/pdf/1602.00334#page=11) are symmetric semigroups \(S_i\) with
\[
 \nu_i=108\,2^i-1,\qquad
 H_i(1)-H_i(2)=2^{i+1}-1,\qquad
 m_i=136\,2^i .
\]
Indeed their Example 3.1 has initial entries \(H(1)=54\), \(H(2)=52\), type \(53\), and multiplicity \(68\). Lemma 3.2 doubles every positive Hilbert entry at each almost symmetric duplication and gives type \(54\,2^i-1\). Their final canonical duplication is symmetric and uses Proposition 1.4, giving the displayed three quantities. The symmetric semigroup realization uses numerical duplication as explained after their Theorem 3.3.

Fix \(h\ge3\) and \(k=h-2\). At each of \(k\) steps use one integer \(N_j\ge1\) and the multiplier \(1+N_jz+z^2\) of (2), i.e. \(q=N_j+2\). For any sufficiently large desired *exact* embedding dimension \(R\), choose \(i\) with \(2^i\) between two fixed positive constant multiples of \(R\) and \(\nu_i\le R/2\), then divide \(R-\nu_i\) into \(k\) positive integers \(N_j\) differing by at most one. Thus every \(N_j\asymp_h R\) and the final embedding dimension is exactly \(R\). The coefficient at degree \(k\) of the product of multipliers is at least \(\prod_j N_j\asymp_h R^k\). Every other coefficient is \(O_h(R^{k-1})\), since the only term involving all \(k\) of the \(N_j\)'s selects \(z\) in every factor and has degree \(k\).

Write \(\Delta H_i(n)=H_i(n)-H_i(n-1)\) with \(H_i\) zero at negative indices. The final first difference at level \(h\) is the convolution with that product. Its degree-\(k\) term multiplies \(\Delta H_i(2)=-(2^{i+1}-1)\) and is negative of magnitude \(\Omega_h(R^{k+1})\). All other terms together are \(O_h(R^k)\), since \(|\Delta H_i(n)|\le m_i=O(R)\). This proves the claimed lower bound at exact \(R\) and gives infinitely many non-isomorphic domains as \(R\) varies. At \(h=2\), taking the largest \(\nu_i\le R\) gives a drop \(\Omega(R)\), already implicit in those seeds.

Finally \(\mathfrak m^{h-1}/\mathfrak m^h\) is spanned by the degree-\((h-1)\) products of any minimal set of generators of \(\mathfrak m\), so for embedding dimension at most \(R\) its dimension is at most \(\binom{R+h-2}{h-1}\). This bounds the positive drop and proves sharpness of the power.

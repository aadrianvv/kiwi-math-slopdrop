# Degree-uniform weight lower bounds for polynomial exact thresholds

> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/r314.md). This is an internal review of a proposed proof, not a formal verification or external peer review.

## 1. Statement

An exact threshold representation on $\{0,1\}^n$ is an integer polynomial $P$ with $f=1$ precisely on $P=0$. Its weight here is the largest absolute coefficient. There is no sign condition away from the zero set. Write $\log$ for the binary logarithm.

**Theorem.** There is an absolute constant $C$ such that, for all integers $2\le k\le D$ and all even $r\ge2$, there is an explicit function on at most
$$
C k r D^2\log(2D)
$$
bits of minimum exact threshold degree $k$ for which **every** exact threshold representation of degree at most $D$ has a nonconstant coefficient of magnitude at least $2^{D r^k}$. Multilinearity of the representation is not required.

In particular, for $n\ge 2C k D^2\log(2D)$, padding by ignored bits and taking the largest allowable even $r$ gives
$$
\log W\ \ge\ D\left(\frac{c n}{k D^2\log(2D)}\right)^k,\qquad c=1/(2C).
\tag{1}
$$
This is a genuine degree-increase statement: for any fixed $k\le D$, a degree-$k$ equation requires weight $2^{\Omega_{k,D}(n^k)}$ even at degree $D$. It is also uniform when the degrees grow.

**Context.** In their concluding open question, Babai, Hansen, Podolskii and Sun [1] ask for exact-threshold analogues of Beigel's linear-source bound and its generalization to higher-degree source functions. Here we address the latter. For comparison, the ordinary-sign result of Podolskii [2] gives an exponent $(\delta n/D^4)^k$ for $k\le D\le\epsilon n^{1/5}/\log n$. In that range (1) gives at least that form of bound with an absolute constant in place of $\delta$, since $k\log(2D)\le D^2$. The models differ; no improvement for ordinary-sign thresholds or claim about DNF size is intended. A [separate elementary argument](DEGREE-INCREASE.md) gives a stronger range for a linear source.

## 2. Logical digits and their Boolean encoding

Set
$$
q=2D,\qquad L=3rq,\qquad B_k=-2,\qquad B_i=B_{i+1}^{\,r}\quad(1\le i<k).
$$
Use $2k$ formal polynomials $X_i(t),Z_i(t)$ of degree at most $L$, with each coefficient a separate logical digit. The desired equation is
$$
\prod_{i=1}^k X_i(B_i)=\prod_{i=1}^k Z_i(B_i).
\tag{2}
$$
Each side is a product of $k$ linear forms in the digits.

Set $A=(q+1)^5$, $u=\lceil\log_4(A+1)\rceil$, $b=2u-1$. Encode **each** logical digit by $b$ separate blocks of $3q+3$ bits each. If their counts of ones are $y_0,\dots,y_{b-1}$, the logical digit is
$$
\sum_{j=0}^{b-1}(-2)^j y_j.
\tag{3}
$$
The Boolean function is 1 exactly when (2) holds for these digits. It uses $2k(L+1)b(3q+3)$ bits, of the claimed order. Its degree is exactly $k$: retain just one bit in the zeroth block of the constant coefficient of each $X_i$, setting all others to zero. On this subcube a representing polynomial must vanish everywhere except at the all-ones point, where it is nonzero. Its multilinearization is a nonzero multiple of the product of those $k$ bits.

Let $P$ be any integer exact representative of degree at most $D$. Multilinearize it to $P_0$ and let $W_0$ be the largest absolute coefficient of $P_0$. Its constant is zero by (2). Multilinearize $P_0^2$ and average over independent permutations of the bits in each block. This gives a polynomial $Q$ in the block counts of degree at most $q$: a monomial on $j$ specified bits in a block of size $a$ contributes $\binom{y}j/\binom aj$. At every realizable count vector, $Q$ is zero when (2) holds and at least 1 otherwise. The square is important because signs off the zero set are not prescribed.

Let $R$ be $Q$ with each digit's block counts formally set equal to $(w,0,\ldots,0)$, where $w$ is that digit's indeterminate. Then
$$
R=0 \quad\text{for all integer digits in }[0,A]\text{ satisfying (2)}.
\tag{4}
$$
To see this even for digits exceeding the physical block size, first represent $w$ by its base-four expansion placed in the even-numbered blocks of (3), with digits at most 3. Add arbitrary multiples $c_j(2e_j+e_{j+1})$ for $0\le j<b-1$, independently for every digit, with $c_j\in\{0,\ldots,q\}$. Every resulting count is between 0 and $3q+3$ and the digit has not changed. The polynomial $Q$ after this substitution has degree at most $q$ in every carry parameter. On the full product grid it vanishes by (2), and hence it vanishes for all real carry parameters by iterated univariate interpolation. The carry directions are independent and span the kernel of (3). We may therefore replace the physical counts by $(w,0,\ldots,0)$, proving (4).

## 3. Supplying enough zeros by polynomial products

Write $s=k-1$. Choose real auxiliary polynomials $g_i,h_i$ of degree at most $q$ for $1\le i\le s$. Let $f_1$ have degree at most $L-q$ and $f_i$ for $2\le i\le s$ degree at most $L-(r+1)q$. Set $g_0=h_0=1$, and use
$$
X_i(t)=h_{i-1}(t^r) f_i(t)g_i(t),\qquad
Z_i(t)=g_{i-1}(t^r) f_i(t)h_i(t)\qquad(1\le i\le s).
\tag{5}
$$
For the last pair use a scalar $\lambda$ and arbitrary polynomials $U,V$ of degree at most $L-1$:
$$
X_k(t)=\lambda h_s(t^r)+(t+2)U(t),\qquad
Z_k(t)=\lambda g_s(t^r)+(t+2)V(t).
\tag{6}
$$
All degree budgets are respected. Equation (2) holds identically: successive evaluations use $B_{i+1}^r=B_i$ and the last terms $(t+2)U,(t+2)V$ vanish at $B_k$.

Give every auxiliary coefficient and $\lambda$ independently the values $0,\ldots,q$. Each coefficient in (5) is a sum of at most $(q+1)^2$ products of at most three such numbers (fix the exponents in the two short factors). Each coefficient in (6) is at most $q^2+3q$. Thus all digits are integers in $[0,A]$. By (4), $R$ vanishes. Each substituted digit is of degree at most one in **each individual parameter**, so the substituted $R$ has individual degrees at most $q$. Grid interpolation shows that $R$ vanishes under (5)–(6) for **all real** auxiliary parameters.

On (5) write
$$
\prod_{i=1}^s X_i(B_i)=J g_s(B_s),\qquad
\prod_{i=1}^s Z_i(B_i)=J h_s(B_s),
$$
where $J=\prod_{i=1}^s f_i(B_i)\prod_{i=1}^{s-1}g_i(B_i)h_i(B_i)$. For any real $\eta$, substitute in $R$ the **constant polynomials**
$$
X_k(t)=\eta\prod_{i=1}^s Z_i(B_i),\qquad
Z_k(t)=\eta\prod_{i=1}^s X_i(B_i).
\tag{7}
$$
Call the result $R_\eta$. On (5), equations (7) are instances of (6): take $\lambda=\eta J$ and use the fact that a degree-$L$ polynomial vanishing at $-2$ is divisible by $t+2$. This uses no division by a digit or a product value. Thus $R_\eta$ vanishes under (5). Moreover $R_\eta$ has total degree at most $q$ **in each pair** of coefficient vectors $(X_i,Z_i)$ separately, as every substituted entry in (7) is at most linear in that pair.

We next show that these vanishing identities imply $R_\eta=0$ identically, not just for special factorizations.

## 4. Removing the factorizations

**Lemma.** Let $L=3rq$. If a polynomial $F$ of the coefficient vectors $(X_i,Z_i)_{1\le i\le s}$ has total degree at most $q$ in each pair separately and vanishes on all real assignments (5), then $F$ is identically zero.

**Proof.** We use the elementary fact that a polynomial of total degree at most $q$ on a vector space is zero if it vanishes on all vectors supported on at most $q$ coordinates in some basis. Indeed every monomial is detected on the coordinate subspace of its own support.

Work backwards through $i=s,s-1,\dots,1$. Assume pairs later than $i$ have already been made arbitrary, while pairs up to $i$ still have form (5). Fix the later pairs and all parameters before $i$.

**Removing a common factor.** Put $L'=L$ if $i=1$, and $L'=L-rq$ otherwise. We first show vanishing whenever
$$
X_i(t)=h_{i-1}(t^r)Y(t),\qquad
Z_i(t)=g_{i-1}(t^r)W(t)
\tag{8}
$$
for arbitrary $Y,W$ of degree at most $L'$. In the coefficient vectors of $Y,W$ the total degree is at most $q$. Use evaluations at $L'+1$ fixed distinct real nodes as coordinates for each. If at most $q$ coordinates of the combined pair are nonzero, at least $L'+1-q$ nodes are common zeros. Select $L'-q$ of these to form a common monic factor $f_i$ of degree $L'-q$; both quotients have degree at most $q$. This is an instance of (5). The support fact proves (8). When $i=1$ this finishes the proof.

**Removing the link to the previous pair.** Suppose $i>1$. Temporarily restrict $X_i,Z_i$ to
$$
X_i(t)=H(t^r)Y_0(t),\qquad Z_i(t)=G(t^r)W_0(t)
\tag{9}
$$
where $H,G$ are any monic polynomials of degree $2q$ with distinct real roots in each, and $Y_0,W_0$ have degree at most $L-2rq$. Fix these data and the earlier parameters except $g_{i-1},h_{i-1}$. If $g_{i-1}$ is any nonzero multiple of a product of $q$ distinct linear factors of $G$, and $h_{i-1}$ is similarly chosen from $H$, then (9) is allowed in (8): the remaining degrees are at most $L-rq$.

In the resulting evaluation of $F$, the pair (9) is now fixed, and $g_{i-1},h_{i-1}$ occur only in pair $i-1$. Write each as a nonzero scalar times a product of $q$ linear factors. In each individual root the degree of the evaluated $F$ is at most $q$, because every coefficient of pair $i-1$ is at most linear in that root. For one root, fixing the other $q-1$ distinct choices in its list leaves $2q-(q-1)=q+1$ possible values. Thus one may free that root by interpolation, then free the next (the already freed roots impose no restrictions), and so on in both lists. This gives vanishing for all real roots and nonzero leading scalars, hence for arbitrary $g_{i-1},h_{i-1}$ of degree at most $q$: polynomials of degree $q$ with distinct real roots form a nonempty open subset of coefficient space. Equivalently, one can extend the root identities to complex roots and apply factorization. The restriction (9) is now independent of all earlier parameters.

**Removing the temporary restrictions.** Hold the earlier parameters fixed. Decompose
$$
X_i(t)=\sum_{\ell=0}^{r-1}t^\ell X_{i,\ell}(t^r)
$$
and similarly for $Z_i$. Each residue polynomial has maximum possible degree $3q$ if $\ell=0$, and $3q-1$ otherwise. Use evaluations on the same $3q$ distinct real nodes as coordinates for each residue, adding a common extra node for the two degree-$3q$ residues. These are invertible linear coordinates on the pair. If at most $q$ of all these coordinates are nonzero, at least $2q$ of the first $3q$ nodes are zeros of **every** residue polynomial. Taking $H=G$ with those $2q$ roots exhibits (9), with the required quotient degree bound. The support fact now makes the pair $(X_i,Z_i)$ arbitrary. This completes the backwards induction. $\square$

## 5. A small displacement forces a large weight

Apply the lemma to $R_\eta$. Choose
$$
X_i(t)=1\ (i\le s),\qquad
Z_1(t)=t^L,\qquad Z_i(t)=1\ (2\le i\le s).
$$
Take $\tau=B_1^{-L}=2^{-Lr^{k-1}}=2^{-3q r^k}$, which is positive since $r$ is even. By (7) with $\eta=\tau$, the resulting $R$ is zero at $X_k(t)=1$, $Z_k(t)=\tau$. Let $p(z)$ denote the same specialization with $Z_k(t)=z$.

We have $p(\tau)=0$, whereas $p(0)\ge1$: the latter logical digits consist of $2k-1$ ones and otherwise zeros, so the count vector defining $R$ is physically realized, and (2) fails there. Expand
$$
p(z)=\sum_{j=0}^{q} a_j\binom zj .
$$
Each coefficient in the multilinearization of $P_0^2$ has magnitude at most $3^q W_0^2$, because two monomial supports with given union of size at most $q$ have at most $3^q$ choices. For $a_j$, the blocks with count zero contribute nothing to any nonempty monomial there. Each of the $2k-1$ blocks with count one contributes either no bit or a single bit, and the variable block contributes $j$ bits. For each of the at most $2^{2k-1}$ selections of unit-count blocks the symmetrization gives an **average** of coefficients, using the binomial normalization in §2. Hence $|a_j|\le 2^{2k-1}3^q W_0^2$.

Since $0<\tau<1$, we have $|\binom{\tau}j|\le\tau/j$ for $j\ge1$. With $H_q=\sum_{j=1}^q 1/j$ this yields
$$
1\le |p(0)-p(\tau)|\le 2^{2k-1}3^q W_0^2\tau H_q .
$$
Finally a multilinear coefficient with support of size $j$ collects at most $\binom Dj$ original coefficients, by counting positive exponent lists of sum at most $D$. Thus if $W$ is the largest absolute coefficient of $P$, then $W_0\le2^D W$. Consequently
$$
\log W\ \ge\ 3D r^k-k+\tfrac12-D\log 3-D-\tfrac12\log H_{2D}
\ \ge\ D r^k ,
$$
using $2\le k\le D$, $r^k\ge4$, and $H_{2D}\le2D\le2^D$. This proves the theorem. $\square$

## References

1. L. Babai, K. A. Hansen, V. V. Podolskii and X. Sun, [*Weights of exact threshold functions*](https://doi.org/10.1070/IM9113), Izvestiya: Mathematics **85** (2021), 1039–1059, concluding open question. See also [the author manuscript, §4, p. 11](https://homepage.mi-ras.ru/~podolskii/files/ExactWeights.pdf#page=11) and the [2010 conference version](https://doi.org/10.1007/978-3-642-15155-2_8).
2. V. V. Podolskii, [*Degree-uniform lower bound on the weights of polynomials with given sign function*](https://www.mathnet.ru/eng/tm3327), Proceedings of the Steklov Institute of Mathematics **274** (2011), 231–246, [doi:10.1134/S0081543811060149](https://doi.org/10.1134/S0081543811060149). This is the ordinary-sign comparison, not an exact-threshold bound.

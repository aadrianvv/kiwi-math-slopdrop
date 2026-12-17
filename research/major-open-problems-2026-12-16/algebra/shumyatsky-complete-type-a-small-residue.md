# Coprime commutators: the remaining small type-A cases

**Theorem.** Every element of every nonabelian finite simple projective special linear group \(\mathrm{PSL}_n(q)\) is a commutator \(xyx^{-1}y^{-1}\) with \(\gcd(|x|,|y|)=1\). This completes the projective special linear family in Shumyatsky's [Kourovka Notebook Problem 18.117 (2014)](https://eprints.maths.manchester.ac.uk/2087/1/18tkt.pdf#page=141), not the problem for other families of simple groups.

The companion [all-centers argument](shumyatsky-type-a-all-centers.md) gives all \(n\ge4\), except \((n,q)=(7,2)\), without finite checks in that range. The [degree-three argument](shumyatsky-coprime-commutators-psl3.md) covers \(n=3,q\ge5\). The remaining \(\mathrm{PSL}_3(2),\mathrm{PSL}_3(3),\mathrm{PSL}_3(4)\) have respective orders \(168,5616,20160\), from \(q^3(q^2-1)(q^3-1)/\gcd(3,q-1)\), so each is covered by [Ferudun, October 2026](https://eulersolve.org/papers/kou-18-117/), whose certified theorem covers all nonabelian finite simple groups of order below \(10^9\). Those cases are prior, as is \(n=2\) by [Pellegrini–Shumyatsky](https://arxiv.org/abs/1209.6377). We give an independent short treatment for the sole exceptional rank/field pair in the all-centers argument.

## 1. A Singer conjugator over the binary field

Write \(G=\mathrm{PSL}_7(2)=\mathrm{SL}_7(2)=\mathrm{GL}_7(2)\), identifying the groups since \(\mathbb F_2^\times=\{1\}\). Choose a cyclic irreducible matrix \(A\) of degree seven: for example multiplication by a nonidentity element of \(\mathbb F_{128}^\times\). It has order \(127\), which is prime. If \(B\) is similar to \(A\), fix any nonzero \(v\). Both \(A\) and \(B\) are cyclic on \(v\), since any nonzero vector in a simple polynomial module generates it. The linear map \(Y\) sending \(A^iv\) to \(B^iv\) for \(0\le i\le6\) fixes \(v\) and conjugates \(A\) to \(B\): at the final basis vector this follows from their common monic minimal polynomial. Since the multiplicative order of \(2\) modulo \(127\) is \(7\), no element fixing a nonzero vector of \(\mathbb F_2^7\) has order divisible by \(127\). Indeed an operator preserving a line is block triangular with remaining block of degree six, none of whose eigenvalues can have order divisible by \(127\); its possible unipotent factor contributes only a power of \(2\). Hence \(AB^{-1}=[A,Y]\) is a coprime commutator.

For any nonprimary target \(g\) (characteristic polynomial with at least two distinct irreducible factors), apply [Bünger–Nielsen, Theorem 4.2](https://doi.org/10.1016/S0024-3795(99)00138-X), restated in [Nielsen, Theorem 1.3](https://arxiv.org/pdf/2606.17885#page=1): the product of any two cyclic similarity classes over an arbitrary field contains every nonprimary matrix of the corresponding determinant. The classes of \(A\) and \(A^{-1}\) give \(g=A_1B_1^{-1}\) with \(A_1,B_1\) both similar to \(A\), so the preceding argument applies. A primary target that is not unipotent necessarily has irreducible characteristic polynomial of degree seven (the only divisors of seven are one and seven, and \(X+1\) is the only invertible degree-one case). Identify it with \(m_\xi\), multiplication by \(\xi\in\mathbb F_{128}^{\times}\). The Frobenius \(\sigma(v)=v^2\) has order \(7\), and \([m_{\xi^{-1}},\sigma]=m_\xi\), as \(\sigma m_\xi\sigma^{-1}=m_{\xi^2}\). The two orders \(127,7\) are coprime.

## 2. The unipotent certificate

The identity is immediate. A transvection is conjugate to a commutator of order \(2\) and \(3\) elements on a three-dimensional subspace, extended by the identity. On this subspace use \(u=I+E_{12}\) and \(v=\operatorname{diag}(1,\begin{psmallmatrix}0&1\\1&1\end{psmallmatrix})\): \(u\) and \(vuv^{-1}\) are distinct transvections with the same image line for their nilpotent parts, each killing that line. Thus \([u,v]=u(vuv^{-1})\) is a nonidentity transvection.

There remain thirteen Jordan partitions. For each Jordan representative \(J\) (ones on the first superdiagonal within blocks), the table in the verifier below gives a binary matrix \(A\) by its seven column bitmasks, with the row indexed \(i\) encoded at bit \(i\) for \(0\le i<7\). Set \(B=J^{-1}A\). The verifier checks the whole matrix identities \(A^7=A+I\) and \(B^7=B+I\). It also checks that \(f(X)=X^7+X+1\) is irreducible: any possible nontrivial factorization has a monic factor of degree at most three, and all such divisors are excluded by polynomial division. Thus \(A,B\) are similar irreducible matrices of order \(127\). Since \(AB^{-1}=J\), the argument of Section 1 supplies a coprime commutator. Finally the list of partitions is compared with independent partition generation, excluding just the identity and one-transvection partitions dealt with above. No group search or numerical arithmetic is used in replay.

```python
data = [
    ([7], [91,71,5,58,113,14,68]),
    ([6,1], [14,52,78,95,7,123,90]),
    ([5,2], [53,104,62,123,33,47,1]),
    ([5,1,1], [92,57,8,15,63,104,120]),
    ([4,3], [53,91,21,33,10,26,102]),
    ([4,2,1], [61,100,71,98,120,79,72]),
    ([4,1,1,1], [60,50,101,64,30,40,46]),
    ([3,3,1], [72,23,28,63,54,59,83]),
    ([3,2,2], [75,88,54,80,69,51,90]),
    ([3,2,1,1], [71,62,79,84,47,74,122]),
    ([3,1,1,1,1], [28,76,75,94,108,70,85]),
    ([2,2,2,1], [45,7,62,49,116,22,58]),
    ([2,2,1,1,1], [44,40,81,59,47,112,57]),
]

I = [1 << j for j in range(7)]
def app(A, v):
    out = 0
    for j in range(7):
        if (v >> j) & 1:
            out ^= A[j]
    return out

def mul(A, B):
    return [app(A, v) for v in B]

def pow_mat(A, k):
    P = I
    for _ in range(k):
        P = mul(A, P)
    return P

def inverse_jordan(parts):
    N = [0]*7
    k = 0
    for r in parts:
        for j in range(1, r):
            N[k+j] = 1 << (k+j-1)
        k += r
    # (I+N)^(-1) = I+N+...+N^6 in characteristic two.
    R = I[:]
    for j in range(1, 7):
        R = [a^b for a,b in zip(R,pow_mat(N,j))]
    return R

def poly_mod(a,b):
    while a and a.bit_length() >= b.bit_length():
        a ^= b << (a.bit_length() - b.bit_length())
    return a
for degree in (1,2,3):
    for b in range(1 << degree, 1 << (degree+1)):
        assert poly_mod(131, b) != 0

def partitions(n, cap):
    if n == 0:
        yield ()
    for a in range(min(n,cap),0,-1):
        for rest in partitions(n-a,a):
            yield (a,)+rest

def vanishes(A):
    return pow_mat(A,7) == [a^b for a,b in zip(A,I)]
seen = set()
for parts,A in data:
    p = tuple(parts)
    assert p not in seen
    seen.add(p)
    B = mul(inverse_jordan(parts),A)
    assert vanishes(A) and vanishes(B), parts
assert seen == set(partitions(7,7))-{(1,)*7,(2,)+(1,)*5}
print("PASS: irreducible degree seven; 13 witnesses; 15 partitions")
```

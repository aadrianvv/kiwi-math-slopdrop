# A four-term prime-field unit decomposition in arithmetic progression

Cameron and Preece asked [BCC22.24 (St Andrews, 2009), p.21](https://webspace.maths.qmul.ac.uk/p.j.cameron/preprints/prob22.pdf#page=21), published as Problem 526 in *Discrete Mathematics* 311 (2011), p.1083, whether an arithmetic progression of \(k>3\) nonidentity units modulo a prime can generate an internal direct product of the whole unit group. This is also [Cameron's numbered Problem 83](https://cameroncounts.github.io/web/QM/oldprob.html). The answer is **yes**, already for \(k=4\):
\[
\mathbb F_{118819}^{\times}
  =\langle17314\rangle\times\langle55926\rangle
   \times\langle94538\rangle\times\langle14331\rangle .
\]
The common difference is \(38612\bmod118819\). The respective orders are \(41,7,9,46\). They are pairwise coprime and their product is \(118818\). This positive answer does not depend on an exhaustive search or assert existence for every \(k>3\).

## 1. Short exact certificate of existence

Let \(p=118819\); the factorization \(p-1=2\cdot 3^2\cdot7\cdot23\cdot41\) is immediate. Repeated squaring gives \(2^{p-1}\equiv1\pmod p\) and, for \(r=2,3,7,23,41\) in that order, the residues
\[
            2^{(p-1)/r}\pmod p:\quad 118818,\ 74336,\ 65997,\ 111539,\ 88139.
\]
Each residue minus one has greatest common divisor one with \(p\). Therefore for any prime divisor \(\ell\) of \(p\), \(2\) has order \(p-1\) modulo \(\ell\), so \(\ell-1\ge p-1\) and \(p\) is prime. Alternatively test trial divisors through \(344\).

For the four terms \(x\), repeated squaring gives the following residues:
\[
\begin{array}{r|r|r|l}
x & d & x^d\bmod p & x^{d/r}\bmod p\text{ for prime }r\mid d\\\hline
17314 & 41&1&17314\\
55926 & 7&1&55926\\
94538 & 9&1&74336\\
14331 & 46&1&118818,\ 58329
\end{array}
\]
Thus each order is \(d\). The common difference and order product certify the assertion since the unit group is cyclic. No term is zero or one.

## 2. Finite minimality replay

The [standalone exhaustive replay](cameron-preece-prime-four-ap-replay.js) also proves that this is the smallest prime admitting any \(k>3\), and the displayed progression and its reverse are the only ones at this prime. A cyclic group's nontrivial internal direct factors have pairwise coprime orders. Consequently for each prime \(p\) the exponents are exactly a partition of its complete prime powers in \(p-1\) into \(k\) nonempty sets, multiplying inside each set. Each unordered partition is generated once by introducing its blocks in order of their first prime power. Here \(k\le6\), since the product of the seven smallest primes is \(510510>118818\). For a partition, choose the two numerically smallest orders and list their generators via a checked primitive root. Their elements and their two ordered positions determine the whole progression; test the remaining terms against the remaining exact orders. There is no ambient enumeration of arbitrary pairs of field elements.

The replay tests \(11934,931,14\) partitions for \(k=4,5,6\) respectively, and \(1934712,89840,1080\) generator-and-position pairs. The only successes are the two orientations above. Integer products are less than \(p^2<2^{53}\), so the bounded JavaScript arithmetic is exact. An independent BigInt replay of the displayed witness rechecked congruences and primality.

## 3. Exact prior scope

[Cameron–Preece arXiv:1111.3507v1, §7, p.25](https://arxiv.org/pdf/1111.3507v1#page=25) reports a strong negative search for primes below \(10000\), a composite strong example \(104\), and the distinct weak prime example \(3613\) having a generator \(1\). The author's problem list records the negative search through \(20000\). None answers the prime nonidentity question positively. Searches using the exact problem title, the “strong 4AP” terminology, the witness prime and its entries, and direct code queries in the Cinna Davis public corpus did not locate a prior strong prime example. This is a targeted priority check, not an exhaustive historical claim.

## Reviewed companion from the December campaign

# F06: PASS, support only to F07 Pinned source number-theory/cameron-preece-prime-four-ap-replay.js, exact replay f07-replay/check.js, check.log, exit 0. Exhaustive all nonempty prime-power partitions into 4,5,6 blocks, choose generators of two smallest-order blocks, both ordered positions determine AP; unique orientations at 118819. No separate result. See [cameron-preece-prime-four-ap-replay](cameron-preece-prime-four-ap-replay.js).

# The optimal exponent in the Bukh–Zhou IID permutation problem

**Research draft.** For a probability law on permutations of \(n\) letters, draw two independent permutations \(\sigma,\tau\) from that law. Write \(F(n)\) for the infimum of \(\mathbb E\,\operatorname{LCS}(\sigma,\tau)\) over the choice of law.

**Theorem.** There is an absolute constant \(C\) such that \(n^{1/3}\le F(n)\le Cn^{1/3}\) for all \(n\). The upper bound can be realized by an explicitly sampled law with the stronger guarantee
\[
 \sup_{\sigma\ {\rm in\ the\ support}}\mathbb E_{\tau}
                \operatorname{LCS}(\sigma,\tau)\le Cn^{1/3}.
\]
This matches the lower bound of [Houdré and Xu (2018)](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v25i2p50) in order, and disproves [Bukh–Zhou, Conjecture 9 (2013)](https://arxiv.org/pdf/1307.0088v1#page=4). The leading constant is not claimed.

### The random orders

Take an odd prime \(p\) and use the alphabet \(\mathbb F_p^3\). For \(i\in\mathbb F_p\) put \(A_i=i^2x+iy+z\) and \(B_i=2ix+y\), as in [Bukh and Zhou's finite-field construction, §7](https://arxiv.org/pdf/1307.0088#page=13). The map \((x,y,z)\mapsto(A_i,B_i,x)\) is a bijection. A draw independently chooses a uniform \(i\), a uniform order \(\pi\) on the \(p\) primary values, and a uniform order \(\xi\) on the \(p\) values of \(x\). It orders the letters lexicographically by
\[
   \left(\operatorname{rank}_{\pi}(A_i),\ [B_i],\
           \operatorname{rank}_{\xi}(x)\right),
\]
where \([B_i]\) is the standard integer representative. The same chosen \(\xi\) is reused in every block of fixed \((A_i,B_i)\) of that draw. The primary order \(\pi\) is independent of \(\xi\).

### Distinct indices

Fix any two outcomes with indices \(i\ne j\). Along a common subsequence both integer ranks of the primary values are nondecreasing. Their sum increases whenever the pair changes, so at most \(2p-1\) pairs of primary values occur. Within one such pair, \(A_i=a,A_j=b\),
\[
 B_i+B_j=2(a-b)/(i-j)\quad\text{in }\mathbb F_p.
\]
There are at most two integer values of \([B_i]+[B_j]\). Each occurs on at most one letter of the subsequence in the cell: \([B_i]\) and \([B_j]\) are both nondecreasing there, and \(B_i\) determines the letter given \(A_i,A_j\). For that last fact, solve \((i+j)x+y=(a-b)/(i-j)\) and \(2ix+y=B_i\) for \(x,y\), then recover \(z\). Thus the length is at most \(2(2p-1)<4p\), regardless of the two random orders.

### Equal indices

If the indices coincide, the coordinate grids \((A_i,B_i,x)\) are identical. In every primary block the relative order of secondary values is fixed and common. Each of its \(p\) secondary blocks has the same within-block order of \(x\) in each draw. Therefore, for the two pairs of sampled orders \((\pi,\xi)\) and \((\pi',\xi')\), the common subsequence length is exactly
\[
 p\,\operatorname{LCS}(\pi,\pi')\,\operatorname{LCS}(\xi,\xi').
\]
Indeed, the used primary values form a common subsequence of the primary orders, and each used primary block contributes at most \(p\,\operatorname{LCS}(\xi,\xi')\). Conversely choose an optimal primary subsequence, and in every one of its secondary blocks choose the same optimal subsequence of \(x\)-values.

Even conditioning on the entire first draw, the second orders \(\pi',\xi'\) are independent and uniform given equality of index. For a fixed permutation and a uniform independent permutation on \(p\) elements, the probability of a common subsequence of length at least \(r\) is at most \(\binom p r/r!\le(e^2p/r^2)^r\). Summing this bound for \(r\ge6\sqrt p\) after bounding the other terms by one gives mean at most \(7\sqrt p\). Hence the conditional equal-index mean is at most \(49p^2\). The chance of equal index is \(1/p\), so the total mean, still conditioning on the first draw, is at most \(53p\).

To cover arbitrary \(n\ge2\), Bertrand's postulate supplies an odd prime with \(n\le p^3\le C'n\). Restrict the orders to any fixed \(n\)-letter subset and relabel. Restriction cannot increase LCS. The conditional bound on each unrestricted outcome holds also when conditioning on its restriction, by averaging. Sampling three independent uniform choices and sorting is an explicit procedure. The case \(n=1\) is immediate.

### The lower bound

For any three specified permutations, attach to each letter three integers: for each pair of permutations, the longest common subsequence length ending at that letter. Two different letters occur in the same relative order in at least two of the three permutations. In the corresponding pair, appending the later letter to a subsequence ending at the earlier strictly increases that integer. The triples are consequently distinct, giving \(n\le L_{12}L_{13}L_{23}\). Applying AM–GM and averaging over three IID draws gives \(F(n)\ge n^{1/3}\), the known lower bound. \(\square\)

The essential change from the earlier [fixed-primary construction](PROOF.md) is to randomize the order of the primary values as well as a shared order of the innermost values. Each randomization removes a square-root factor when the two indices coincide. The distinct-index argument does not depend on the ordering of the primary values. The previous recursive bound in [REFINEMENT.md](REFINEMENT.md) is not needed for this proof.


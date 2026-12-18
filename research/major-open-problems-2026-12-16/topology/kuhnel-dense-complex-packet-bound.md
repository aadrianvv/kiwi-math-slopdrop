# A middle-Betti obstruction for every dense simplicial complex

Companion to the asymptotic mod-two Kühnel theorem. Write \(r=k+1\), \(k\ge1\), and let \(\beta=\dim H_k(M;\mathbb F_2)\) for a closed PL \(2k\)-manifold \(M\).

**Packet theorem.** Partition some of the vertices of an arbitrary \(k\)-complex \(K\) into \(r\) groups, and then into disjoint four-element packets inside each group. A packet box chooses one packet from each group; call it complete if all \(4^r\) transversal \(k\)-simplices are in \(K\). If \(K\) admits a \(\mathbb Z_2\)-embedding in \(M\), the number \(L\) of complete packet boxes satisfies
\[
 L\le 2^k\beta. \tag{1}
\]
In particular, for every \(\delta>0\) and fixed \(k\), if \(K\) on \(n\) vertices has at least \(\delta\binom n{k+1}\) top faces, then any such \(M\) has \(\beta\ge c_{k,\delta}n^{k+1}\) for all sufficiently large \(n\).

More generally, for a general-position map \(f:K\to M\), let \(D(f)\) count **unordered vertex-disjoint pairs of \(k\)-simplices with odd intersection parity**. Then \(L\le 2^k\beta+D(f)\). Under the same fixed density condition, there are constants \(b_{k,\delta},c'_{k,\delta}>0\) such that, for all sufficiently large \(n\),
\[
 \beta\le b_{k,\delta}n^{k+1}\quad\Longrightarrow\quad
 D(f)\ge c'_{k,\delta}\frac{n^{2k+2}}{\beta+1}. \tag{2}
\]
These are not general sparse face-number bounds or sharp constants.

**Prior scope.** The local parity obstruction on the join of triples is [Dzhenzher–Skopenkov, arXiv:2208.04188v8, Lemma 1.8 and Remark 2.2(b)](https://arxiv.org/pdf/2208.04188v8#page=6), also used in [Skopenkov–Styrt, arXiv:2305.06339v4, Theorem 1.5](https://arxiv.org/pdf/2305.06339v4#page=5). [Adiprasito, arXiv:1812.10454, §1.4](https://arxiv.org/abs/1812.10454) contains an ordinary simplicial-embedding face-number claim with a different coefficient regime, and [Hubard–Ndiaye–Solé-Pi, arXiv:2610.21017, §1.2](https://arxiv.org/abs/2610.21017) treat higher-dimensional crossing numbers in \(\mathbb R^{2k}\) or \(S^{2k}\). See Dzhenzher–Skopenkov §6 for their specific objections to extending Adiprasito's approach in the proposed generality and their explicit distinction from \(\mathbb Z_2\)-embeddings. Even the Euclidean odd-pair density exponent also follows by counting copies of the join of triples and using its local parity obstruction. The distinct scope here is the packet estimate for **arbitrary incomplete complexes** under the modulo-two hypothesis, and the tradeoff between odd pairs and \(\beta\) on manifolds; no Euclidean crossing exponent novelty is claimed.

## 1. Local disjointness identity and the rank bound

Label every packet \((a,b,c,d)\); write \(xy=e_x+e_y\) in its even-parity vertex space, and put \(u=ab\), \(v=ac\). Inside this packet the following identity holds in the tensor square over \(\mathbb F_2\):
\[
 u\otimes v+v\otimes u=(ab)\otimes(cd)+(ac)\otimes(bd)+(bc)\otimes(ad). \tag{3}
\]
Indeed expand both sides in the basis \(ad,bd,cd\). Every pair on the right has disjoint supports.

Let \(B\) be the symmetric middle-dimensional intersection form evaluated on images of \(k\)-cycles of \(K\) under the map (so every such Gram matrix or rectangular restriction has rank at most \(\beta\)). A tensor of \(r\) pairs in a complete box is the corresponding octahedral cycle. All pair substitutions in (3) within that box are still cycles of \(K\). Their sums as chains are exactly the tensor sums; in particular bilinearity permits (3) in evaluating \(B\) between any two complete boxes. If a pair of octahedral cycles is vertex-disjoint, its value is zero under the \(\mathbb Z_2\) hypothesis.

Work over \(F=\mathbb F_2(t_{ji})\), one indeterminate per packet \(i\) in each nonzero group \(j=1,\ldots,k\). For each complete box, form row and column cycles by assigning \(u\) to the row and \(v\) to the column in group zero, and in each other group assigning \(u,t_{ji}v\) to the two sides in either order. For one fixed choice of which side takes \(u\) in each of the \(k\) groups, this defines an \(L\times L\) evaluation matrix between the complete boxes, of rank at most \(\beta\) over \(F\); the row cycle is determined only by its own box and the common choice, and likewise for the column. Sum these \(2^k\) matrices to get \(Z\), so \(\operatorname{rank}_F Z\le2^k\beta\).

The entry of \(Z\) is a product of group-level pairings, understood as a tensor sum fed to the linear evaluation by \(B\). In group zero there is the single pairing \(u_i\otimes v_{i'}\). In a nonzero group the paired tensor is
\[
 u_i\otimes(t_{j,i'}v_{i'})+(t_{j,i}v_i)\otimes u_{i'}.
\]
If \(i\ne i'\) both pairs have disjoint supports. If \(i=i'\), apply (3) after taking out \(t_{ji}\), again giving a sum of disjoint pair products. Thus:
* If the row and column boxes differ in group zero, their group-zero pairs are disjoint too. Expansion gives zero by disjointness in every group, so \(Z\) is block diagonal by group-zero packet.
* Within a block, add the transpose. Symmetry of \(B\) interchanges the row and column cycles, leaving the nonzero-group paired tensors unchanged after reversing the common choices. In group zero the difference (sum in characteristic two) replaces \(u\otimes v\) by \(u\otimes v+v\otimes u\) in the same packet. Apply (3) there as well. The whole expansion vanishes, so each block is symmetric.

At the diagonal of a box using packets \((i_0,\ldots,i_k)\), every term has scalar \(\prod_{j=1}^k t_{j,i_j}\). The remaining \(2^k\)-term sum is 1 by the local parity obstruction on the join of the triples \((a,b,c)\) inside that box, after orienting each unordered pair by its group-zero \(u\)-side. Within a block the distinct boxes give distinct squarefree monomials, hence independent over \(F^2=\mathbb F_2(t_{ji}^2)\). Clearing denominators and sorting terms by exponent parity proves this independence. Since each block \(S\) is symmetric in characteristic two, a kernel vector \(x\) satisfies \(0=x^TSx=\sum_i S_{ii}x_i^2\), forcing \(x=0\). Thus \(Z\) has rank \(L\), giving (1).

For a general-position \(f\), among the offending disjoint pairs enumerate those whose two top faces both lie in the initial selected boxes. For each such pair earmark one of its two containing boxes, or its sole containing box if both faces are in that box. Each top face occurs in at most one packet box, so deleting all earmarked boxes deletes at least one face of every listed conflict. In particular an odd pair of disjoint faces in the remaining union, whether in one box or two, would have been listed and cannot have survived. At most \(D(f)\) boxes were deleted. The restriction of \(f\) to the union of the remaining boxes is a \(\mathbb Z_2\)-embedding, so (1) gives \(L\le2^k\beta+D(f)\).

## 2. Density supplies many complete boxes

Select \(r\) labeled parts of equal size \(q=\lfloor n/r\rfloor\) at random, ignoring spare vertices. Each unordered top face is transversal with probability \(r!q^r/(n)_r=q^r/\binom nr\). Hence there is a partition whose \(r\)-partite tuple density is at least \(\delta\). Write \(h\) for its \(0,1\) face indicator on the product of these parts.

Choose four labels independently with replacement from each part. The probability all \(4^r\) transversals are present is at least \((\mathbb E h)^{4^r}\). For the induction, condition on the four choices in each part except the first. Integrating the four copies of the first coordinate gives the fourth power of the expectation over one first-coordinate label of the product over all the remaining choices. Jensen first gives the fourth power of the unconditional expectation of that product. Apply the \(r-1\) part inequality conditioning on the first label, then Jensen again. The base \(r=1\) is equality. The probability any part has a repeated label is at most \(6r/q\), so for large \(q\) the probability of a complete box with **uniform distinct** labels in each part is at least \(\delta^{4^r}/2\).

Now choose independent random packet partitions in the \(r\) parts (uniform permutations, grouped into blocks of four, with at most three spare labels per part). Each fixed tuple of blocks has exactly the uniform distinct-label law just used. The expected number of complete boxes is at least \((\delta^{4^r}/2)\lfloor q/4\rfloor^r\), so some partition achieves that many. This proves the density conclusion from (1), and from the general-map version gives, for fixed \(\delta\) and all large \(n\), \(2^k\beta+D(f)\ge c n^r\) with \(c>0\) depending only on \(k,\delta\).

For (2), restrict to a uniformly random \(m\)-vertex subset, \(m\ge2r\). Its expected top-face density is at least \(\delta\); as the density is at most 1, it is at least \(\delta/2\) with probability at least \(\delta/2\). On these samples apply the preceding inequality at density \(\delta/2\) and size \(m\) for \(m\) larger than a fixed threshold. Each original offending pair has exactly \(2r\) distinct vertices and survives with probability \((m)_{2r}/(n)_{2r}\le(m/n)^{2r}\). Taking expectations yields
\[
 2^k\beta+(m/n)^{2r}D(f)\ge c_0m^r
\]
for a fixed positive \(c_0=c_0(k,\delta)\). Take \(m=\lceil A(\beta+1)^{1/r}\rceil\) where \(A\) ensures the threshold and \(c_0 m^r\ge2^{k+1}\beta\). If \(\beta\le b_{k,\delta}n^r\) with sufficiently small \(b_{k,\delta}\), this choice has \(m\le n\) for all large \(n\). Rearrangement using \(m^r\le (A+1)^r(\beta+1)\) proves (2).

# Counterexamples to the Freyer–Henk lattice-dilation conjecture

17 December 2026. Write \(G(K)=|K\cap\mathbb Z^n|\) for an origin-symmetric convex body \(K\subset\mathbb R^n\).

**Result.** The bound \(G(mK)\le(2m-1)^nG(K)\), suggested for every origin-symmetric convex body by Freyer–Henk, is false for every pair of integers \(n\ge2,m\ge2\), even among bodies containing just the origin as a lattice point. In the first failing case \(n=m=2\), the correct sharp constant is 13, not 9.

## Counterexamples throughout the proposed range

For \(a\ge0\) let
\[
H_a=\{(x,y):\max(|2x+y|,|x+2y|,|x-y|)\le a\}.
\]
The integral coordinates \(s=2x+y,\ t=x+2y\) have inverse \(x=(2s-t)/3,\ y=(2t-s)/3\); their image lattice is exactly \(s+t\equiv0\bmod3\). The three integers \(s,-t,t-s\) sum to zero and are congruent to each other modulo 3. The lattice-point set of \(H_a\) is therefore invariant, in these coordinates, under permuting these three entries and changing all their signs.

Let \(a=3b+r\) be a nonnegative integer, \(0\le r<3\). Apart from the zero triple, triples with one entry zero lie on six symmetric rays, each with \(b\) points. For triples with no zero entry the six sign sectors are equinumerous. The sector with \(s>t>0\) has \(s\le a\) and \(t\equiv-s\bmod3\). At \(s=3j+1,3j+2,3j+3\) the respective counts for \(t\) are \(j,j+1,j\). Summing all full blocks and the last partial block gives
\[
G(H_a)=
\begin{cases}
a^2+a+1,& a\equiv0,2\bmod3,\\
a^2+a-1,& a\equiv1\bmod3.
\end{cases}
\]
In particular \(G(H_1)=1\). For each \(m\ge2\), put \(K_m=H_{2-1/(2m)}\). Since its defining linear forms are integer on the lattice, \(G(K_m)=G(H_1)=1\) and \(G(mK_m)=G(H_{2m-1})>(2m-1)^2\).

In dimension \(n>2\), use \(K_m\times[-1+1/(2m),\,1-1/(2m)]^{n-2}\). Both lattice counts multiply: the extra factor is 1 at scale one and \((2m-1)^{n-2}\) at scale \(m\). All these bodies are compact, full-dimensional and centrally symmetric. The defining inequalities are away from lattice thresholds both before and after dilation, so sufficiently close symmetric smooth strictly convex approximations preserve both counts. For a direct smooth planar example at \(m=2\), the ellipse \(x^2+xy+y^2\le81/100\) contains just the origin, while its double contains the origin and six points each of quadratic value 1 and 3, giving 13.

## Sharp planar doubling constant

Put \(N=G(K)\), always a positive odd integer by central symmetry. If \(N=1\), distinct points of \(2K\cap\mathbb Z^2\) cannot be congruent modulo \(4\mathbb Z^2\), because their difference divided by 4 is an integral point of \(K=(2K-2K)/4\). Three nonzero residue classes of the form \(2z\bmod4\) are impossible, too: any even integral vector in \(2K\) halves to an integral point of \(K\). Consequently \(G(2K)\le16-3=13\). If instead \(N\ge3\), the Freyer–Henk bound (3.3) gives \(G(2K)\le8(N+1)\le(32/3)N<13N\). The construction at \(m=2\) attains 13, proving the sharp claim over all origin-symmetric planar convex bodies.

## Exact prior and limits

The target is literally the sentence immediately after Lemma 5.1, [Freyer–Henk, *Bounds on the Lattice Point Enumerator via Slices and Projections*, DCG 67 (2022), printed p. 915](https://link.springer.com/content/pdf/10.1007/s00454-021-00310-7.pdf#page=21), also present in [arXiv:2004.14097, Section 5](https://arxiv.org/pdf/2004.14097#page=19). The paper proves the bound for unconditional convex bodies and asks whether the same constant works for arbitrary symmetric convex bodies, without a lattice-vertex or nonempty-interior-lattice restriction. The examples also have the unique interior lattice point 0. The distinct translation problem in the remark after (3.3) explicitly assumes lattice polytopes; no claim is made about that problem, the discrete Meyer conjecture, the original unconditional theorem, or the sharp constant for other pairs \((n,m)\). Targeted queries of the published title, exact conjectured constant, possible errata, and hexagonal/triangular lattice counterexamples did not locate a prior refutation. The shell counts themselves are elementary; this is a priority screen, not a certification.

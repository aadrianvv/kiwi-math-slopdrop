# Penultimate rays and the full-loss Higgs cut

## 1. The signed ray formula

Put A(N)=omega(N^+), the top coefficient of the rank-preserving free extension of N. [Fink–Shaw–Speyer, corrected Theorem 3.8 and Lemma 4.1](https://arxiv.org/html/2411.19521v2#S4) at degree r−1 give the signed Bergman ray weights
`a(F)=A(M|F)·(-1)^(c(M/F)−1) omega(M/F)`
for nonempty proper flats F. Indeed the first (ordinary) local Chern factor in Lemma 4.1 is the free-extension omega. For a direct check, projection off the free point from Berg(N^+) pushes forward with degree one onto Berg(N): on a general full flag of N, the minimum old weight block has rank one, forcing the free coordinate to equal that minimum by the circuit conditions. Any weight on Berg(N^+) has free coordinate at least the minimum old weight (every old basis meets that minimum block); if it is larger, it replaces one minimum-weight element in a maximizing old basis. In either case removing the first quotient root of the free extension just removes one copy of the minimum from its complementary weights, leaving exactly the quotient roots of N. The projection formula gives the ordinary factor `∫_{Berg(N)} c_{rank(N)−1}(Q_N)=omega(N^+)`. This works for disconnected loopless N as well, and for a singleton by direct evaluation.

Choose an arbitrary generic weight vector and let I be its maximizing basis. The other factor of Theorem 3.8 is c_1(S_M^*), represented by the convex maximum basis-weight function h. The lattice primitive ray direction is 1_F. Along the translated ray the total slope jump of h is
`w(F)=r_M(F)−|I∩F| ≥ 0`:
the slope at its origin is |I∩F|, and the final slope is rank(F). Consequently g_(r−1)=∑_F w(F)a(F). Equivalently this identity follows from the divisor formula on a balanced one-dimensional fan translated to generic position.

## 2. The full-loss cut

Fix such H, write N=M|H, B=E−H, and let Q=M/B on H. Q is a quotient of N. Set `δ=r_N(H)−r_Q(H)=r_M(H)+r_M(B)−r>0` by connectedness. For any flat F whose contraction splits H−F from B,
`r_N(F)−r_Q(F)=δ.`

Choose one new element p such that in a rank-preserving extension S of N it is spanned precisely by the subsets X of full rank loss `r_N(X)−r_Q(X)=δ`. This is a valid loopless extension: the penultimate [Higgs lift](https://arxiv.org/pdf/1807.01375#page=5) `Q'=min(r_N,r_Q+δ−1)` is an elementary quotient of N, and realizes S/p=Q'. The empty set does not span p and the whole ground does, so p is neither loop nor coloop. The extension S is a specialization of the free extension N^+.

We use the zero-interface form of the [single-element specialization subdivision](specialization.md). In particular, if G is a proper flat of N spanning p in S, a loopless face matroid R of N/G obtained by a flag of flats all above G gives an interior zero-interface cell
`S|(G+p) ⊕ R`
provided the marked factor is connected and every nonempty union W of components of R satisfies `r_N(W)>r_R(W)`. This test is with rank in N, not rank in N/G. The degree-r(N) term of every interior cell is a nonnegative product of top coefficients, or zero. Hence the sum of those top coefficients over any distinct chosen cells is bounded by A(N). The interior test also follows directly: a subset not a union of cell components has strict rank inequality at the relative interior; a union avoiding the marked factor is covered by the stated condition; for a union containing the marked factor, the free p raises the ambient rank if its old portion does not span N, and otherwise any omitted loopless component makes the cell rank strictly smaller than full rank. The flag is realized by tying the cap labels, whose affine functions are x(J+p)−r_N(J); all lifted flats J containing G belong to the same spanning cut.

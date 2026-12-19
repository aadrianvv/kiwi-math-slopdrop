# The sharp second reduction number in codimension four

Let \(A=S/I\) be a standard graded Artinian Gorenstein algebra over a characteristic-zero field, with \(S\) a polynomial ring in four variables and with socle degree \(e\). Two general linear forms are denoted by \(L,M\). The second reduction number \(r_2(A)\), in the sense of [Ahn–Migliore](https://arxiv.org/abs/math/0409114) and [Migliore's survey, Definition 5.2](https://academicweb.nd.edu/~jmiglior/Hilb.pdf#page=14), is the last nonzero degree of \(A/(L,M)\).

**Theorem.** One has
\[
                        r_2(A)\le\lfloor e/2\rfloor,                    \tag{1}
\]
and the bound is sharp for every \(e\ge2\) in embedding dimension four. In particular two general linear forms jointly detect all elements of every degree \(j<e/2\): \(a\in A_j,\ La=Ma=0\) implies \(a=0\).

This strengthens the presentation of [Kiwi R402](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/main/results/algebra-and-coding/r402-codimension-four-unimodality/PROOF.md) by isolating what its moving-binary-form argument implies even without a putative dip. The generic binary restriction itself is classical, and [Migliore–Nagel–Zanello, §§3–4](https://arxiv.org/abs/math/0703901) use its high entries under their small-initial-degree hypotheses. No direct earlier general bound (1) was located in that literature or in the cited reduction-number sources. The conclusion does not claim that a single linear form gives weak Lefschetz.

## 1. The main R402 argument without a dip

We use the R402 binary-jet and fixed-surface estimates, indicating why their hypotheses and the final bound hold here. Ranks are unchanged on extending characteristic-zero scalars, as there. Suppose the generic binary quotient has a nonzero entry in degree \(k>e/2\); necessarily \(k\le e\). Set \(j=e-k\), so \(j<k\). Select a nonzero binary dual form \(G_U\) of degree \(k\) rationally on the generic two-plane \(U\) in the four-dimensional variable-dual space, and let \(E\subset A_k^*\simeq A_j\) be the span, exactly as in R402 §1. Each selected vector is annihilated by both linear forms whose common kernel is \(U\). For two general planes these pairs of forms together span \(S_1\); the product of the selected vectors is therefore in the socle, but its degree \(2j\) is below \(e\). Hence \(E^2=0\), by density for the rational family.

Let \(J\subset S\) be the preimage of \(\operatorname{ann}_A E\), and \(h_l'=\dim(S/J)_l\). Then \(h_k'=\dim E\) by the perfect pairing and
\[
                       \dim E+h_j'\le \dim A_j\le\binom{j+3}3.
\]
The normalized Hilbert function \(h_l'/\binom{l+3}3\) is nonincreasing (the monomial deletion argument of R402 §1). Since \(j<k\), this implies \(\dim E<\frac12\binom{k+3}3\), the strict bound (2) of R402. In that proof the minimal dip was used only to *produce* the nonzero binary family; we started directly with that family.

Let \(b\ge1\) be the first apolar degree of its generic binary form. R402 §§2–4 now apply unchanged: their transverse and mixed jet constraints depend only on \(k,b\), the four-dimensional ambient space and this strict dimension bound. Their (5) forces \(b<(k+2)/4\); their mixed-jet bound (10) excludes every support-root component dominating the ambient projective space. Thus all support roots are on fixed surfaces, with a product polynomial \(P\in J_b\) incorporating their multiplicities. Write
\[
                      N(l)=\dim (S/(P))_l,
            \qquad B=\binom{b+1}3 .
\]
R402 §5, specifically its two-cut lifting estimate (11), applies since it uses only the fixed-surface binary support data. It gives
\[
  \dim E\ge N(k)-B,\qquad
  \dim\operatorname{im}\bigl(E\longrightarrow (A/PA)_j\bigr)\le B.         \tag{2}
\]
For the latter statement use \(E\subset J/I\) in degree \(j\).

The kernel of the map in (2) belongs to \((0:_A P)\cap PA\) in degree \(j\). Put \(l=j-b\). If \(l<0\) or \(P\in I\) there is no kernel. Otherwise multiplication by \(P\) identifies \((S/(I:P))_l\) with \((PA)_j\). Write \(a'_s,a''_s\) for the Hilbert functions of \(S/(I:P)\) and \(S/(I:P^2)\), with zero function if the latter is the zero ring. An element represented this way is also killed by \(P\) precisely if it is in the kernel of the quotient onto \((S/(I:P^2))_l\); thus the claimed kernel has dimension at most \(a'_l-a''_l\). The nonzero second polar is Gorenstein of socle degree \(e-2b\), and \(2l\le e-2b\). By the unimodality already proved in R402, \(a''_l\ge a''_{l-b}\), using zero in negative degree. Hence the kernel dimension is at most
\[
        a'_l-a''_{l-b}
            =\dim\big((S/(I:P))/P(S/(I:P))\big)_l
            \le N(l).
\]
The identity subtracts the rank of multiplication by \(P\) from degree \(l-b\), whose image is the \(l-b\) piece of the second polar. Combining with (2) and \(l\le k-b-1\) yields
\[
                         N(k)-N(k-b-1)\le 2\binom{b+1}3 .
\]
This is impossible. Indeed \(b<(k+2)/4\), so the left side is the sum of the \(b+1\) successive differences \(b(s-(b-3)/2)\) for \(k-b\le s\le k\); it equals \(b(b+1)(k-b+3/2)\), strictly larger than \(2\binom{b+1}3\). This handles the even case and the odd central degree \(k=(e+1)/2\) with the same bound. It proves (1); joint detection is its perfect-pairing dual.

For sharpness let \(m=\lfloor e/2\rfloor\), choose \(\binom{m+3}3\) generic linear forms \(T_i\) in the dual variables, and put \(F=\sum_i T_i^e\). Evaluations on these points in degree \(m\) are independent, since the degree-\(m\) Veronese spans its ambient space. The \(T_i^{e-m}\) are independent as well, by differentiating \(e-2m\) times in a direction nonzero on each \(T_i\) and using independence of their degree-\(m\) powers. Thus the degree-\(m\) annihilator of \(F\) is zero, and so is the lower-degree annihilator. The binary quotient is full in degree \(m\), giving equality in (1).

## 2. Bound on where Stanley–Iarrobino can first fail

Let \(h_i=\dim A_i\), \(c_i=\dim(A/LA)_i\), \(f_i=\dim(A/(L,M))_i\), and \(d_i=h_i-h_{i-1}\), with \(h_{-1}=0\). By Gorenstein duality the kernel dimension of \(L:A_{i-1}\to A_i\) is \(c_{e-i+1}\). Hence \(d_i=c_i-c_{e-i+1}\). By (1), multiplication by \(M\) on \(A/LA\) is surjective in every target degree above \(e/2\); in particular the tail of \(c_i\) is nonincreasing there. Taking differences gives, for \(1\le i\le\lfloor e/2\rfloor\),
\[
                d_i-d_{i-1}
           =(c_i-c_{i-1})-(c_{e-i+1}-c_{e-i+2})\le f_i .
\]
Here \(c_i-c_{i-1}\le f_i\) by the one-form exact sequence. Consequently the nonnegative \(d_i\)'s (R402) are nonincreasing past \(r_2(A)\) on the first half, and any first failure of Macaulay growth for the \(d_i\)'s must occur at or before that cutoff. In particular if \(r_2(A)\le\operatorname{indeg} I\), the Hilbert function is SI: before the initial relation the differences are those of a polynomial ring in three variables, the first affected difference is at most that extremal value, and all later differences on the first half are nonincreasing. This is a sufficient certificate, not a proof of the unrestricted codimension-four SI conjecture.

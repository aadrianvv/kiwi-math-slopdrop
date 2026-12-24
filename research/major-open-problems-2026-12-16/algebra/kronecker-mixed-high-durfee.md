# Mixed alternating-group sector: signed support at high Durfee size

Let \(D=D'\vdash n\), \(n\ge3\), \(d=\mathrm{Durfee}(D)\), \(h=h(D)\) its partition of distinct odd principal hook lengths, and \(\varepsilon=(-1)^{(n-d)/2}\). Write \(g_\lambda=g(D,D,\lambda)\), and \(s_\lambda,a_\lambda\) for the symmetric/exterior multiplicities. All representations are over \(\mathbb C\).

**Signed transfer.** Put \(t_\lambda=\varepsilon\chi^\lambda(h)\). At least one of the orientations \(\lambda,\lambda'\) has both sign multiplicities at least
\[
                        \frac{g_\lambda-|t_\lambda|}{4}.
\]
For \(\lambda=\lambda'\), each sign multiplicity is at least \((g_\lambda-t_\lambda)/4\). In particular when \(\mathrm{Durfee}(\lambda)>d\), \(t_\lambda=0\): ordinary occurrence gives both signs on every self-conjugate such target, and on at least one orientation of every other such target. One gets \(g_\lambda/4\) as the corresponding lower bound. Combining with the ordinary small-\(\Gamma\) theorem is thus a signed result for all self-conjugate high-Durfee labels, including targets with both long arms. No full deterministic signed theorem is claimed.

## 1. Two sectors and exact character imbalance

On \(V=S^D\), choose the sign intertwiner \(J\) normalized to \(J^2=1\); its two eigenspaces are the two \(A_n\)-irreps in the restriction. Their character difference \(\Delta(g)=\operatorname{Tr}(Jg)\) vanishes outside the two split \(A_n\) classes of type \(h\) (and on odd permutations, which exchange the eigenspaces). On those two classes its values are \(\pm\sqrt{\varepsilon z_h}\), where \(z_h=\prod_i h_i\), the \(S_n\)-centralizer order. See [Pak–Panova, arXiv:1410.7087 §3](https://arxiv.org/html/1410.7087#S3), and [Bessenrodt–Bowman §6](https://arxiv.org/html/2202.03066#S6).

Decompose \(V\otimes V=P\oplus M\) by the \(+1,-1\) eigenspaces of \(J\otimes J\). Thus \(P\) uses equal \(A_n\)-lanes and \(M\) mixed lanes. Both are \(S_n\)-modules stable under flip \(F\). Their virtual character difference is \(\Delta(g)^2\); averaging over the \(S_n\)-class \(h\) gives the multiplicity difference \(t_\lambda\). This exact scalar accounting is closely related to equations (3.1)–(3.3) of Pak–Panova; in particular \(g_\lambda\ge|t_\lambda|\) is their classical bound, not a novelty here. The multiplicities of \(\lambda\) in \(P,M\) are respectively \((g_\lambda+t_\lambda)/2,(g_\lambda-t_\lambda)/2\).

The one-sided twist \(J\otimes1\) preserves the two sectors, twists labels by sign, commutes with \(F\) on \(P\) and anticommutes on \(M\), since \(F(J\otimes1)=(1\otimes J)F\). Hence \(P^\pm\) has identical multiplicities on \(\lambda,\lambda'\); \(M^+\) on either label equals \(M^-\) on its transpose. Choose the orientation that puts a majority sign of \(M\) opposite a majority sign of \(P\). The two signs then have counts at least half the respective sector sizes, yielding the bound. If the label is self-conjugate, the two \(M\)-sign contributions are equal, yielding the sharper signed lower bound. Finally a rim strip cannot remove two diagonal boxes: if the first removed is \((a,a)\) and another is \((b,b)\), \(b>a\), the remaining partition has row \(a\) shorter than \(a\), so the removed skew diagram contains the \(2\times2\) at rows and columns \(a,a+1\). Hence fewer than the target's Durfee number of rim strips cannot empty the diagram; this proves the claimed MN vanishing.

**Exact limitation.** Even \(t_\lambda=0\) does not give both orientations. From [Bessenrodt–Bowman Theorem 4.1](https://arxiv.org/html/2202.03066#S4.SS1), for self-conjugate hook \(D=(k+1,1^k)\), \(k\ge3\), the nonexceptional \(\lambda=(2k-2,3)\) has \((s_\lambda,a_\lambda)=(2,0)\), while \(\lambda'=(2^3,1^{2k-5})\) has \((1,1)\). Here \(h=(2k+1)\), the target is nonhook, and both target Durfee sizes exceed that of \(D\). The hook source does not satisfy the small-\(\Gamma\) hypothesis; this is a falsifier of the scalar upgrade, not of that conjecture.

**High-Durfee fixture outside previous scope.** Take \(D\) the \(3\times3\) block dilation of \(\rho_k\), \(k\to\infty\) through multiples of eight. Then \(n=9k(k+1)/2\equiv0\pmod4\), \(\Gamma(D)=9k\), and \(d=3k/2\sim\sqrt{n/2}\). Choose even \(r\sim(4/5)\sqrt n\) and \(u=(n-r^2)/4>0\). The target \(((r+u)^2,r^{r-2},2^u)\) is self-conjugate, with Durfee \(r>d\), both sides linear in \(n\), no singleton columns, and \(\Theta(n)\) boxes outside the square of side \(n^{.51}\). The mixed-sector transfer and [small-$\Gamma$ ordinary universality](kronecker-random-universal.md) supply both signs. The deterministic low-Durfee, singleton-rich, balanced exterior-area, short-side and caret-specific inputs do not cover this sequence.

## 2. Individual signed parities for self-conjugate inputs and output

Suppose also \(\lambda=\lambda'\). Work on the invariant space \(U=(V_D\otimes V_D\otimes V_\lambda)^{S_n}\), where flip swaps the two \(D\)-factors and has eigenspace dimensions \(s_\lambda,a_\lambda\) by self-duality. Let \(A=J_1J_2\), \(B=J_2J_3\), \(C=AB=J_1J_3\) denote the paired intertwiners preserving invariants. They commute, \(F\) commutes with \(A\), and interchanges \(B,C\). On the \(+1\) sector of \(A\), denoted \(P_\lambda\), \(B=C\) commutes with \(F\). On the other sector the two flip dimensions equal \((g_\lambda-t_\lambda)/4\), an integer.

If \(\lambda\ne D\), \(\operatorname{Tr}_U B=\operatorname{Tr}_U C=0\): the character average contains a product \(\Delta_D(g)\Delta_\lambda(g)\) supported on disjoint split types. Also \(\operatorname{Tr}_U FB=\operatorname{Tr}_U FC=0\). Indeed, inserting the invariant projector, the tensor-flip trace identity gives the integrand \(\Delta_D(g^2)\Delta_\lambda(g)\); squaring an element of odd-cycle type preserves its \(S_n\)-type, again disjoint. Thus on \(P_\lambda\) both \(\operatorname{Tr}B\) and \(\operatorname{Tr}(FB)\) vanish (average the corresponding \(U\) traces for \(B,C\) and \(FB,FC\)). Within each flip sign of \(P_\lambda\), the \(B\)-lanes therefore have equal dimension. Consequently
\[
 s_\lambda\equiv a_\lambda\equiv
       \frac{g_\lambda-\varepsilon\chi^\lambda(h)}{4}\pmod 2
 \qquad(\lambda=\lambda'\ne D).
\]
Equivalently the difference is even and satisfies \(s_\lambda-a_\lambda\equiv(g_\lambda+t_\lambda)/2\pmod4\): the mixed signs cancel in the difference, and the two equal-lane flip multiplicities are even, so their difference is congruent to their sum modulo four. This does not assert a multiple of four just from \(t_\lambda=0\).

For completeness if \(\lambda=D\), \(\operatorname{Tr}_U B=\operatorname{Tr}_U C=1\), by the classical \(\chi^D(h)=\varepsilon\). In the flip-twisted averages, squaring on each of the two split classes of type \(h\) preserves or exchanges the classes according to
\[
 q=(-1)^{\sum_{j}(h_j^2-1)/8}.
\]
Indeed an \(h_j\)-cycle can be identified with translation by one on residues modulo \(h_j\); multiplication by two is a conjugator to its square. Its sign is obtained by pairing opposite nonzero residues, with parity equal to the number of \(1\le i\le (h_j-1)/2\) for which \(2i>(h_j-1)/2\), namely \((h_j^2-1)/8\bmod2\). The product across the cycles determines the class. Thus the flip-twisted traces are both \(\varepsilon q\), because the integrand \(\Delta_D(g^2)\Delta_D(g)\) is \(q\varepsilon z_h\) on the split type. The difference of the \(B\)-lane dimensions within the two flip signs of \(P_D\) is \((1\pm\varepsilon q)/2\). Since \(t_D=1\), this gives
\[
 s_D\equiv (g_D-1)/4+(1+\varepsilon q)/2,\qquad
 a_D\equiv (g_D-1)/4+(1-\varepsilon q)/2 \pmod2 .
\]
This supplements the old unsplit \(g_D\equiv1\bmod4\) of [Bessenrodt–Behns Corollary 3.2](https://www.iazd.uni-hannover.de/fileadmin/iazd/Bessenrodt/Publikationen/durfee.pdf#page=5).

## 3. Pairwise-distinct self-conjugate products

For \(k\ge2\) pairwise distinct self-conjugate labels \(D_1,\ldots,D_k\), the invariant multiplicity
\[
 \dim \Bigl(\bigotimes_i S^{D_i}\Bigr)^{S_n}
                    \quad\text{is divisible by }2^{k-1}.
\]
Indeed the even subsets \(I\) of \([k]\) form an elementary abelian group of order \(2^{k-1}\), acting on the invariants by \(\prod_{i\in I}J_i\). For nonempty even \(I\) the invariant trace averages a product containing \(\prod_{i\in I}\Delta_i(g)\), identically zero by disjoint split hook types. Thus this action is a multiple of the regular representation, even when the total multiplicity is zero. For repeated labels choose aligned normalized intertwiners on equivariantly identified copies of each irreducible. With that convention the same Fourier calculation is exact: the trace on a nonempty even \(I\) is zero unless every selected type equals a common \(\theta\); in that case it is
\[
 \varepsilon_\theta^{|I|/2} z_{h(\theta)}^{\,|I|/2-1}
       \prod_{i\notin I}\chi^{D_i}(h(\theta)).
\]
In particular ordinary triples of three distinct self-conjugate labels have multiplicity divisible by four.

An independent [exact small character replay](kronecker-mixed-high-durfee-replay.py) used beta-set Murnaghan–Nakayama (replace \(x\) by unused \(x-r\ge0\), sign by the number of intervening beta numbers), class sizes \(n!/z_\nu\), and square cycle types (split each even cycle into two half-length cycles). For \(2\le n\le18\), it verified 41 diagonal split parities, 98 off-diagonal split parities, 1,689 higher-Durfee orientation comparisons, and the pairwise distinct divisibilities on 49, 37, 16, 3 tuples for \(k=2,3,4,5\), respectively. These are diagnostic only. Targeted primary searches found the old scalar lane character computation and diagonal mod-four result; the simultaneous twisted flip inequalities, general pairwise-distinct divisibility, and individual modulo-two formulas were not located as stated. Keep priority provisional.
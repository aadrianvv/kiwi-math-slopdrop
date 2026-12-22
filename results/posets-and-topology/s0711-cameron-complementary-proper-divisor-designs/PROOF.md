# Cameron's proper-divisor complementary design problem

Research draft, 18 December 2026. Proof checked independently internally; not externally refereed.

**Theorem.** For every integer $m>3$ there is a simple $2$-$(2m,m,\lambda)$ design, $\lambda>0$, closed under taking block complements, whose number of blocks properly divides $\binom{2m}{m}$.

This answers [Cameron's Problem 79](https://cameroncounts.github.io/web/QM/oldprob.html), which permits any $t>1$ and mentions a conditional answer from the Hadamard conjecture. We take $t=2$. The full argument combines the established two-way halving theorem, known small Hadamard matrices, and an explicit dense-design existence estimate for the remaining infinite family. The general theorem of [Kuperberg–Lovett–Peled, arXiv:1302.4295, Theorem 1.4](https://arxiv.org/pdf/1302.4295#page=6) already suffices for all sufficiently large needed parameters, with an unspecified absolute threshold in its statement. Section 3 supplies an elementary quantitative special case from first principles, with threshold $257$ covering all remaining parameters beyond the five named Hadamard orders. Targeted searches for the literal original question and the reduction did not locate an all-$m$ resolution; this is not a claim of a new general probabilistic design theorem.

## 1. Reduction and arithmetic

Write $h=m-1$ and $v=2h+1$. If a simple $2$-$(v,h,\ell)$ design has $b$ blocks on $V$, add a point $\infty$ and, for every block $B$, use the two blocks $B\cup\{\infty\}$ and $V\setminus B$. These $2b$ blocks are distinct, of size $m$, and closed under complements. The old design has replication $r=bh/v$ and pair count $\ell=b(h-1)/(2v)$. A pair containing $\infty$ is in $r$ blocks. An old pair is in $\ell+(b-2r+\ell)=r$ blocks. The total $\binom{2m}{m}=2\binom vh$, so proper divisibility for $b$ passes to the new design.

Let $C_h=\binom{2h}{h}/(h+1)$ be the Catalan number. The size, replication, and pair count of the complete $h$-subsets of $V$ are
\[
 N=vC_h,\qquad r_*=h C_h,\qquad \ell_*=(h-1)C_h/2.
\tag{1}
\]
Write $s_2(n)$ for the number of ones in the binary expansion of $n$; by $v_2(n!)=n-s_2(n)$ and $s_2(h+1)=s_2(h)+1-v_2(h+1)$,
\[
 v_2(C_h)=s_2(m)-1. \tag{2}
\]
If $m$ is not a power of two and is not an odd integer with exactly two ones in binary, all three numbers in (1) are even: $v_2(C_h)\ge1$, and either $h-1=m-2$ is even, or $v_2(C_h)\ge2$. Use the exact [Ajoodani–Namini 1998 theorem](https://doi.org/10.1016/S0012-365X(97)00024-1) ([author's thesis, Theorem 3.2.1](https://thesis.caltech.edu/13585/1/ajoodani-namini-s-1998.pdf#page=46)): the complete $h$-subsets can be partitioned into two simple 2-designs whenever $N,r_*,\ell_*$ are all even. Use either half. This covers the stated orders, with block count exactly half of the total.

If $m$ is a power of two, take a Sylvester Hadamard matrix of order $2m$, normalized to have first row all $+1$. Take the two sign supports of each other row. Orthogonality to the first row gives size $m$ and pairwise orthogonality rules out equal supports up to sign. For any two distinct columns, the inner product of their restrictions to the nonfirst rows is $-1$. Hence exactly $m-1$ of those rows have equal signs at the two columns, and exactly one block of their two sign supports contains the pair. Thus this is a $2$-design with $2(2m-1)$ blocks, and $\binom{2m}{m}/[2(2m-1)]=C_h>1$.

The only remaining case is $m=2^a+1$, $a\ge2$, so $h=2^a$. The number $C_h/2$ is an odd integer and exceeds one ($C_4=14$, and Catalan numbers are increasing thereafter). Choose an odd prime $s$ dividing it. Since $s$ divides $\binom{2h}{h}$, we have $s\le2h<v$. Consequently
\[
 p=1/s\in[1/v,1/2],\qquad pN,\quad pr_*,\quad p\ell_*\in\mathbb Z_{>0}.
\tag{3}
\]
When $h\ge128$, §3 realizes the specified simple design of size $pN$, which properly divides $N$. Section 2 handles $h=4,8,16,32,64$.

## 2. The five small exceptional orders

For odd $m\ge5$, a Hadamard matrix of order $4m$ gives the required design as follows. Normalize its first row to be $+1$ and let $S$ be the $2m$ positive positions of a second row $r_0$. For each remaining row $r$, take the two sign supports restricted to $S$. Each support has size $m$: $r$ is orthogonal both to the first row and to $r_0$. The restrictions are distinct up to sign. Indeed if two rows agreed up to sign on $S$, negate one if needed. Orthogonality of the rows would then force the rows to be negatives on $S^c$, making them $r$ and $r r_0$ coordinatewise. The first row, $r_0$, $r$ and $r r_0$ span the four cell indicators of the two signs of $r_0,r$; the four cells all have size $m$. Any further row orthogonal to these four would have sign sum zero in each odd-size cell, impossible.

For two distinct columns in $S$, deleting the first two rows leaves inner product $-2$, so exactly $2m-2$ remaining rows agree in sign in that pair of columns. Each such row contributes one block containing the pair. The design has $4(2m-1)$ distinct blocks, and the ratio $\binom{2m}{m}/[4(2m-1)]=C_h/2$ is an integer greater than one in the five cases considered. Use Paley I at orders $20,68,132$ (primes $19,67,131$), Paley II at order $36$ (prime $17$), and Goethals–Seidel at order $260$. For the last, [Seberry's published base-sequence table](https://documents.uow.edu.au/~jennie/SEQUENCES/baseseq.html) gives the length $33,33,32,32$ input (first row group indexed $32$). The adjacent reproducible integer check constructs all five matrices and checks every row pair, the block distinctness, all target pair multiplicities, and exact proper divisibility. This uses old matrices, not new Hadamard constructions.

## 3. Explicit central-block dense design lemma

**Lemma.** Let $v=2h+1\ge257$, $N=\binom vh$, and $p\in[1/v,1/2]$ with $b=pN$, $r=p\binom{v-1}{h-1}$ and $\ell=p\binom{v-2}{h-2}$ all integral. There is a simple $2$-$(v,h,\ell)$ design.

### 3.1. Exact peaks and their control

Index coordinates by the $\binom v2=D$ pairs of points. For each $h$-set $A$ write $\varphi(A)_{ij}=\mathbf1_{\{i,j\}\subset A}$. For $\theta\in(\mathbb R/\mathbb Z)^D$ put $F_\theta(A)=\langle\theta,\varphi(A)\rangle$ (modulo one) and use $\|\cdot\|_{\mathbb R/\mathbb Z}$ for distance to the nearest integer. Let
\[
 \varepsilon^2=N^{-1}\sum_A\|F_\theta(A)\|_{\mathbb R/\mathbb Z}^2.
\tag{4}
\]
We claim there is an exact peak $\theta^*$, with $F_{\theta^*}(A)=0$ modulo one for every $A$, at coordinatewise circular sup distance at most $400\varepsilon$ from $\theta$.

For four distinct points $i,j,a,b$, adjoin each of $ij,ab,ia,jb$ to the same uniformly random $(h-2)$-set disjoint from the four. Each resulting set is uniform conditional on its two inclusions and two exclusions, an event of probability
\[
 \frac{h(h-1)(h+1)h}{v(v-1)(v-2)(v-3)}
 =\frac{h(h+1)}{4(4h^2-1)}\ge\frac1{16}.
\]
The corresponding alternating phase sum is the fixed rectangle $\theta_{ij}+\theta_{ab}-\theta_{ia}-\theta_{jb}$. Its circular norm is at most $16\varepsilon$, from the triangle inequality and the conditional mean bound of $4\varepsilon$ for each norm in (4).

Fix anchors $1,2,3$. In the circle group solve $a_1+a_2=\theta_{12}$ and $a_1-a_2=\theta_{31}-\theta_{32}$ (doubling is onto). For $i\ge3$ let $a_i=\theta_{i1}-a_1$. The rectangle on $1,2,3,i$ ensures $\|\theta_{i2}-a_i-a_2\|\le16\varepsilon$ (zero for $i=3$). A second rectangle on $i,j,1,2$ for distinct $i,j\ge3$ then gives
\[
 \|\theta_{ij}-a_i-a_j\|\le32\varepsilon\qquad(i\ne j),
\tag{5}
\]
including anchor edges.

For distinct $i,j$ now adjoin either $i$ or $j$ to a uniform $(h-1)$-set $T$ avoiding both. Each conditional event has probability $h(v-h)/(v(v-1))\ge1/4$. The average circular norm of the phase difference is at most $4\varepsilon$. This difference is $\sum_{k\in T}(\theta_{ik}-\theta_{jk})$, so (5) gives
\[
 \|(h-1)(a_i-a_j)\|\le(64(h-1)+4)\varepsilon.
\]
Take $j=1$ and change each $a_i$ by at most $68\varepsilon$ to $a_i'=a_1+z_i/(h-1)$ with integers $z_i$ ($z_1=0$). The sum $a_i'+a_j'$ is within circular distance $168\varepsilon$ of each $\theta_{ij}$. For every $h$-set $A$ the new phase is $(h-1)\sum_{i\in A}a_i'=h(h-1)a_1$ modulo one, independent of $A$. At least one $A$ in (4) has phase norm at most $\varepsilon$. Writing $d_0=\binom h2$, it follows that $\|h(h-1)a_1\|\le(168d_0+1)\varepsilon$. Add the same real number to every $a_i'$, of magnitude at most $(168d_0+1)\varepsilon/[h(h-1)]$, to make this common phase exactly integral. The final pair sums define $\theta^*$ and are within $168\varepsilon+(168+1/d_0)\varepsilon\le337\varepsilon$. This proves the claim.

The same argument at $\varepsilon=0$ shows that every exact peak has the form
\[
 \theta^*_{ij}=2a+(z_i+z_j)/(h-1)\pmod1,\qquad h(h-1)a\in\mathbb Z,\quad z_i\in\mathbb Z.
\tag{6}
\]
These forms indeed are peaks. In particular pairing an exact peak with the desired mean vector $\mu=\ell\mathbf1$ gives
\[
 \langle\theta^*,\mu\rangle=\ell v(v-1)a+\ell\frac{v-1}{h-1}\sum_i z_i
 =b\,h(h-1)a+r\sum_i z_i\in\mathbb Z\pmod1.
\tag{7}
\]
The two identities follow by counting point and pair incidences in the complete family and multiplying by $p$. Thus all peaks have phase one for the *centered* Fourier integral, not just the uncentered characteristic function.

### 3.2. A positive integral with explicit threshold

Independently keep each $h$-set with probability $p$, with indicator $B_A$. Set $X=\sum_A B_A\varphi(A)$, so $\mathbb E X=\mu$ is integral. Let $Q=pN\ge1$ and
\[
 \Psi(\theta)=\mathbb E\exp(2\pi i\langle\theta,X-\mu\rangle),\qquad
 \rho=\frac{1}{16d_0 Q^{1/3}},\qquad \rho_0=\frac{1}{16d_0\sqrt Q}.
\tag{8}
\]
Fourier inversion on the torus gives $\mathbb P(X=\mu)=\int \operatorname{Re}\Psi(\theta)\,d\theta$. By (7) the integrand is invariant under translation by exact peaks.

If $\theta$ is within sup distance $\rho$ of a peak, translate to that peak and use ordinary representatives in $[-\rho,\rho]^D$. Each factor of $\Psi$ is $\mathbb E e^{it_A(B_A-p)}$ with $|t_A|\le2\pi d_0\rho\le1$. Its real part is at least $1-p t_A^2/2\ge1/2$, and its imaginary part has modulus at most $p|t_A|^3/6$. These follow from $\cos x\ge1-x^2/2$, $|\sin x-x|\le|x|^3/6$, and the centered Bernoulli moments $\mathbb E|B_A-p|^2,\mathbb E|B_A-p|^3\le p$. Each factor has argument of modulus at most $p|t_A|^3/3$. Their total is bounded by $Q(2\pi d_0\rho)^3/3=(\pi/8)^3/3<1/24$, hence $\operatorname{Re}\Psi\ge0$ throughout the union of peak cubes. In the cube of radius $\rho_0$ around zero, the sum of $p t_A^2$ is at most $(\pi/8)^2<1/4$. The product of factor magnitudes is at least $\prod_A(1-p t_A^2)\ge1-\sum_A p t_A^2>3/4$, so here $\operatorname{Re}\Psi\ge1/2$.

For any $\theta$ outside all the radius-$\rho$ peak cubes, (4) and the claim give $\varepsilon>\rho/400$. The standard one-factor estimate
\[
 |1-p+p e^{2\pi i x}|\le
 \exp\big(-8p(1-p)\|x\|_{\mathbb R/\mathbb Z}^2\big)
\]
follows by squaring and using $\sin^2(\pi x)\ge4\|x\|^2$. It bounds the modulus of the entire integrand outside the cubes by $\exp(-E)$, where
\[
 E=\frac{Q^{1/3}}{10{,}240{,}000 d_0^2}
 \ \ge\ \frac{2^{v/3}}{2^{18}v^{14/3}}\ >\ v^3
 \qquad(v\ge257).
\tag{9}
\]
Indeed $N\ge2^v/(v+1)$ by central maximality, $Q\ge N/v$, and $d_0\le v^2/8$. For the last strict inequality it suffices to check $2^{v/3}>2^{18}v^{23/3}$. At $257$ use $257<2^{17/2}$, giving $18+(23/3)(17/2)<257/3$, and the logarithm of $2^{v/3}/v^{23/3}$ increases for $v\ge257$.

The certified positive inner contribution is $(2\rho_0)^D/2$. Its negative logarithm is $\log2+D\log(8d_0\sqrt Q)<v^3$: use $8d_0\le v^2$, $Q\le2^v$, $2\log v\le(v/2)\log2$ for $v\ge16$, and $D=\binom v2$. Accordingly it exceeds $\exp(-v^3)$ whereas the entire off-cube integral has absolute value less than $\exp(-v^3)$ by (9), since torus measure is one. The probability is positive. No multiplicities are possible in the independent subset construction, and $X=\ell\mathbf1$ gives the required pair counts and block size count $b$. This proves the lemma and the theorem.

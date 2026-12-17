# Exact scalar classification of functions preserving nonnegative matrices of order three

17 December 2026. Research draft, independently proof-checked. Here \(f(A)\) is the ordinary matrix function, **not** entrywise application. All input matrices are real and entrywise nonnegative, without a symmetry, irreducibility, diagonalizability or stochasticity restriction.

## 1. The result and the earlier question

Let \(\mathcal F_n\) consist of entire functions such that \(f(A)\) is entrywise nonnegative for every nonnegative \(n\)-by-\(n\) matrix. This note gives a matrix-free scalar test for \(\mathcal F_3\), hence also for the polynomial cone \(\mathcal P_3\). A second equivalent test uses just four explicit sparse nonnegative families, with at most four free real parameters per family. For rational \(f\) in the polynomial sense (all coefficients rational), the scalar test is a finite real-algebraic decision condition in only four outer scalar variables, regardless of degree. No dimension-four or general classification is claimed.

The polynomial question is attributed to [Loewy and London, *A note on an inverse problem for nonnegative matrices*, 6(1), 83–90 (publisher's year 1978)](https://doi.org/10.1080/03081087808817226) by [Clark–Paparella, §1](https://arxiv.org/pdf/2109.13365#page=1), which reproduces the exact formulation in every order. [Bharali–Holtz](https://arxiv.org/pdf/math/0511325) study the entire class, give the exact order-two result (§7.2, Theorem 13), and characterize triangular, block-triangular and circulant subclasses in general order. [Loewy](https://arxiv.org/pdf/2202.00110) proves strict nesting of polynomial cones, not an order-three classification. [Brannan–Clark–Kepler, §1](https://arxiv.org/pdf/2402.04508#page=2) recalls the order-two classification and supplies coefficient and geometry information in higher order, not the test below.

[Hwang–Kim, §3](https://arxiv.org/pdf/1610.00545#page=4) already solve the different problem of prescribing the spectrum and all three diagonal entries, and use a transposed upper-Hessenberg construction having two unit off-diagonals. That construction places all two-cycle weight on the two indices complementary to the largest diagonal; it need not preserve the complementary quadratic for a specified index, or even preserve the targeted index's diagonal entry of \(A^2\). Here it is exactly preservation of that quadratic, followed by its constrained optimization, that gives a test of the sign of **every** entry of \(f(A)\). [Laffey–Šmigoc](https://doi.org/10.1016/j.laa.2007.06.029) study related principal-submatrix spectral replacement questions. No exact overlap with the entire or polynomial order-three classification was located in bounded literature searches or direct searches of the public Kiwi and Cinna Davis repository default branches and the [itsdavis.com catalogue](https://itsdavis.com/solved-conjectures/). This is not certification of independent priority.

## 2. Four-variable scalar statement

First require that \(f\) is real on the real axis. This condition is automatic for preservers: \(f(t)\) is real for all \(t\ge0\) by applying the definition to \(tI\), and one applies the holomorphic identity theorem to \(\overline{f(\bar z)}=f(z)\).

For each \(T\ge0\), \(S,D\in\mathbb R\) and \(a\in[0,T]\) write
\[
 P(x)=x^3-Tx^2+Sx-D,\qquad s=T-a,\qquad L=S-as .
\]
Let \(r(x)=r_0+r_1x+r_2x^2\) be the degree-at-most-two Hermite remainder of \(f\) at the three roots of \(P\), counting multiplicity. If \(f\) is a polynomial, this is ordinary division by \(P\). Roots of multiplicity \(m\) require agreement up to derivative order \(m-1\), not merely equality of values. The confluent interpolation problem has a unique solution because a homogeneous solution would be divisible by the monic degree-three polynomial \(P\). Existence follows by rank–nullity, and the coefficients are real by conjugation uniqueness. The entire quotient \((f-r)/P\) has removable singularities at the roots and, by the entire functional calculus and Cayley–Hamilton, \(f(A)=r(A)\) for every matrix with characteristic polynomial \(P\).

Ignore a tuple if the following compact subset of the real line is empty:
\[
 \mathcal Y(P,a)=
 \left\{ y\in[L,s^2/4] :
 D-ay + (y-L)\frac{s+\sqrt{s^2-4\max(y,0)}}2 \ \ge 0\right\}.
\]
Otherwise set \(y_*=\min\mathcal Y(P,a)\). The exact test is the three scalar inequalities, for **every** nonignored tuple:
\[
 \boxed{\quad r_2\ge0,\qquad
 r_1+s r_2\ge0,\qquad
 r_0+a r_1+r_2(a^2+y_*-L)\ge0.\quad} \tag{1}
\]
No nonnegative matrix feasibility oracle is needed. Here is an optional explicit way to obtain \(y_*\):
- In the interval \([L,0]\), when \(L\le0\), feasibility is just \(D-sL+(s-a)y\ge0\). Intersect this closed linear half-interval with \([L,0]\) and use its left endpoint if nonempty.
- Otherwise put \(y_0=\max(L,0)\). If \(y_0>s^2/4\), there is no feasible \(y\). If not, maximize \(v\) over
  \[
  \frac{s}{2}\le v\le \frac{s+\sqrt{s^2-4y_0}}2,\qquad P(v)\le0.
  \]
  Set \(y_*=v(s-v)\) at that maximum or ignore the tuple if the interval condition has no point. To find the maximum one only tests the right endpoint and the real roots of the cubic in the interval. Indeed whenever \(y\ge0\), setting \(v=(s+\sqrt{s^2-4y})/2\) gives
  \[
  D-ay+v(y-L)=D-Sv+Tv^2-v^3=-P(v),
  \]
  and \(y=v(s-v)\) is decreasing on this interval (except the harmless zero derivative at the left endpoint).

Thus the inputs are only a cubic and a number \(a\). In particular, for any rational-coefficient polynomial the \(r_i\) are explicit polynomials in \(T,S,D\) obtained by the recurrence \(x^3=Tx^2-Sx+D\). Root tests here are scalar; semialgebraicity follows also by giving the unique nonnegative square root its ordinary quadratic equation and expressing minimum as the left feasible endpoint. The description is uniform in the degree, not a separately computed projection formula for each degree. Positivity of a Hermitian matrix and Hadamard power preservers are unrelated to this statement.

## 3. Exact principal-complement feasibility lemma

Let \(P\) be as above, \(0\le a\le T\), \(q(x)=x^2-sx+y\), \(h=y-L\), \(k=D-ay\). The tuple \(P,a,q\) occurs as a characteristic polynomial, a distinguished diagonal entry, and the characteristic polynomial of its complementary principal submatrix of a nonnegative \(3\)-by-\(3\) matrix **if and only if** \(y\in\mathcal Y(P,a)\).

For necessity put the distinguished index first and write
\[
 A=\begin{pmatrix}a&u_1&u_2\\
 v_1&b&z\\ v_2&w&c\end{pmatrix},\qquad
 B=\begin{pmatrix}b&z\\w&c\end{pmatrix}.
\]
Every displayed entry is nonnegative. Then \(b+c=s\), \(y=bc-zw\le s^2/4\), and the Schur determinant polynomial identity is
\[
 P(x)=(x-a)q(x)-hx-k,\quad
 h=u_1v_1+u_2v_2,\quad
 k=u_1zv_2+u_2wv_1-c\,u_1v_1-b\,u_2v_2 .
\]
One can expand determinants directly, so this does not require invertibility at any particular \(x\). Matching coefficients gives exactly the prescribed \(h\) and \(k\), and \(h\ge0\). Since \(bc\ge\max(y,0)\),
\[
 \max(b,c)\le M(y):=\frac{s+\sqrt{s^2-4\max(y,0)}}2.
\]
The two nonnegative path terms in \(k\) give \(k\ge-\max(b,c)h\). Thus \(y\in\mathcal Y\).

Conversely, \(M=M(y)\) is the **attained** largest allowed diagonal. If \(y\le0\) take \(b=0,c=s,z=1,w=-y\); if \(y\ge0\) take \(b=s-M,c=M,z=1,w=0\). These prescriptions agree at \(y=0\). Equivalently \(b=s-M,c=M,z=1,w=bM-y\), all nonnegative for feasible \(y\). Set
\[
 H=\begin{pmatrix}
 a&1&0\\
 h&s-M&1\\
 k+Mh&(s-M)M-y&M
 \end{pmatrix}. \tag{2}
\]
It is nonnegative, and the same determinant identity gives exactly \(P,a,q\). The feasibility argument works also when \(s=0\), \(h=0\), \(k+Mh=0\), \(q\) has a repeated root or \(P\) has a repeated root: in particular the allowed \(2\)-by-\(2\) block can always have its upper off-diagonal equal to \(1\), even with both reverse product and diagonal zero. The construction is not a claim of nonnegative similarity to the original \(A\).

## 4. Necessity, sufficiency and sparse test matrices

The set \(\mathcal Y\) is closed in the finite interval \([L,s^2/4]\) (the formula for \(M\) is continuous at \(0\)), so when nonempty \(y_*\) exists. Use \(y=y_*\) in (2). The three entries of the polynomial in \(H\) that matter are
\[
 [r(H)]_{13}=r_2,\qquad
 [r(H)]_{23}=r_1+sr_2,\qquad
 [r(H)]_{11}=r_0+ar_1+r_2(a^2+y_*-L).
\]
The first equality is the reason no simple-spectrum, irreducibility, or interpolation-lower-coefficient sign hypothesis is needed: the test matrix has the exact path \(1\to2\to3\) of weight \(1\) and no direct \(1\to3\) step, even at reducible spectra. This proves necessity of (1).

For sufficiency take an arbitrary nonnegative \(A\) with polynomial \(P\). To check its \(i\)-th diagonal, choose \(a=A_{ii}\) and its actual complementary quadratic, which is feasible by §3. Then
\[
 [r(A)]_{ii}=r_0+ar_1+r_2(a^2+y-L)\ge r_0+ar_1+r_2(a^2+y_*-L)\ge0.
\]
For \(i\ne j\), choose \(a=A_{\ell\ell}\) at their remaining third index; by §3 this \(a\) is not ignored. We have
\[
 [r(A)]_{ij}=(r_1+r_2(T-a))A_{ij}+r_2 A_{i\ell}A_{\ell j}\ge0.
\]
Every entry is therefore nonnegative.

At \(y_*\), either \(h=0\) or \(k+Mh=0\). Otherwise both defining inequalities would remain strict under a small decrease in \(y\), since \(y_*>L\) when \(h>0\), a contradiction. Also \((s-M)((s-M)M-y)=0\) by the two cases for \(y\). Thus it is equivalently enough to test only matrices
\[
 \boxed{\quad
 \begin{pmatrix}a&1&0\\h&b&1\\g&w&c\end{pmatrix},
 \qquad a,b,c,h,g,w\ge0,\quad b\le c,\quad hg=bw=0 .
 \quad} \tag{3}
\]
The alternatives \(h=0\) or \(g=0\), and \(b=0\) or \(w=0\), give four sparse models. Tests on them force exactly (1) by the construction and are necessary since they are themselves nonnegative. The first two families permit a three-cycle, unlike ordinary triangular tests. The last two can be reducible. No claim is made that all four are necessary as a minimal collection.

The gain over the order-three spectral-existence theorem is a universal sign reduction for arbitrary entire functions on a specified spectrum. Over that spectrum and a specified diagonal value, (2) at \(y_*\) also attains the least possible \((A^2)_{ii}\), simultaneously keeping the complementary leg needed to witness each off-diagonal coefficient. Higher order requires more than one principal-complement spectral moment and is not addressed here.

# The critical tail at one quarter

Research draft. Proposed proof, pending independent review. This note completes the decay-scale analysis of the [1-symmetric polar inner product](PROOF.md) at the endpoint between the [exponential](PHASE.md) and [stretched-exponential](SQRT.md) regimes. It uses the rational inequalities already checked in [PHASE.md](PHASE.md); there is no further computation.

## 1. Result

Let \(K\subset\mathbb R^n\) range over convex bodies invariant under all sign changes and permutations. For independent uniform \(X\in K,\ Y\in K^\circ\) define \(p_K(c)=\mathbb P(X\cdot Y\ge c)\) and \(q_K(c)=\mathbb P(X\cdot Y\ge c\|X\|_K\|Y\|_{K^\circ})\).

**Theorem.**
\[
        -\log\sup_K p_K(1/4)\ \asymp\
        -\log\sup_K q_K(1/4)\ \asymp\ n^{5/9}(\log n)^{2/9}.      \tag{1}
\]
The comparison constants are absolute. This is an order theorem, not an assertion of a leading multiplicative constant on the log scale.

Throughout set
\[
  \epsilon=n^{-1/9}(\log n)^{-4/9},\qquad d=\epsilon^2\log n,
  \qquad T=n d^2=\sqrt{n/\epsilon},\qquad
  k=\lceil n^{2/3}\rceil,\quad \eta=k/n .
\]
Thus \(\eta=o(\epsilon)\), \(k\gg T\) with \(k/T\to\infty\), and \(\eta\log^2 n=o(d)\). We work for sufficiently large \(n\).

## 2. Quantitative overlap

We need the following strengthened form of [PHASE.md, §2, (5)](PHASE.md). For nondecreasing, concave, piecewise linear \(a,b\) on \([0,1]\) taking endpoints to 0 and 1, set \(\Phi(a)=\int_0^1 r/a(r)\,dr,\ J=\int_0^1a'b'\). Then with an absolute constant \(\kappa>0\),
\[
       J(\Phi(a)+\Phi(b))
         \ge 3/2+\kappa\left(\min(\Phi(a),\Phi(b))-1/2\right).    \tag{2}
\]
Here are details on the uniform slack, using the notation of that proof locally only. Suppose \(\Phi(a)\le\Phi(b)\), set \(d_0=\Phi(a)-1/2\), and first take \(0<d_0\le1/4\). The argument of that proof applies also at \(\lambda=4d_0=1\). In its scalar reduction (9), the range \(P\le\lambda\) has slack at least \(\lambda/12\). In (10) up to \(P_0\), the upper estimate for \(-\log(1-u)-u\) is at most
\[
        \frac{u_0^2}{2(1-u_0)}
       =\lambda\,\frac{2\lambda}{(4+3\lambda)(4+\lambda)}
       \le (2/35)\lambda ,
\]
by monotonicity of the fraction up to 1. This leaves slack \((1/12-2/35)\lambda\). The remaining portion of (10) takes its minimum difference at an endpoint. For the other endpoint and for (11), the closed-box checks of (12) and (13) there give strict positive margins on compact sets for continuous functions. Those comparisons were obtained after multiplying the required bounds by \(t=\sqrt\lambda\le1\) and making only sufficient replacements. Hence they also leave slack at least a constant times \(\lambda\). Thus (7) there improves by subtracting \(\kappa d_0\) on the right for some fixed \(\kappa>0\). The average of these bounds improves (6) there by the same amount. The deduction of (5) then gives (2).

For \(d_0\ge1/4\) we have \(\Phi(a)+\Phi(b)\ge3/2\). If \(\Phi(b)\ge4/5\), this already has a fixed positive slack. Otherwise both profiles have \(1-\Phi\ge1/5\). Write \(a,b\) as mixtures of the ramps of [PHASE.md, §2.1](PHASE.md), with independent scalar indices \(S,R\in(0,1]\). Then
\[
         1-\Phi(a)\le 1/10+10\int_0^1(a(r)-r)\,dr
                      =1/10+5\,\mathbb E(1-S)
\]
by splitting at \(r=1/10\), and similarly for \(b\). Thus \(J-1=\mathbb E[1/\max(S,R)-1]\ge\mathbb E(1-S)\mathbb E(1-R)\ge1/2500\). This proves (2) also in this case, decreasing \(\kappa\) if necessary.

For nonnegative nondecreasing step scores \(F,G\) write \(P_F(t)=\int_t^1 F,\ r_F(t)=\int_0^t P_F(u)^{-1}du\), and similarly for \(G\). In the rest of this note suppose
\[
      \int F=\int G=m\in[m_*,1],\qquad
      I=\int F G\le1,\quad
      L_F=\eta^{-1}\int_{1-\eta}^1 F,\quad
      L_G=\eta^{-1}\int_{1-\eta}^1 G,                            \tag{3}
\]
where \(m_*>0\) is a fixed numerical constant and integrals without limits are on \((0,1)\). In particular \(I\ge m_*^2\). We claim
\[
            L_F L_G\le1/\epsilon
            \quad\Longrightarrow\quad
              \int r_F r_G\ \ge\ 3/4+c_0 d                      \tag{4}
\]
with \(c_0>0\) depending only on \(m_*\).

To see this write \(A_0(y)=P_F(1-y), B_0(y)=P_G(1-y)\), and use the integral proof of [PHASE.md, (4)](PHASE.md), which applies equally to scores with initial zero steps, since their terminal averages are positive. At rank \(y\in(0,1)\) put
\[
 a(r)=A_0(yr)/A_0(y),\quad b(r)=B_0(yr)/B_0(y),\quad
 I_y=\int_{1-y}^1 F G,\quad J=\frac{y I_y}{A_0(y)B_0(y)} .
\]
Then \(I\int r_F r_G\) is the integral over \(y\) of
\[
                       y\,(I/I_y)\, J(\Phi(a)+\Phi(b)).           \tag{5}
\]
This is at least \(3y/2\) by (2). For \(y\ge\epsilon\) we improve it by a constant times \(\epsilon^2/y\). This follows immediately if \(I_y\le I/2\) or \(J\ge2\), since \(\Phi(a)+\Phi(b)\ge1\). Otherwise \(A_0(y)B_0(y)\ge m_*^2 y/4\). Because \(y\ge\eta\), \(B_0(y)\le y L_G\) and \(A_0(y)\le y L_F\). Thus
\[
              1\ge s_A:=\frac{A_0(y)}{yL_F}
                         \ge\frac{m_*^2}{4y L_F L_G}
                         \ge\frac{m_*^2\epsilon}{4y}
\]
and similarly for \(s_B\). For \(r\ge\eta/y\), \(a(r)\le r/s_A\), so
\[
          \Phi(a)-1/2\ge
             \int_{\eta/y}^{s_A}(s_A-r)\,dr
                         \ge c_2\epsilon^2/y^2
\]
since \(\eta=o(\epsilon)\). The same holds for \(b\); applying (2) in (5) gives the improvement. Integration over \(y\ge\epsilon\) contributes at least a constant times \(\epsilon^2\log(1/\epsilon)\ge d/9\). Since \(I\le1\), this proves (4).

## 3. Uniform rank estimates at the critical scale

Use the normalization of [SQRT.md, §§3–4](SQRT.md), with \(A=\sqrt n K,\ B=nA^\circ\) and increasing nonnegative score vectors \(F\in B,\ G\in A\), identified with step functions on the equal rank intervals. Thus with \(x_i^\uparrow\) denoting the increasing coordinate magnitudes, and
\[
                   W_F=\{x:\textstyle\sum_i F_i x_i^\uparrow\le n\},
\]
we have \(A\subset W_F,\ B\subset W_G\) with
\[
        \log\frac{|W_F||W_G|}{|A||B|}=o(\sqrt n)                 \tag{6}
\]
uniformly, and \(\int FG\le1\). Balance the means by reciprocal scaling as in that proof. Then (3) holds with \(m_*=1/16\) for large \(n\). Indeed under independent uniform samples from the weighted balls, \(A\times B\) has probability \(\exp(-o(\sqrt n))\) by (6). The bounded-rank estimate [SQRT.md, (7)](SQRT.md) gives \(m f_x,m f_y\ge1/8\) throughout \([1/4,1/2]\) except with exponentially small probability, where \(f_x\) is the sorted magnitude step function of \(x\). At some such pair in \(A\times B\) we must have \(\int f_x f_y\le1\), giving the claimed bound.

For \(x\) uniform on \(W_F\) its sorted coordinates have the law
\[
           x_i^\uparrow=\frac n{\sum_{j=0}^n E_j}\,w_i,\qquad
           w_i=\sum_{j=1}^i E_j/S_j,\qquad S_j=\sum_{l=j}^n F_l, \tag{7}
\]
with independent standard exponential \(E_j\). Signs and permutation are independent uniform by symmetry. In what follows \(U_i\) denote independent standard exponentials obtained by giving the ordered sums \(\sum_{j\le i} E_j/(n-j+1)\) the same random permutation as \(x\); this is the exponential spacing law. On an event of probability at least \(1-\exp(-c_3 k)\), independent of the signs, both bounds
\[
 \begin{split}
   x_i^\uparrow&\le C_1(1+\log(n/(n-i+1))) && (i\le n-k),\\
   |x_i|&\le C_1\log n+2U_i/L_F && (1\le i\le n)
 \end{split}                                                     \tag{8}
\]
hold. Indeed \(S_j\ge m_*(n-j+1)\), so \(\mathbb E w_i\) is bounded by the first expression up to constants. For \(i\le n-k\), both the largest coefficient and the sum of squared coefficients of \(w_i\) are \(O(1/k)\). The exponential moment bound used in [SQRT.md, (7)](SQRT.md) yields \(|w_i-\mathbb E w_i|\le1\) except with probability \(\exp(-\Omega(k))\), even after a union bound. The prefactor in (7) is at most two except with probability \(\exp(-\Omega(n))\). For \(j>n-k\) use \(S_j\ge L_F(n-j+1)\) for the remaining terms. This proves (8).

Set \(v(t)=-\log(1-t)\). We also need, for **each fixed** \(\tau>0\),
\[
    \mathbb P\left(
       \int_0^{1-2\eta}v(t)|f_x(t)-r_F(t)|\,dt>\tau d\right)
                               \le \exp(-c_\tau T).              \tag{9}
\]
First replace \(f_x\) by the step function \(w\) of raw sums in (7), and call the resulting integral \(H\). On the \(i\)-th rank interval in this integral, monotone left-sum comparison gives \(|\mathbb E w_i-r_F(t)|\le C/(n-i)\), and \(\operatorname{Var}(w_i)\le C/(n-i+1)\). Thus \(\mathbb E H=O(n^{-1/2})=o(d)\) by integrability of \(v(t)/\sqrt{1-t}\). The coordinate Lipschitz constants for \(H\) in the variables \(E_j\) are bounded by
\[
      b_j=\frac{1}{m_*(n-j+1)}\int_{(j-1)/n}^1 v(t)\,dt
                       =\frac{1+\log(n/(n-j+1))}{m_* n}.
\]
Hence \(\sum b_j^2=O(1/n),\ \max b_j=O((\log n)/n)\). Reveal these exponentials one by one. Each conditional martingale difference has the form \(h(E_j)-\mathbb E h(E_j)\), with the past fixed and \(h\) Lipschitz of constant \(b_j\), so its absolute value is at most \(b_j(E_j+1)\). Since \(\mathbb E(E_j+1)^l\le e\,l!\) for integers \(l\ge2\), its conditional exponential moment at \(s\) is bounded by \(\exp(2e s^2 b_j^2)\) when \(|s| b_j\le1/2\), by expansion and centering. Iterate and use Chernoff at \(s=c_\tau' n d\) for a sufficiently small fixed \(c_\tau'>0\). This gives the bound for \(H\) at any fixed positive multiple of \(d\), since \(d\log n\to0\). Finally the prefactor in (7) differs from one by at most any fixed positive multiple of \(d\) except with probability \(\exp(-\Omega(nd^2))\), by the exponential moment estimate. Since \(r_F\le v/m_*\), adding its normalization error gives (9). All the same statements hold independently for \(y\) in \(W_G\).

## 4. Upper bound for the tail

We show that for some small fixed \(\gamma>0\), the probability under the two independent weighted balls of
\[
               x\in A,\ y\in B,\quad x\cdot y\ge (1/4-\gamma d)n \tag{10}
\]
is at most \(\exp(-c_4 T)\).

Suppose first \(L_F L_G\le1/\epsilon\). By (4), (9) and \(r_F,r_G\le v/m_*\), except with probability \(\exp(-\Omega(T))\),
\[
                    \int_0^{1-2\eta} f_x f_y\ge3/4+c_0 d/2.
\]
Indeed the lost tail of \(\int r_F r_G\) is \(O(\eta\log^2 n)=o(d)\), and the negative product error on the remaining interval is bounded by the integral of \(r_G|f_x-r_F|+r_F|f_y-r_G|\), by replacing each factor with its minimum with the corresponding \(r\). Choose \(\tau\) sufficiently small in (9).

Remove the union of the indices of the largest \(k\) magnitudes in each vector. By rearrangement their contribution is at most \(n\) times the top \(2k\)-rank integral of \(f_x f_y\). On \(A\times B\) this contribution is therefore at most \(n(1/4-c_0 d/2)\), since \(\int f_x f_y\le1\). Choose \(0<\gamma<c_0/4\). The remaining sum in (10) must be at least \(c_0 n d/4\). But off the exceptions of (8) the squared coefficients of this remaining signed sum add to at most \(C_2 n\): use Cauchy–Schwarz for the two sums of fourth powers after deleting their top \(k\) magnitudes, and integrate \((1+v)^4\). Conditional on the magnitudes the signs are independent uniform signs. Thus the required event has probability at most \(\exp(-\Omega(nd^2))\).

Suppose instead \(D=L_F L_G>1/\epsilon\). We need only bound the probability of \(x\cdot y\ge n/5\). Use (8) for both arrays, with independent exponential families \(U_i,V_i\). Split \(|x_i|\) at \(C_1\log n\) into the part up to that threshold and the excess; the latter is bounded by \(2U_i/L_F\). Split \(|y_i|\) similarly. In the four signed sums arising from the products, one must reach \(n/20\). All bounds below discard the exceptions of (8). The bounded-times-bounded sum has tail at most \(\exp(-\Omega(n/\log^4 n))\) by the sign estimate. For the mixed sums each magnitude is bounded by \(C_3\log n\) times a standard exponential. At \(s=c_5/\log^2 n\) for small fixed \(c_5>0\), their moment generating functions on the good event are bounded by
\[
       \big(\mathbb E\cosh(s C_3\log n\, U_1)\big)^n
                              \le\exp(C_4 n s^2\log^2 n)
\]
by conditioning on everything except the signs. Chernoff gives a bound \(\exp(-\Omega(n/\log^2 n))\).

For the excess-times-excess sum the magnitudes are bounded by \(4 Z_i/D\) with \(Z_i=U_i V_i\). Multiply the sum by \(D/4\); its required threshold is now \(Q=nD/80\). Since \(2\sqrt{Z_i}\le U_i+V_i\), we have \(\mathbb E[(1+Z_i^2)e^{\sqrt{Z_i}}]<\infty\). The chance that some \(Z_i>Q\) is \(O(ne^{-\sqrt Q})\). Otherwise, using \(s=1/\sqrt Q\) on the scaled sum and \(\cosh v\le1+v^2e^{|v|}\),
\[
       e^{-sQ}\big(\mathbb E[\cosh(s Z_1)\mathbf1_{Z_1\le Q}]\big)^n
                         \le\exp(-\sqrt Q+O(n/Q)).
\]
This is \(\exp(-\Omega(T))\) since \(D>1/\epsilon\). This finishes (10).

By (6) the desired ordinary tail at \(1/4-\gamma d\) obeys the same bound up to a change of constant. To cover the cone tail at \(1/4\) restrict both independent gauge radii in uniform sampling to be at least \(\sqrt{1-4\gamma d}\), at probability \((1-(1-4\gamma d)^{n/2})^2\to1\). The directions are independent of those radii, so this gives the upper bound also for \(q_K(1/4)\).

## 5. Matching lower bound

Put \(e=\lceil n\epsilon\rceil/n\), and take the step scores
\[
                  F=e^{-1}\mathbf1_{(1-e,1)},\qquad G=1 .
\]
Both have mean one, with \(\int FG=1\). Here \(r_G=v\), and \(r_F(t)=t\) for \(t\le1-e\), while \(r_F(t)=1-e+e\log(e/(1-t))\) above. Consequently
\[
           \int r_F r_G
              =3/4+e^2(5/4-\tfrac12\log e)\le3/4+2d              \tag{11}
\]
eventually. For example integrate the difference from \(t v(t)\) on the top interval by putting \(1-t=e z\); the difference in the first factor is \(e(z-1-\log z)\).

Set
\[
          a=\tfrac12\sqrt e\,\sqrt{1-48d},\qquad
          b=\frac{1}{2\sqrt e}\sqrt{1-48d}.
\]
Define good \(x\in W_F\) by
\[
       \left|\frac{x_n^\uparrow}{a\sqrt n}-1\right|\le d,\qquad
      \|f_x\mathbf1_{(0,1-1/n)}-r_F\|_2\le d,                    \tag{12}
\]
and define good \(y\in W_G\) with \(b,G\) analogously. The good sets each have relative volume at least \(\exp(-O(T))\). We verify this for the moving scores. In (7) require the final exponential \(E_n\) to lie in \([a\sqrt n/e,a\sqrt n/e+1]\) for \(x\) or \([b\sqrt n,b\sqrt n+1]\) for \(y\), each at cost \(\exp(-O(T))\). Conditionally the normalization factor differs from one by \(o(d)\) in probability, since \(T/n=d^2\) and the other sums have standard deviation \(O(\sqrt n)\). Through rank \(n-1\) the raw sums are unaffected. As in §3 their errors in mean and variance relative to the primitives are bounded respectively by \(C/(n-i)\) and \(C/(n-i+1)\) on the \(i\)-th rank interval. Therefore the expected squared \(L^2\) error through those ranks is \(O(\log n/n)\). The squared primitive tail on the last rank is \(O(\log^2 n/n)=o(d^2)\) since both primitives are bounded by \(v\). The normalized bulk error is thus \(o(d)\) in probability. The raw sum through \(n-1\) is \(O(\log n)\) in expectation, which is \(o(d\min(a,b)\sqrt n)\). The final term has coefficient \(e\) or 1 respectively, so (12) holds with conditional probability tending to one, and similarly for \(y\).

Construct \(A\) as the convex hull of the good \(x\)'s and all signed permutations of the constant vector \(G\), and set \(B=n A^\circ\). These are 1-symmetric convex bodies, since the generators are compact, invariant, and include the vertices of a cube. We have \(A\subset W_F,\ B\subset W_G\) by the score budget and the inclusion of \(G\). Every good \(y\) belongs to \(B\): the tests against the signed permutations of \(G\) are built into \(W_G\), and for the good pairs the normalized sorted product is at most
\[
            ab(1+d)^2+\int r_F r_G+2\sqrt2\,d+d^2<1
\]
by (11), (12), \(ab=(1-48d)/4\) and the \(L^2\) norms of both primitives being at most \(\sqrt2\).

Thus independent uniform sampling on \(A,B\) gives two good vectors with probability at least \(\exp(-O(T))\). Conditional on the good vectors' sorted magnitudes, the largest coordinates match indices with probability \(1/n\), and have equal sign with probability \(1/2\). They then contribute at least \(n ab(1-d)^2\ge n(1/4-14d)\). It remains to gain \(14nd\) on other coordinates.

For every good vector at least \(4n/5\) of its ordinary magnitudes lie in \([1/50,4]\) for large \(n\). Indeed on ranks \(1/20\le t\le19/20\), both primitives lie between \(t\) and \(v(t)\le\log20\), and the \(L^2\) tests leave at most \(o(n)\) exceptions to a fixed tolerance there. Thus whatever the remaining alignment, we can choose \(\lfloor n/2\rfloor\) other indices with both magnitudes in this interval. On those indices the product coefficients are in \([1/2500,16]\). The independent fair product signs have probability at least \(\exp(-O(nd^2))\) of yielding a sum at least \(14nd\): temporarily give them mean \(C_5 d\) with sufficiently large fixed \(C_5\). This is admissible eventually; the mean of the sum then exceeds \(28nd\), with variance \(O(n)\), giving tilted probability at least \(1/2\) by Chebyshev. The tilted sign law has relative entropy \(O(nd^2)\) from the fair law by the binary entropy formula. For an event with tilted probability at least \(1/2\), the binary relative entropy bound therefore gives negative log fair probability at most twice this entropy plus \(2\log 2\). The unselected sum is independently nonnegative with probability at least \(1/2\). All these bounds are uniform in the conditioned magnitudes and alignment.

Combining the costs, \(K=A/\sqrt n\) has \(p_K(1/4)\ge\exp(-O(T))\); \(q_K\ge p_K\). Together with the upper bounds this proves (1).

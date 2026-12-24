# Sharp infinitesimal Gaussian isoperimetry in a random subspace, but no finite-radius halfspace minimizer

17 December 2026. Research draft, independently proof-checked.

Fix \(n\ge2\), \(1\le k<n\), and \(0<p<1\). Use standard Gaussian \(\gamma_n\), standard one-dimensional CDF \(\Phi\), density \(\phi\), and \(I(p)=\phi(\Phi^{-1}(p))\). Let V be Haar-uniform on the Grassmannian of k-planes, write \(B_V=\{v\in V:|v|\le1\}\), and set
\[
 F_\epsilon(A)=\mathbb E_V\,\gamma_n(A+\epsilon B_V),\qquad
 H_\epsilon(p)=\inf_{\gamma_n(A)=p}F_\epsilon(A)
\]
over Borel A. Set \(R=|P_V e_n|\) and \(c_{n,k}=\mathbb E R\). Orthogonal invariance implies \(R^2\) is beta \((k/2,(n-k)/2)\): it equals in law the sum of the first k squared coordinates of a uniform sphere vector, which is the ratio of independent chi-square sums of k and \(n-k\) normals. Hence
\[
 c_{n,k}=\frac{\Gamma(n/2)\Gamma((k+1)/2)}
                  {\Gamma(k/2)\Gamma((n+1)/2)}.
\]

**Theorem.** As \(\epsilon\downarrow0\), with these three parameters fixed,
\[
 H_\epsilon(p)=p+\epsilon\,c_{n,k} I(p)+o(\epsilon).
 \tag{1}
\]
Any family \(A_\epsilon\) of mass p with \(F_\epsilon(A_\epsilon)=H_\epsilon(p)+o(\epsilon)\) approaches the family of mass-p halfspaces in Gaussian symmetric-difference distance. Despite this sharp first-order role, for **every fixed \(\epsilon>0\)** halfspaces do not minimize \(F_\epsilon\), even among closed convex sets with smooth strictly convex boundary. A nonsharp bound valid for all finite \(\epsilon\) is
\[
 F_\epsilon(A)\ \ge\ p+\frac{k}{n}(1-e^{-\sqrt{2/\pi}\,\epsilon})p(1-p). \tag{2}
\]

For a fixed proper subspace V instead of averaging, the bound p is sharp by a halfspace with normal in \(V^\perp\) (known). At \(k=n\) the classical Gaussian isoperimetric inequality and its halfspace optimizer apply. The first-order and finite-radius assertions here are separate.

## 1. Compactness and the sharp first-order lower bound

All expansion events are measurable for the integrals used here. For Borel A, the set of \((V,x)\) with \(x\in A+\epsilon B_V\) is the projection of a Borel set in the product of the Grassmannian and two Euclidean spaces, hence analytic and measurable for the completed product probability, with universally measurable sections. One may use its product-measurable representative modulo null sets when applying Fubini. For a fixed A define \(s_\epsilon(V)=\gamma_n(A+\epsilon B_V)-\gamma_n(A)\ge0\) and \(S_\epsilon=\mathbb E_V s_\epsilon(V)\).

For each \(|h|\le\epsilon\le1\) in V and each fixed ball \(B(0,L)\), a change of variables in one of the two indicators' differences yields
\[
 \int_{B(0,L)} |\mathbf1_A(x+h)-\mathbf1_A(x)|\,dx
 \le C_L\left[\gamma_n((A+h)\setminus A)+\gamma_n((A-h)\setminus A)\right]
 \le 2C_L\,s_\epsilon(V).
\]
Here Lebesgue measure is bounded by a multiple of Gaussian measure on \(B(0,L+1)\), and the translated comparison is restricted to that ball. Choose V Haar, then a uniform unit vector in V, then multiply it by independent radius on \([0,\epsilon]\) with density \(nr^{n-1}/\epsilon^n\). The unconditional direction is uniform on the full sphere by invariance, so h is uniform in the ambient \(\epsilon\)-ball. Thus the ball-averaged left side is bounded by \(2C_L S_\epsilon\).

Consider any sequence \(\epsilon_i\downarrow0\) and sets \(A_i\) with \(S_{\epsilon_i}(A_i)=O(\epsilon_i)\). Convolve \(\mathbf1_{A_i}\) with a fixed smooth probability mollifier at scale \(\epsilon_i\) supported on the \(\epsilon_i\)-ball; the density and gradient are bounded by \(C\epsilon_i^{-n}\) and \(C\epsilon_i^{-n-1}\) there. The averaged translation estimate gives local L¹ error \(O_L(S_{\epsilon_i})\) and a bounded local L¹ gradient \(O_L(S_{\epsilon_i}/\epsilon_i)\), using that the integral of the mollifier gradient is zero. The smoothed functions are bounded between zero and one. Local compactness of bounded sets in BV in L¹, on balls followed by a diagonal extraction, gives a locally BV L¹-limit. Because the original indicators have the same limit, passing to an almost-everywhere convergent subsequence shows the limit is an indicator \(\mathbf1_A\). Gaussian tails and local convergence give global convergence in \(L^1(\gamma_n)\); if all \(\gamma_n(A_i)=p\), then \(\gamma_n(A)=p\).

For a fixed V, take \(X\in C_c^\infty(\mathbb R^n;V)\) with \(|X|\le1\). For sufficiently small \(\epsilon\), \(T_\epsilon(x)=x+\epsilon X(x)\) is a smooth global diffeomorphism: invert by the contraction map \(x\mapsto y-\epsilon X(x)\), and the derivative is nonsingular. Its image of \(A_i\) is contained in \(A_i+\epsilon B_V\). Change of variables, including the Gaussian density, gives
\[
 \frac{s_{\epsilon_i}(V;A_i)}{\epsilon_i}
 \ge \int_{A_i}(\operatorname{div}X-x\cdot X)d\gamma_n-O_X(\epsilon_i).
\]
The Jacobian expansion is uniform, since X has compact support and the map is the identity outside it. Taking the limit inferior and supremum over such X gives the Gaussian projected variation
\[
 \liminf_i\frac{s_{\epsilon_i}(V;A_i)}{\epsilon_i}
 \ge P_{\gamma,V}(A)
 =\int\phi_n(x)|P_V\nu_A(x)|\,d|D\mathbf1_A|(x).
\]
The equality is the polar decomposition of the local BV derivative projected to V, weighted by the Gaussian density \(\phi_n\); exhaustion by compact supports permits infinite integral. The sign convention of the BV normal \(\nu_A\) is immaterial to its projected norm. Since each quotient is nonnegative, Fatou, then Tonelli and rotational invariance, give
\[
 \liminf_i\frac{S_{\epsilon_i}(A_i)}{\epsilon_i}
 \ge\mathbb E_V P_{\gamma,V}(A)
 =c_{n,k}P_\gamma(A)\ge c_{n,k}I(p).
\]
Use the classical Gaussian perimeter isoperimetric inequality and its equality classification for \(0<p<1\). The functions at issue are Haar measurable by the expansion observation and by the explicit projected-variation integral. For a mass-p halfspace with threshold \(a=\Phi^{-1}(p)\), the expansion is exactly \(F_\epsilon=\mathbb E_V\Phi(a+\epsilon R)=p+\epsilon c_{n,k}I(p)+O(\epsilon^2)\). Taking near-infimum sequences with errors \(o(\epsilon)\) proves (1). On any near-minimizing sequence, every subsequence admits a further \(L^1(\gamma_n)\)-convergent subsequence by the compactness just proved, and its limit must have \(P_\gamma(A)=I(p)\), hence is a halfspace up to a Gaussian-null set. This proves the stated approach to the halfspace family without asserting a rate.

## 2. A strict convex improvement at every fixed positive radius

Write \(x=(y,x_n)\) and \(U(y)=n-1-|y|^2\). For small \(t\ge0\) put
\[
 A_t=\{(y,x_n):x_n\le a_t+tU(y)\},\qquad
 \mathbb E_{Y\sim\gamma_{n-1}}\Phi(a_t+tU(Y))=p .
\]
For \(t>0\) this is the hypograph of a strictly concave quadratic with smooth boundary. The implicit threshold exists and is differentiable near zero: the left side as a function of \((a_t,t)\) is C¹ by \(\mathbb E|U|<\infty\), and its threshold derivative at \((a,0)\) is \(\phi(a)>0\). Since \(\mathbb E U(Y)=0\), \(a'_0=0\).

The expanded set has height function
\[
 b_{t,V}(y)=a_t+\max_{v\in \epsilon B_V}
        \{v_n+tU(y-v')\},
 \qquad v'=(v_1,\ldots,v_{n-1}).
\]
The maximum is attained by compactness, and the formula follows by translating hypographs. Almost surely \(0<R<1\). The unperturbed maximizer is unique, \(v_*=\epsilon P_V e_n/R\), with \(v_{*,n}=\epsilon R\), \(|v_*'|^2=\epsilon^2(1-R^2)\). For each fixed \(y,V\) the right derivative of the maximum is \(U(y-v_*')\): evaluate from below at \(v_*\) and from above at an actual maximizing \(v_t\), and any \(v_t\to v_*\) as \(t\downarrow0\) by continuity, compactness and uniqueness at zero. The height difference quotient is bounded in modulus by \(C_{n,\epsilon,p}(1+|y|^2)\), uniformly in V and small t, by bounding U over \(|v'|\le\epsilon\) and differentiability of \(a_t\). The same integrable bound allows differentiation of \(\Phi(b_{t,V}(y))\) under both axes of expectation. Thus
\[
 \left.\frac{d}{dt^+} F_\epsilon(A_t)\right|_{t=0}
 =\mathbb E_V\left[\phi(a+\epsilon R)\,
       \mathbb E_Y U(Y-v_*')\right]
 =-\epsilon^2\mathbb E_V[\phi(a+\epsilon R)(1-R^2)]<0 .
\]
So a sufficiently small positive t beats the halfspace of mass p at the chosen \(\epsilon\), in the smooth convex class. This is not a claim that a paraboloid is a global optimizer.

## 3. A finite-radius lower bound

For fixed V, Gaussian slicing in fibers \(y+V\) over \(y\in V^\perp\) and classical Gaussian isoperimetry in V show
\[
 s_\epsilon(V)\ge\mathbb E_{Y\sim\gamma_{V^\perp}}[\Phi(\Phi^{-1}(q(Y))+\epsilon)-q(Y)],\qquad
 q(y)=\gamma_V((A-y)\cap V).
\]
At \(q=0,1\) use continuous endpoint values. For \(u\in(0,1)\), the elementary Gaussian tail inequality
\(1-\Phi(z)=\phi(z)\int_0^\infty e^{-zt-t^2/2}dt\le\phi(z)\sqrt{\pi/2}\) for \(z\ge0\), and symmetry, give \(I(u)\ge c\,u(1-u)\) with \(c=\sqrt{2/\pi}\). For \(q_t=\Phi(\Phi^{-1}(q)+t)\) we get \(q'_t\ge c q(1-q_t)\); integrate to obtain \(q_\epsilon-q\ge(1-q)(1-e^{-c\epsilon q})\ge(1-e^{-c\epsilon})q(1-q)\), the last inequality by concavity in q.

Let \(f=\mathbf1_A\), and write its orthogonal Gaussian chaos decomposition \(f=p+\sum_{m\ge1}f_m\), identified at degree m with the symmetric tensors on \(\mathbb R^n\) with their chaos inner product. Conditional expectation onto \(P_W X\), for a linear subspace W, acts as \(P_W^{\otimes m}\) on degree m, as can be seen by conditioning the generating function \(\exp(\langle z,X\rangle-|z|^2/2)\) and replacing z by \(P_W z\). As \(P_W^{\otimes m}\) is an orthogonal projection bounded in positive order by \(P_W\otimes I^{\otimes (m-1)}\) on the ambient tensor space, \(\mathbb E_{W=V^\perp}\|P_W^{\otimes m}f_m\|^2\le (1-k/n)\|f_m\|^2\); we used \(\mathbb E P_W=(1-k/n)I\). Sum over degrees. Thus \(\mathbb E_V\operatorname{Var}(q)\le(1-k/n)p(1-p)\) and \(\mathbb E_V\mathbb E[q(1-q)]\ge(k/n)p(1-p)\). This completes (2).

## 4. Priority and precise scope

The random-subspace question is [dohmatob, MathOverflow 409804, December 2021, Question 2](https://mathoverflow.net/questions/409804/isoperimetric-inequality-for-epsilon-expansion-of-a-set-only-along-a-certain). Iosif Pinelis's contemporaneous answer establishes the halfspace beta formula, a fixed-polyhedral infinitesimal calculation and the fixed-V impossibility; it suggests extending the infinitesimal inequality by approximation. That fixed-set argument does not give the infimum over sets varying with radius, their compactness, or the strict failure of finite-radius halfspace minimization. Chuan Guo's 2020 Cornell thesis, [§2.4.2](https://ecommons.cornell.edu/bitstream/handle/1813/70425/Guo_cornellgrad_0058F_11933.pdf?sequence=1#page=34), studies related lower estimates for sets with a uniform rolling-ball condition and gives a halfspace projection calculation. Our first-order infimum does not assume regularity, and the strict perturbation concerns the precise \(A+\epsilon B_V\) operation of the 2021 question. No claim is made to determine the full finite-radius optimal profile. The classical Gaussian perimeter theorem/equality is e.g. [Ledoux, *Gaussian isoperimetry*](https://perso.math.univ-toulouse.fr/ledoux/files/2024/01/Gaussian-isoperimetry.pdf). Targeted later-work searches did not find the varying-set sharp statement or the finite-radius perturbation.

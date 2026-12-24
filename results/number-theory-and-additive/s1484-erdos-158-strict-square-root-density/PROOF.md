# A strict square-root-density bound from bounded two-sum multiplicity

Research draft. This is a uniform improvement of a numerical upper bound in the stronger Erdős–Turán/Sidonic question, not a proof of liminf zero and not the original additive-basis conjecture.

**Theorem.** Fix an integer \(g\geq1\). There exists a number \(\eta_g>0\), independent of \(A\), such that every \(A\subseteq\mathbb Z_{\geq0}\) with at most \(g\) unordered two-term representations of each integer (a diagonal representation counts once) satisfies
\[
  \liminf_{x\to\infty}\frac{|A\cap[0,x]|}{\sqrt{x}}
    \leq \sqrt{\frac{4(2g-1)}{\pi}}-\eta_g.
\]
We give the nonquantified strict gap. The case \(g=1\) is already much more strongly known. For \(g=2\), the displayed threshold is approximately 1.9544.

## 1. The non-strict bound and its equality budget

Put \(K=2g\). Use ordered counts \(R_A(n)\in[0,K]\), write \(F(z)=\sum_{a\in A}z^a\), and set \(z=\rho e^{2\pi i\theta}\), \(M=F(\rho^2)\), \(C=(1-\rho^2)M^2\). All angular integrals are over one unit-length torus. The coefficientwise inequality \(R_A(n)^2\le K R_A(n)\) shows \(0\le C\le K\) and, by Parseval,
\[
 \left\|F(z)^2-\frac C{1-z}\right\|_2^2
   = \sum_{n\ge0}(R_A(n)-C)^2\rho^{2n}
   \le (K-C)M^2. \tag{1}
\]
Indeed the cross term is \(-2CM^2\), and \(C^2/(1-\rho^2)=CM^2\). The first claim \(C\le K\) also follows directly by summing \(R_A(n)\rho^{2n}\le K\rho^{2n}\). For \(Q(\theta)=|F(z)^2-C/(1-z)|\), the triangle inequality gives
\[
 \|Q\|_1 \ge M-O_K(\log(2/(1-\rho))). \tag{2}
\]
Here \(\int |F(z)|^2=M\), and the elementary kernel bound uses \(|1-\rho e^{2\pi i\theta}|^2=(1-\rho)^2+4\rho\sin^2(\pi\theta)\). The coefficient centering and the \(L^1/L^2\) comparison are the elementary part of Csaba Sándor's method (below).

For a positive lower square-root density \(c\), the Laplace identity \(F(e^{-s})=s\int_0^\infty e^{-s x}A(x)\,dx\) gives \(\liminf_{s\downarrow0}\sqrt{s} F(e^{-s})\ge c\sqrt{\pi}/2\) (use any smaller eventual lower constant, then take its supremum). Thus \(M\gg(1-\rho)^{-1/2}\) with a positive implied constant. Equations (1)–(2) give \(\limsup_{\rho\uparrow1} C\le K-1\), and hence \(c\le c_*:=\sqrt{4(K-1)/\pi}\). A set with zero lower density already satisfies this. Unconditionally, the elementary counting inequality \(A(x)(A(x)+1)/2\le g(2\lfloor x\rfloor+1)\) gives \(A(x)=O_g(\sqrt{x+1})\), uniformly in \(A\).

## 2. Taking a family that approaches the upper bound

Suppose no uniform strict gap exists. For all sufficiently large integers \(j\), choose \(A_j\) with lower density at least \(c_*-\frac1{2j}\). Choose \(L_j\ge1\) such that \(A_j(x)\ge(c_*-1/j)\sqrt x\) for all \(x\ge L_j\), and take integers \(N_j\ge j^2 L_j\). Write \(F_j\) for its series and \(G_j^{\rm cum}(x)=N_j^{-1/2}A_j(N_j x)\). The lower bound holds for every \(x\ge L_j/N_j\). In particular, at each fixed \(s>0\), with \(\rho=e^{-s/(2N_j)}\), we have \(M_j=F_j(e^{-s/N_j})\gg_{K,s}\sqrt{N_j}\) uniformly as \(j\to\infty\). Equations (1)–(2) apply uniformly and give \(\limsup_j(1-e^{-s/N_j})M_j^2\le K-1\). On the other hand
\[
 \frac{F_j(e^{-s/N_j})}{\sqrt{N_j}}
   =s\int_0^\infty e^{-s x}G_j^{\rm cum}(x)\,dx
   \ \ge\ \frac{c_*\sqrt{\pi}}{2\sqrt s}-o(1).
\]
The right-hand quantity saturates the upper bound. The exponentially weighted negative part of \(G_j^{\rm cum}(x)-c_*\sqrt x\) tends to zero by the tail lower bound and \(L_j/N_j\to0\); the signed integral also tends to zero. Consequently
\[
 \int_0^\infty e^{-s x}|G_j^{\rm cum}(x)-c_*\sqrt x|\,dx\ \longrightarrow\ 0
 \qquad(s>0). \tag{3}
\]
No scale choices depending on a later \(\tau\) are needed: these limits hold along the same \(N_j\) for each fixed \(s>0\). Applying the Stieltjes/Laplace identity with a complex \(\lambda\), (3) implies
\[
  N_j^{-1/2} F_j(e^{-\lambda/N_j})
       \longrightarrow \frac{c_*\sqrt{\pi}}{2\sqrt\lambda}
       \quad\text{uniformly on compact subsets of }\Re\lambda>0, \tag{4}
\]
where the square root is positive on the positive reals. An atom at zero is included by the same identity \(e^{-\lambda a/N_j}=\lambda\int_{a/N_j}^\infty e^{-\lambda x}dx\).

## 3. Spectral rigidity and empirical convergence of difference fibres

Fix \(\tau>0\), and now use \(\rho_j=e^{-\tau/N_j}\), \(M_j=F_j(\rho_j^2)\), \(C_j=(1-\rho_j^2)M_j^2\) and \(Q_j\) as in §1. By (4), \(C_j\to K-1\) and \(M_j=O_{K,\tau}(\sqrt{N_j})\). Equations (1)–(2) imply
\[
 \int (Q_j-M_j)^2
 \le (K-C_j-1)M_j^2 + O_K(M_j\log(2/(1-\rho_j)))=o(N_j). \tag{5}
\]
Let \(G_j(\theta)=|F_j(\rho_j e^{2\pi i\theta})|^2\) and write \(-1/2\le\theta\le1/2\). The inequalities \(|G_j-Q_j|\le |C_j/(1-z)|\) and \(|1-z|^2\ge16\rho_j\theta^2\) imply, for fixed \(T>0\) and all large \(j\),
\[
 \int_{|\theta|>T/N_j}|G_j(\theta)-M_j|^2d\theta
       \le o(N_j) + O_K(N_j/T). \tag{6}
\]
On the complementary arc (4) gives uniform convergence
\[
  N_j^{-1}\bigl(G_j(t/N_j)-M_j\bigr)
    \longrightarrow P_\tau(t):=\frac{K-1}{\sqrt{\tau^2+4\pi^2 t^2}}
       \quad(|t|\le T). \tag{7}
\]
For \(d>0\) the \(d\)-th Fourier coefficient of \(G_j-M_j\) is
\[
 D_{j,\tau}(d)=\sum_{\substack{a,b\in A_j\\a-b=d}}
                          e^{-\tau(a+b)/N_j}.
\]
The coefficient of \(N_j P_\tau(N_j\theta)\mathbf1_{|\theta|\le T/N_j}\) is \(h_{\tau,T}(d/N_j)=\int_{-T}^T P_\tau(t)e^{-2\pi i(d/N_j)t}dt\). For any compact positive interval \(I\), Parseval, (6), and (7) yield
\[
 \limsup_j\frac1{N_j}\sum_{d/N_j\in I}
      |D_{j,\tau}(d)-h_{\tau,T}(d/N_j)|^2 \ll_K T^{-1}. \tag{8}
\]
The improper inverse Fourier transform \(h_\tau(x)=\lim_{T\to\infty}h_{\tau,T}(x)\) exists for \(x>0\), with error \(O_{K,I}(T^{-1})\) uniformly on \(I\), by integration by parts on each tail using monotonicity of \(P_\tau\) on the positive half-line. Thus the left side in (8) with \(h_\tau\) instead is zero after taking \(T\to\infty\).

Explicitly, take \(u_\tau(v)=(c_*/2)\mathbf1_{v>0}v^{-1/2}e^{-\tau v}\) on \(\mathbb R\). Its Fourier transform has squared modulus \(P_\tau\), so the inverse transform at \(x>0\) equals its autocorrelation:
\[
 h_\tau(x)=\frac{c_*^2}{4}\int_0^\infty
                      \frac{e^{-\tau(2v+x)}}{\sqrt{v(v+x)}}\,dv. \tag{9}
\]
For a direct inversion justification, \(u_\tau\in L^1\), and its autocorrelation is \(L^1\) and continuous on \(x>0\) by dominated convergence on compact positive intervals. Fourier inversion after damping by \(e^{-\epsilon|t|}\) uses the Poisson approximate identity. The same integration-by-parts bound \(O_{K,I}(T^{-1})\) on damped tails is uniform in \(\epsilon>0\), so the damped inverse and symmetric improper integral agree there.

## 4. Two radii already contradict atomicity

For one fixed lag the weights in \(D_{j,1}\) are nonnegative, and \(D_{j,2}\) is their sum of squares. Therefore
\[
 D_{j,2}(d)\le D_{j,1}(d)^2 \quad\text{for every }j,d. \tag{10}
\]
The predicted limiting fibre violates this at a sufficiently large fixed lag. Write \(m=c_*^2/4=(K-1)/\pi\). By replacing \(v+x\) by \(x\) in the denominator of (9) for \(\tau=1\),
\[
 h_1(x)^2\le m^2e^{-2x}\frac{\pi}{2x}.
\]
For \(\tau=2\), Jensen for \((x+v)^{-1/2}\) under the probability law proportional to \(v^{-1/2}e^{-4v}dv\), of mean \(1/8\), gives
\[
 h_2(x)\ge m e^{-2x}\frac{\sqrt\pi}{2\sqrt{x+1/8}}.
\]
Choose \(x_0=1+2\pi m^2\). On \(I=[x_0,x_0+1]\) the latter lower bound divided by the former upper bound is at least \(x/(m\sqrt\pi\sqrt{x+1/8})>\sqrt2\); indeed \(x^2/(x+1/8)>x-1/8>2\pi m^2\). In particular \(\min_{x\in I}(h_2(x)-h_1(x)^2)>0\). The zero empirical mean squared errors proved in §3 for \(\tau=1,2\) guarantee a lag \(d_j/N_j\in I\) at which both errors tend to zero (bound the minimum of their sum by its average). Since \(h_1\) is uniformly bounded there, this contradicts (10). The contradiction rules out any sequence approaching \(c_*\); hence it gives a uniform strict gap, not just pointwise strictness for each \(A\).

**Optional fibre interpretation.** Equation (8) also permits a diagonal extraction for every positive integer \(\tau\): choose blocks with finitely many of the errors small by Markov, then select \(d_j/N_j\to x>0\) in \(I\). The positive measures \(\sum_{a-b=d_j}y_{a,b}\delta_{y_{a,b}}\) on \([0,1]\), with \(y_{a,b}=\exp(-(a+b)/N_j)\), would then have moments \(D_{j,k+1}(d_j)\) converging to those of the nonatomic fibre measure from (9), pushed by \(v\mapsto e^{-(2v+x)}\) and tilted by that same factor. Compact moment determinacy forces weak convergence. But on \([\epsilon,1]\) each atom has weight at least \(\epsilon\), with bounded total mass, so the weak limit cannot be nonatomic there. §4 is the shorter two-moment form of the same obstruction.

## Priority and exact limits

- Csaba Sándor, [A note on a conjecture of Erdős–Turán](https://math.bme.hu/~csandor/Publications/ErdosTuran.pdf), Theorem 1 and proof, gives \(\liminf R_A\le K-2\sqrt K+1\) for \(\limsup R_A=K\); the centering and one-circle \(L^1/L^2\) comparison above explicitly adapt his proof. The non-strict estimate is a short direct consequence of this method. The equality-budget analysis at two radii is the candidate new ingredient.
- Erdős–Sárközy–Sós, [On sum sets of Sidon sets I](https://real.mtak.hu/110610/1/10.1007978-3-642-60408-911.pdf), Problem 9 pp. 346–347, and Cilleruelo–Trujillo, [Infinite \(B_2[g]\) sequences](https://matematicas.uam.es/~franciscojavier.cilleruelo/Papers/infinit2%20B2%5Bg%5D%20sequences.pdf), introduction, state the much harder zero lower-limit question. Pliego [arXiv:2405.04154v2](https://arxiv.org/html/2405.04154v2) treats a lower bound with exponent \(g/(2g+1)<1/2\) and order-three coverage, not an upper bound or a resolution. O'Bryant [arXiv:2606.28651v3](https://arxiv.org/abs/2606.28651) concerns bounded **differences** (Golomb), which cannot be substituted for a bounded sum hypothesis; [arXiv:2607.23795v2](https://arxiv.org/abs/2607.23795) concerns ordinary uniqueness in even higher order. Cinna Davis's [current Erdős 158 package](https://itsdavis.com/solved-conjectures/results/erdos-158-two-representations/) provides a construction lower exponent and a conditional rectangle/entropy restriction, explicitly not a numerical unconditional liminf bound.
- As a finite-prefix comparison, Habsieger–Plagne [Integers 2 (2002), A02](https://ftp.gwdg.de/pub/misc/EMIS/journals/INTEGERS/papers/c2/c2.pdf), Theorem 1, gives the finite-prefix coefficient 2.3218; their introduction also notes Green's independent improvement. These address the maximum of individual finite sets, which is not the same as the lower limit for one infinite set. Targeted searches did not locate a stronger unconditional infinite lower-limit bound for \(g=2\) beyond the method above; this is provisional, not a claim that the finite-extremal problem is improved.
- No part of the proof uses lower coverage by \(A+A\). It does not show the lower density vanishes, and does not resolve even a new finite cap for the original basis conjecture. If density is not nearly at the baseline analytic cutoff, the nonflat angular residual in (5) has a positive budget of order \(N_j\); this argument alone does not force that residual to exceed every fixed cap.

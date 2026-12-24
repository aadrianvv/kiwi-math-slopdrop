# A locally isometric bijection of a prescribed c₀ space with sublinear global growth

**Theorem.** There is a bijection \(F:c_0(\Gamma)\longrightarrow c_0(\Gamma)\), for \(|\Gamma|=2^{\aleph_0}\), which is globally \(1\)-Lipschitz and satisfies
\[
        \|F(x)-F(x')\|=\|x-x'\|\quad\text{whenever }\|x-x'\|<1/32,
\]
but is not a global isometry. In fact one can have \(F(0)=0\), \(\|F(x)\|\le 2+\sqrt{\|x\|}\), and a bounded image of one entire coordinate line. All spaces and maps are real, and the construction uses choice.

**Prior and scope.** [Mazur–Sternbach Problem 155, posed 18 November 1936, Scottish Book pp. 253–254](https://amarketplaceofideas.com/wp-content/uploads/2024/06/the-scottish-cafe-book-mathematics-with-selected-problems-from-the-new-scottish-book-2ed.pdf#page=266) was already answered negatively by [Yoshito Ishiki, Theorem 1.1, arXiv:2609.29665, submitted 30 August 2026](https://arxiv.org/abs/2609.29665). Here “sphere” means a closed ball, as explained by [Mori, Theorem 3 and the preceding discussion](https://comptes-rendus.academie-sciences.fr/mathematique/articles/10.5802/crmath.572/), who proves the positive result for separable source. [Basso v2, Theorem 1.2 and Corollary 1.3](https://arxiv.org/abs/2308.08400v2) proves it for genuine local isometries onto target neighborhoods and withdraws the broader scope of v1. Neither positive case applies here.

Ishiki already uses a uniform short-distance scale, protected old coordinates and transfinite filling; see [Theorem 3.3 and §§4–5](https://arxiv.org/pdf/2609.29665#page=15). His construction uses \(\ell_1\) successor sums on the source, a Lipschitz-free-space envelope plus a Kuratowski coordinate on the target, and a recursion of length \((2^{\mathfrak c})^+\). It does not give a counterexample on the prescribed space \(c_0(\mathfrak c)\), nor radial compression or a bounded image of the bent line (his seed on p. 20 has unbounded rays). Here the distinct step is a coordinatewise \(c_0\)-preserving extension, which proves these stronger properties at continuum density. This is not a new negative answer to the unrestricted historical problem.

## 1. Two bounded scalar encodings

For \(p>0\) define the two-coordinate, centered triangular wave
\[
 Q_p(s)=\left(\operatorname{dist}(s,p\mathbb Z),\
                 \operatorname{dist}(s-p/4,p\mathbb Z)-p/4\right).
\]
Its coordinates are \(1\)-Lipschitz, it vanishes at \(s=0\), and its sup norm is at most \(p/2\). It encodes \(s\) modulo \(p\) injectively: the first coordinate determines the phase up to a sign. For the two representatives \(r,-r\) with \(0<r<p/2\), the second uncentered coordinate at \(r\) is \(|r-p/4|\), while at \(-r\) it is \(\min(r+p/4,3p/4-r)>|r-p/4|\). The two kink sets are \((p/2)\mathbb Z\) and \(p/4+(p/2)\mathbb Z\), so on every interval of length below \(p/4\) at least one of the coordinates is affine of slope \(1\) or \(-1\). Hence \(Q_p\) preserves distances below \(p/4\).

For \(T>4\), put \(M=\lceil T\rceil\) and let \(U_T:\mathbb R\to\ell_\infty^6\) have the four wave coordinates \(Q_{T/M},Q_{T/(M+1)}\), along with the two coordinates
\[
  \frac{t_-}{1+t_-},\qquad \frac{(t-T)_+}{1+(t-T)_+},
  \qquad t_-=\max(-t,0).
\]
It is \(1\)-Lipschitz, has sup norm at most \(1\), and preserves distances below \(1/32\) already in the first wave pair, because \(T/M>1/2\). Its only collision between distinct parameters is \(U_T(0)=U_T(T)=0\): the tail coordinates distinguish times outside \([0,T]\) from all other times, whereas within \([0,T]\) the two wave periods have common multiples exactly \(T\mathbb Z\).

## 2. One extension step filling a missing target point

Let \(I,J\) be sets and suppose \(f:c_0(I)\to c_0(J)\) is injective, globally \(1\)-Lipschitz, exactly isometric on pairs of distance \(<1/32\), and obeys \(\|f(x)\|\le B(\|x\|)\) for \(B(r)=2+\sqrt r\). Given \(y\in c_0(J)\setminus f(c_0(I))\), we extend \(f\) after adding one source coordinate \(t\), and introduce new target coordinates, so that \(y\), padded by zeros, is attained at \((0,T)\).

Write \(w=\|y\|\), choose \(R>0\) with \(B(r)+w\le r\) for all \(r\ge R\), and then choose \(T>4\) with
\[
                 T-1\ge B(R)+w,\qquad T-2w\ge0,\qquad B(T-2w)\ge w.
\]
Let \(\operatorname{clamp}(s;[a,b])=\min(\max(s,a),b)\). On the old target coordinates take
\[
 \psi_j(x,t)=\operatorname{clamp}\big(f_j(x);[\,y_j-D(x,t),y_j+D(x,t)\,]\big),
 \qquad D(x,t)=\max(\|x\|,|t-T|).
\]
It is \(1\)-Lipschitz in the sup metric, since min and max are \(1\)-Lipschitz for the sup metric on their operands, and \(D\) is distance to \((0,T)\). It is \(c_0\)-valued because each entry lies between \(f_j(x)\) and \(y_j\). For all \(x\) and \(|t|\le1\), one has \(\psi(x,t)=f(x)\): when \(\|x\|\ge R\) use the growth bound and \(D\ge \|x\|\), and otherwise use \(D\ge T-1\). At \((0,T)\) it equals \(y\). Moreover it retains the growth bound. Indeed, if \(B(\|x\|)<w\) and some coordinate changes, then \(|t-T|\le D< B(\|x\|)+w<2w\), whence \(B(\|(x,t)\|)\ge B(T-2w)\ge w\); in all other cases either no coordinate changes or both old coordinate arrays already have norms at most \(B(\|(x,t)\|)\).

On a fresh target block \(H=I\times\mathbb N_0\times\{0,1\}\times\{1,2\}\) put the two coordinates of each \(Q_p(x_i)\), with \(p=2^{-m}\) or \(p=\sqrt2\,2^{-m}\) at \((i,m)\), clamped to \([-|t|,|t|]\). Denote the resulting map by \(h(x,t)\). Each old-coordinate wave vanishes at \(x_i=0\) and has magnitude at most \(|x_i|\), while all waves of sufficiently large \(m\) have magnitude uniformly small. This gives \(h(x,t)\in c_0(H)\), including when \(I\) is uncountable. Again the map is \(1\)-Lipschitz, has norm at most \(1\), and vanishes if \(x=0\) or \(t=0\). At a fixed \(t\ne0\), for large \(m\) neither of two incommensurable wave pairs is clamped. Their joint phase determines \(x_i\) uniquely, so \(h(\cdot,t)\) is injective. For a pair \((x,t),(x',t')\) of distance \(<1/32\) with \(\max(|t|,|t'|)>1\), the waves of period \(1\) on both inputs are unclamped (their magnitude is at most \(1/2\), and \(\min(|t|,|t'|)>31/32\)). The phase-pair distance property of \(Q_1\) then recovers \(\sup_i|x_i-x'_i|\) from the \(h\) block.

The extension is
\[
                           \widetilde f(x,t)=(\psi(x,t),h(x,t),U_T(t)).
\]
It preserves \(f\) on the layer \(t=0\) and sends \((0,T)\) to the padded \(y\). It is \(1\)-Lipschitz and retains the profile \(B\), since the new blocks have norms at most \(1\). If inputs are at distance \(<1/32\), the last block recovers the \(t\) distance; the \(x\) distance is recovered by the old \(\psi=f\) for both \(|t|,|t'|\le1\) and by \(h\) otherwise. For injectivity, the last block either determines \(t\) uniquely or leaves the pair \(0,T\). Within a fixed nonzero \(t\) the middle block is injective; at zero use the old \(f\). Across \(0,T\) the only potential collision is the point \((0,T)\) (its middle block must vanish, and \(h(\cdot,T)\) is injective), whose image is missing from the old layer by hypothesis.

The decisive permanence property is: on a layer with \(|t|\le1\), the entire old target coordinate array is unchanged, and the \(U_T\) block determines \(t\) uniquely within \([-1,1]\).

## 3. Complete limits and global surjectivity

Start with \(X_0=\mathbb R=c_0(\{0\})\), \(Y_0=\ell_\infty^4\), and \(f_0(s)=(Q_1(s),Q_{\sqrt2}(s))\). It is bounded, injective by the incommensurable periods, and has the required local property and growth profile. In particular it is not globally isometric. We build compatible \(f_\alpha:c_0(I_\alpha)\to c_0(J_\alpha)\) by the extension step and zero-extension inclusions of coordinate arrays.

At a limit \(\lambda\), take \(I_\lambda=\bigcup_{\alpha<\lambda}I_\alpha\), \(J_\lambda=\bigcup_{\alpha<\lambda}J_\alpha\). The union of earlier source spaces is dense in \(c_0(I_\lambda)\), since it contains every finite-support vector. The compatible \(1\)-Lipschitz maps therefore extend uniquely into complete \(c_0(J_\lambda)\). The same local distance property and growth bound pass by continuity. The globally injective property needs a separate verification. For \(x,x'\in c_0(I_\lambda)\), only finitely many of the added coordinates of either vector have magnitude \(>1\). Choose \(\delta<\lambda\) containing all of them. For every \(\gamma\) with \(\delta\le\gamma<\lambda\), projection of \(f_\lambda(x)\) to \(J_\gamma\) equals \(f_\gamma(x|_{I_\gamma})\), and similarly for \(x'\). First verify this for finite-support truncations containing no additional large coordinates, by applying permanence at every intervening successor (and compatibility at intermediate limits), then take norm limits. If the full images agree, projection to \(J_\delta\) first gives equality on \(I_\delta\) by the earlier injectivity. At any later successor \(\alpha+1<\lambda\), projection to its \(U_T\) block gives equality of the added coordinate, since both values are in \([-1,1]\). This proves injectivity at the limit.

For surjectivity take \(\kappa=\mathfrak c=2^{\aleph_0}\) as an initial ordinal. Its cofinality is uncountable: if Cantor space were a countable union of sets of smaller cardinality, split the binary coordinates into countably many infinite sets and on the \(n\)-th set choose a binary pattern absent from the restrictions of the \(n\)-th smaller set. The combined real would miss them all. For each stage \(\alpha<\kappa\), \(|I_\alpha|,|J_\alpha|\le\kappa\), since each extension adds one source coordinate and at most \(|I_\alpha|\cdot\aleph_0+O(1)\) target coordinates. Thus \(|c_0(J_\alpha)|\le\kappa^{\aleph_0}=\kappa\), because the supports are countable. Enumerate each stage's target points by \(\xi<\kappa\), allowing repetition. Assign each pair \((\alpha,\xi)\) a distinct stage \(\beta\ge\alpha\), \(\beta<\kappa\): well-order the \(\kappa\) pairs in type \(\kappa\), and assign at each step an unused ordinal in the tail starting at \(\alpha\), which has cardinal \(\kappa\). The required enumeration is available by stage \(\beta\). At this stage apply the extension to its designated target point if still missing. To ensure exactly one new source coordinate at every stage even when there is no request or the point has already been filled, first adjoin one fresh target coordinate, pad the current map by zero, and instead apply the extension to the unit vector on that coordinate. All existing target points and images are canonically extended by zeros.

Define the final map at \(\kappa\) by the limit construction. Each final target vector has countable support, so belongs to some \(c_0(J_\alpha)\) with \(\alpha<\kappa\); its assigned request guarantees a preimage, preserved by all subsequent extensions. Thus the final map is onto. Both index sets have cardinal \(\kappa\) (at least one new coordinate per stage on either side, and at most \(\kappa\) altogether), so identify the two copies of \(c_0(\kappa)\) by any coordinate relabeling. The unchanged initial line still has bounded image. This proves the theorem.

The radial growth may in fact be as slow as any prescribed nondecreasing unbounded function \(G:[0,\infty)\to[1,\infty)\). Run the identical proof with \(B(r)=\min\{G(r),2+\sqrt r\}\): its only uses in the successor are \(B(r)\ge1\), monotonicity, growth to infinity and \(B(r)=o(r)\). At a limit use finite-support coordinate truncations, whose norms are at most the original norm, so no continuity of \(G\) is needed.
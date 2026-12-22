# The high-dimensional lilypond volume fraction and the typical grain law

Research proof, 19 December 2026.

The dynamic Poisson lilypond model of Häggström–Meester grows a Euclidean ball at each Poisson point with unit speed, stopping a ball upon first contact with any other ball, including one that has already stopped. [Daley–Stoyan–Stoyan, Adv. Appl. Probab. 31 (1999), 610–624](https://www.cambridge.org/core/journals/advances-in-applied-probability/article/abs/volume-fraction-of-a-poisson-germ-model-with-maximally-nonoverlapping-spherical-grains/6A9179B8C05D3CA5EBF3A63913F38414) studied its occupied volume fraction and typical grain volume, giving bounds and simulations in low dimensions. The exact one-dimensional law is due to [Daley–Mallows–Shepp (2000)](https://faculty.wharton.upenn.edu/wp-content/uploads/2012/04/Poisson-growth-model.pdf); their §7 discusses the higher-dimensional problem. This paper gives the sharp asymptotic as the dimension tends to infinity and the full limiting typical-volume law. It does not evaluate the fraction in fixed dimension two or three. The spatial coupling used below is due to [Holroyd–Martin–Peres, AIHP 56 (2020), Proposition 4.1](https://arxiv.org/pdf/1708.04519#page=17), who use it for **stable matching**, not for lilypond radii.

**Theorem.** Let \(\theta_d\) be the occupied volume fraction at any homogeneous Poisson intensity \(\lambda_d>0\). Let \(\rho_d\) be the radius of the grain at the Palm point and \(\kappa_d\) the unit-ball volume. Then
\[
 Y_d=2^d\lambda_d\kappa_d\rho_d^d\ \Longrightarrow\ Y
\]
with convergence of every positive moment. If \(J'(x)=e^{-xJ(x)}\), \(J(0)=0\), then the limit is specified by
\[
 \mathbb P(Y>t)=e^{-\sqrt t\,J(\sqrt t)},\qquad
 \theta_d\sim 2^{-d}\,\mathsf C,\qquad
 \mathsf C=2\int_0^\infty x\,e^{-xJ(x)}\,dx .
\]
Here \(\mathsf C>1\) (numerically about \(1.981\)), and with \(J_\infty=\lim_{x\to\infty}J(x)\in(0,\infty)\), \(\mathbb P(Y>t)\sim e^{-J_\infty\sqrt t}\) as \(t\to\infty\).

## 1. An exact finite-dimensional threshold rule

Scale lengths so \(\lambda_d\kappa_d=1\). Under the Poisson Palm law adjoin \(0\) to the process. Write \(w(x,y)=|x-y|^d\) and \(Y(x)=(2\rho(x))^d\) for any of the grains. Use the hard-core and smaller-neighbor properties of the lilypond radii: \(\rho(x)+\rho(y)\le |x-y|\), and for each \(x\) some \(y\ne x\) attains equality with \(\rho(y)\le\rho(x)\). These are the standard characterizing properties; see [Last–Penrose, §1](https://arxiv.org/pdf/1008.0769#page=2). In particular all radii are positive at the points in this model.

At a threshold \(t>0\), let
\[
 Q_d(w,t)=(2w^{1/d}-t^{1/d})_+^d .
\]
Then the following exact statements, including boundary ties, hold:
\[
\begin{aligned}
 Y(x)>t &\iff
 \text{there is no }y\ne x\text{ with }w(x,y)\le t\text{ and }Y(y)\ge Q_d(w(x,y),t),\\
 Y(x)\ge t &\iff
 \text{there is no }y\ne x\text{ with }w(x,y)< t\text{ and }Y(y)> Q_d(w(x,y),t).
\end{aligned} \tag{1}
\]
For example, if \(Y(x)\le t\), its smaller neighbor has \(w\le t\) and radius at least \(|x-y|-t^{1/d}/2\). Conversely, such a radius for any \(y\) prevents \(Y(x)>t\) by hard core. The strict version is identical with the strict inequalities reversed at the neighbor threshold; when \(Q_d=0\) the neighbor has positive radius and the strict version holds as well.

Applying (1) recursively alternates the strict and nonstrict radius comparisons. Each inspected edge is strictly smaller than the preceding inspected edge: \(Q_d(w,t)<w\) if \(0<w<t\), and if \(w=t\) in the first line the next comparison is of the second kind and inspects only smaller edges. At the root, a fixed threshold \(t\) is almost surely not an edge weight. For positive \(t_d\to t\), fixed \(w>0\), one has
\[
 Q_d(w,t_d)\longrightarrow w^2/t
 \tag{2}
\]
by expanding \(\exp((\log w)/d)\) and \(\exp((\log t_d)/d)\).

## 2. Transfer to the weighted infinite tree

In the Poisson-weighted infinite tree (PWIT), each vertex has countably many children with independent rate-one Poisson edge marks on \((0,\infty)\), independently between vertices. For a finite cutoff \(T\), the tree of strictly descending paths from the root with initial mark below \(T\) is almost surely finite: the expected number of length-\(j\) paths is \(T^j/j!\), and the sum over \(j\) is finite. We apply the coupling in Holroyd–Martin–Peres Proposition 4.1 to that descending tree and the Poisson Palm point set. Their distance-to-mark conversion is \(\lambda_d\kappa_d |x-y|^d\), our \(w\) after scaling. For \(T\ge1\) and \(d>C T\), with probability at least \(1-e^{-cT}\) the rooted descending graphs are isomorphic with identical edge marks along all their paths.

Even if the coupled Euclidean descending paths are read as having distinct vertices, the good event of the coupling suffices for (1) with arbitrary decreasing walks. A first return to an earlier vertex \(x_j\) along a descending walk would give two different simple descending paths to the vertex just before the return: the old prefix, and the prefix through \(x_j\) followed directly by the return edge in reverse. The latter is descending because that edge is smaller than the edge entering \(x_j\), or than \(T\) if \(x_j\) is the root. The two paths are different because an edge cannot be traversed twice in strictly decreasing order. They are impossible in the coupled descending tree.

For a fixed \(t<T\), use (1) to determine root survival from the coupled finite tree (a threshold zero gives a positive-radius answer). In the limiting recursion (2), a vertex's incoming threshold is a function only of its ancestor marks. Its independent child process almost surely has no mark equal to that threshold. For the finite set of inspected vertices the same strict comparisons are therefore selected for all large \(d\) on the PWIT, and both of the root comparisons in (1) have the same limit. The recursive algorithm on the limiting PWIT is simply: a vertex queried at \(t\) survives if none of its children of weight \(w<t\) survives its own query at \(w^2/t\). The parent cannot enter a descendant query because \(w^2/t<w\). The coupling shows convergence of the survival probabilities up to \(e^{-c T}\); let \(T\to\infty\) after \(d\to\infty\). The limiting recursion uses only descending paths with first weight below \(t\), and is independent of \(T\).

Let \(F(t)\) be the probability of survival at \(t\) in this tree recursion. Child subtrees are independent copies. Poisson thinning with retention probability \(F(w^2/t)\) for a potential blocker at \(w\) gives
\[
 F(t)=\exp\left[-\int_0^t F(w^2/t)\,dw\right]
     =\exp\left[-\sqrt t\int_0^{\sqrt t} F(u^2)\,du\right]. \tag{3}
\]
Thus \(J(x)=\int_0^x F(u^2)du\) is the claimed ODE solution; (3) directly makes \(F\) continuous and \(F(0)=1\). Positivity in (3) gives \(J(1)>0\), so \(J_\infty<\infty\) and \(J_\infty-J(x)\le J(1)^{-1}e^{-J(1)x}\) for \(x\ge1\). This proves the claimed survival asymptotic, in particular \(F(t)\to0\). Equation (3) first gives \(F(t)\ge e^{-t}\), and then gives \(F(t)<1\) and \(F(t)>e^{-t}\) for \(t>0\); the last inequality proves \(\mathsf C>1\).

## 3. Uniform integrability in all dimensions

Let \(D(z)\) be the nearest *other* center distance from a Poisson point \(z\ne0\) in the configuration containing \(0\). The smaller-neighbor property gives \(2\rho(z)\ge D(z)\), and \(0<D(z)\le |z|\). Hence from the hard-core property and \(2a-b\le a^2/b\) for \(0<b\le a\),
\[
 Y_d\le (2|z|-D(z))^d\le |z|^{2d}/D(z)^d. \tag{4}
\]
Consequently if \(Y_d>t\ge1\), every candidate \(z\) with \(|z|^d\le t^{1/8}\) has another center within the short distance \(t^{-3/(4d)}\). For any fixed \(m\), except for the probability of fewer than \(m\) points in a Poisson count of mean \(t^{1/8}\), this requires \(m\) distinct candidates each with such a witness neighbor.

Bound the latter event by summing over the finitely many abstract incidence patterns for \(m\) candidates, at most \(m\) additional distinct Poisson witnesses and the optional fixed root \(0\). Candidates themselves may serve as witnesses for one another; the same witness may be used several times. Take a spanning tree of the short edges in every component. Each component not containing \(0\) has at least one candidate, to be used as its integration anchor. In an unrooted component with \(h\) candidates the tree has at least \(h/2\) edges: if \(h=1\) a witness vertex gives at least one edge, and if \(h\ge2\) there are at least \(h-1\). The tree in a root component has at least \(h\) edges. Thus all trees together use at least \(m/2\) edges. By the factorial Mecke formula for the distinct Poisson vertices, integrate at most \(m\) unrooted anchors over the ball of normalized volume \(t^{1/8}\), then successive vertices over short balls of volume \(t^{-3/4}\); the root, when present, stays fixed. Discarding all other requirements only increases the integral. The resulting bound is
\[
 C_m t^{m/8}(t^{-3/4})^{m/2}=C_m t^{-m/4}.
\]
The Poisson lower-count error has the same upper bound with a changed constant. This proves \(\sup_d\mathbb P(Y_d>t)\le C_m t^{-m/4}\) for each fixed \(m\), and consequently convergence of all the stated moments.

Finally the occupied volume fraction is \(\lambda_d\kappa_d\mathbb E[\rho_d^d]\) by stationarity, the Mecke formula and disjoint grain interiors, equivalently [Last–Penrose (1.3)](https://arxiv.org/pdf/1008.0769#page=2). Therefore \(2^d\theta_d=\mathbb E Y_d\to\int_0^\infty F(t)\,dt=\mathsf C\). \(\square\)

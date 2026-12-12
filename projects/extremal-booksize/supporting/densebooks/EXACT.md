# An exact limiting formula across almost all of every sufficiently dense Turán interval

Keep the notation $d=1/r$, $D=1-d$, $A=1-2d$, $\delta=w^2d^2$ of the [profile theorem](../../p7g-high-density.md). Fix any interval $I=[0,1-\epsilon_0]$ with $0<\epsilon_0<1$. For all sufficiently large $r$ depending on $I$, put
$$
 g(x)=D(1-x/2)+\frac{\delta}{2x},\qquad
 f(x)=A(1-x)+x\left(\frac{g(x)}{1-x}\right)^2 .
$$
Let $t$ be the solution near $wd$ of $Dg(t)=f(t)$, as specified below. For every $n\ge r^8$ and every $m>t_r(n)$ with $2m/n^2=D+\delta$, $w\in I$, we have the exact lower bound and matching asymptotic upper bound
$$
                 f(t)\le\frac{\beta(n,m)}n\le f(t)+o_{n\to\infty}(1),      \tag{1}
$$
where the upper bound is uniform over these $m$ at fixed $r$. This uses the same construction as the [jump formula](../../p7e-turan-thresholds.md). The new point is that the lower bound continues to hold when the exceptional class has size comparable to a full Turán part.

## 1. Parameters and reduction

The positive root $t_0$ of $Dg(t_0)=A+2\delta$ is $wd+O(d^2)$ by the quadratic formula. The expansion in §1 of the profile theorem gives $f(t_0)=A+2\delta+d^3w(1-w)(3+w)+O(d^4)$. Here $t_0\asymp wd+d^2$ by the explicit formula. On $[t_0/2,2t_0]$ one has $g'\le-D/2$ and $f'=O(d)$, the latter by
$$
 f(x)=A+d^2 x+\frac{D^2 x^2}{1-x}+\frac{D^2 x^3}{4(1-x)^2}
       +\frac{D\delta(1-x/2)}{(1-x)^2}
       +\frac{\delta^2}{4x(1-x)^2}.                                 \tag{2}
$$
So $t$ exists uniquely in this interval, $t=t_0+O(d^3)$, and
$$
 b_*:=f(t)=A+2\delta+d^3w(1-w)(3+w)+O(d^4),\qquad
 g(t)=D+(2w^2-1)d^2+O(d^3).
$$
A balanced complete $r$-partite core of mass $1-t$ joined to an independent set of mass $t$ by random edges of probability $g(t)/(1-t)+n^{-1/4}$ gives the upper bound. Indeed the unperturbed probability is $1-(1-w)d+O(d^2)$, strictly below one. Before rounding and perturbation, the ordered edge density is $D(1-t)^2+2tg(t)=D+\delta$, and the two normalized codegrees in expectation are $f(t),Dg(t)$. The proof by concentration and edge deletion in §1 of the profile theorem applies for fixed $r$.

For the lower bound consider any sequence with $r\to\infty$, $n\ge r^8$, $w\in I$ and actual normalized booksize $b\le b_*$. We will force $b=b_*$. Use normalized counting measure and ordered pair counts. Pass to a subsequence on which $w$ converges. By the profile theorem and [stability](STABILITY.md) (with the following addition when $w\to0$), in the complement $H$ including loops we can make $r$ cliques of sizes $d+o(d)$ on all but $wd+o(d)$ vertices in normalized units, using $o(d^2)$ edits. For $w\to0$, use (6) and (8) of the profile proof after the second decomposition. In its notation $p=\sum_i\lambda_i^2+o(1)$,
$$
 p+j\ge-o(1),\qquad
 2(p+j)+\sum_i\lambda_i(1-\lambda_i)(3+\lambda_i)\le o(1).
$$
Hence $p+j=o(1)$, the small clusters of sizes below $1/2$ have total rescaled size $o(1)$ and the larger clusters have total absolute deviation from one of $o(1)$, including the $o(1)$ truncation error. These larger clusters number $-j$ by integrality. Together with the $r+j$ original cliques they give the asserted $r$ cliques, since the edits inside the exceptional set cost $o(d^2)$ and the excluded irregular mass is $o(d)$.

As in the profile proof, write $d_x=d-\delta+e_x$ for the degree in $H$. Then $\int |e_x|\,dx=O(d^3)$ and on nonedges of $H$,
$$
 p_{xy}=|N_H(x)\cap N_H(y)|\le e_x+e_y+O(d^3).                       \tag{3}
$$

We actually have $r$ disjoint cliques in the original $H$. Call a vertex regular if $e_x\le d^{3/2}$. Discard from the edited cliques all irregular vertices and those incident with more than $\eta d$ edits in normalized units, with $\eta\to0$ sufficiently slowly. Only $o(d)$ vertex mass is lost. Each remaining class is a clique in the original complement by (3), since any two members share $d-o(d)$ neighbors there. Attach to each class every remaining regular vertex adjacent in $H$ to all its members. No vertex qualifies for two classes by its degree bound, and the enlarged classes are cliques by (3). Only $o(d)$ mass is attached. For $w\to0$ this follows from the size of the remainder. For positive limiting $w$ use the crossing estimate of [stability](STABILITY.md). Apart from $o(d)$ mass, any attached vertex comes from its exceptional class and was incident with at most $\eta d$ edits. It therefore has degree at least $d-o(d)$ to one edited clique, contributing at least $d/2$ per unit vertex mass to the integrated discrepancy there, which is $o(d^2)$.

Denote these classes by $C_i$, their sizes by $a_i$, their union by $C$ and the remaining set by $X$. Set $\tau=|X|=wd+o(d)$, $s=1-\tau$, so $a_i=d+o(d)$ uniformly. For regular $x\in X$, put $\mu_i(x)=|N_H(x)\cap C_i|$. Each class has a nonneighbor of $x$ giving $\mu_i(x)=O(d^{3/2})$ by (3). Averaging over all such nonneighbors, of mass at least $d/2$, further gives
$$
          \mu_i(x)\le e_x+O(d^2)                                    \tag{4}
$$
since $\int |e_y|\,dy=O(d^3)$.

## 2. Defects and crossing edges

Count edges of $G$ from now on. Write
$$
 V=\sum_i(a_i-sd)^2,\quad Q=\text{missing ordered edge mass between distinct } C_i,
 \quad E=\text{ordered edge mass inside } X.
$$
For $x\in X$ denote the degrees into $C_i,C,X$ by $g_i(x),g_x,u_x$ respectively. Define
$$
 R_x=b_*-Dg_x-u_x,\qquad R=\int_X R_x\,dx,\quad R_+=\int_X(R_x)_+\,dx.
$$
These signed residuals measure the crossing codegree constraint. Since $g_x=D+\delta-e_x-u_x$, we have
$$
 R_x=D e_x-d u_x+O(d^2),\qquad
 (e_x)_+\le 2(R_x)_++O(d^2).                                        \tag{5}
$$
Thus $R_x\ge e_x/2$ on irregular vertices. Counting edges gives exactly
$$
 2\int_X(g_x-g(\tau))\,dx=Q+V-E,
 \quad
 \tau D(g(t)-g(\tau))=R+(1-D/2)E+(D/2)(Q+V).                         \tag{6}
$$

Two bounds needed below are
$$
 \begin{aligned}
 R&\ge(1-o(1))R_+-(1+o(1))(\tau Q+dE),\tag{7}\\
 B:=\int_X\sum_i(g_i(x)-dg_x)^2\,dx
   &\le 2\tau V+o(d)(Q+E)+o(1)R_+.                                 \tag{8}
 \end{aligned}
$$
Here small relative errors are essential since some leading terms cancel.

For regular $x\in X$ each $g_i(x)=(1+o(1))d$. Write $Q_i$ for the missing degree mass from $C_i$ to other classes and extend the definition of $\mu_i$ to all $X$. Average the book inequality on edges from $x$ to $C_i$. In the core the common neighbors give at least $g_x-g_i(x)-Q_i/g_i(x)$ on average. In $X$ each neighbor $x'$ contributes at least $1-\mu_i(x')/g_i(x)$ per unit mass. Thus with $h_i=g_i(x)-dg_x$ we have
$$
 -h_i\le R_x+\frac{Q_i+\int_{N_G(x)\cap X}\mu_i(x')\,dx'}{g_i(x)} .  \tag{9}
$$
Sum after multiplying by $d$, using $\sum h_i=0$ and $\sum\mu_i(x')\le d+(e_{x'})_+$. This bounds $(R_x)_-$ by
$$
 (1+o(1))\left(Q+d u_x+\int_{N_G(x)\cap X}(e_{x'})_+\,dx'\right).
$$
The last integral averaged over $x\in X$ is at most $2\tau R_++O(d^2)E$ by (5). As irregular vertices have positive residual, this proves (7).

Summing the positive parts on the right of (9) also gives
$$
 \int_{X\ \mathrm{regular}} \sum_i |h_i|\,dx
 \ll d^{-1}(R_++\tau Q+dE).
$$
Now $h_i=(a_i-sd)-\mu_i(x)+d\sum_j\mu_j(x)$. For regular $x$ split $\mu_i(x)$ at a cutoff $C_0d^2$ with $C_0$ sufficiently large. By (4) and (5) the excess part $v_i=(\mu_i-C_0d^2)_+$ satisfies
$\sum v_i^2\le2(R_x)_+\sum\mu_i=O(d)(R_x)_+$.
Multiplying the formula for $h_i$ by $h_i$ and summing, the final constant term vanishes. By Cauchy–Schwarz and Young's inequality this yields
$$
 \sum h_i^2\le 2V+O(d)(R_x)_++O(d^2)\sum|h_i|.
$$
Indeed $\sqrt V\|h\|_2$ and $\|v\|_2\|h\|_2$ can each use a quarter of $\|h\|_2^2$. For irregular vertices,
$\sum h_i^2\le 2V+2\sum\mu_i^2\le 2V+O(d)(d+e_x)=2V+o(1)(R_x)_+$
since $e_x>d^{3/2}$. Integrating proves (8).

We have $\tau>0$ since otherwise the graph is $r$-partite, contradicting $m>t_r(n)$. Equations (6)–(7) show $\tau\ge t$ by strict decrease of $g$.

## 3. Core edges and the secant coefficient

The mass of ordered core edges is $P=Ds^2-V-Q$. The ordered triangle mass entirely inside the core is at least
$$
 D A s^3-(3As+o(d))(Q+V).
$$
Indeed expand $s^3-3s\sum_i a_i^2+2\sum_i a_i^3$ about $a_i=sd$. The quadratic term is $-3AsV$ and the remaining cubic is $o(d)V$. Each missing edge between $C_i,C_j$ has third-vertex mass $s-a_i-a_j=As+o(d)$, in each of three possible slots.

The ordered core edges with a common neighbor in $X$ contribute at least
$$
 \int_X\left(g_x^2-\sum_i g_i(x)^2-Q\right)dx
 \ge D\tau g(\tau)^2+Dg(\tau)(Q+V-E)-B-\tau Q
$$
by tangency of the square and (6). Thus $bP$ bounds the sum of these two displays from above. Subtracting $b_* P$ gives
$$
 \begin{aligned}
 0\ge (b-b_*)P\ge{}&Ds^2(f(\tau)-f(t)) \\
 &+ (b_*-3As+Dg(\tau)+o(d))(Q+V)-\tau Q-Dg(\tau)E-B.               \tag{10}
 \end{aligned}
$$

To compute the first term use
$$
 K=\frac{s^2(f(\tau)-f(t))}{\tau(g(t)-g(\tau))},
$$
using the continuous extension if $\tau=t$. When $w$ has positive limit the expansion is
$$
                   K=2+(3/w-3w-2)d+o(d).                            \tag{11}
$$
In detail, using (2) and $t,\tau=wd+o(d)$ gives
$$
 \frac{f(\tau)-f(t)}{\tau-t}
   =D^2(\tau+t)+(1+5w^2)d^2+o(d^2).
$$
Beyond $d^2+D^2(\tau+t)$ the next terms in (2) contribute
$\big(3+3/4+3/2-1/4\big)w^2d^2$ to this order, by differentiating the remaining terms on the segment. Also
$$
 \frac{\tau(g(t)-g(\tau))}{\tau-t}
   =D(\tau+t)/2+g(t)-D.
$$
Since $g(t)-D=(2w^2-1)d^2+O(d^3)$, divide and multiply by $s^2$ to get (11).

If $w\to0$, then $t\le\tau=o(d)$ and $g(t)-D=-(1+o(1))d^2$. The secant of $f$ in the numerator equals $D^2(\tau+t)+d^2+o(d^2)$ by (2), since $\delta/t\le Dt$ makes the derivative of the last term $O(t^2)$ on this segment. The denominator after cancellation of $\tau-t$ is positive and at most $D(\tau+t)/2$. Thus $K\ge2+\Omega(d^2/(\tau+t))-O(d)$, so $(K-2)/d\to\infty$.

Now $Ds^2(f(\tau)-f(t))$ equals $K$ times the last expression of (6). Substitute (7) and (8) in (10). The coefficients of $Q,E,V$ in the resulting lower bound, respectively, are as follows for positive limiting $w$
$$
 \begin{aligned}
 b_*-3As+Dg(\tau)-\tau+K(D/2-\tau)+o(d)
    &=\tfrac32(1/w-w)d+o(d),\\
 -Dg(\tau)+K(1-D/2-d)+o(d)
    &=\tfrac32(1/w-w)d+o(d),\\
 b_*-3As+Dg(\tau)-2\tau+KD/2+o(d)
    &=(3/(2w)-w/2)d+o(d).
 \end{aligned}
$$
Here $Dg(\tau)=1-2d+o(d)$ since $\tau=wd+o(d)$. All three coefficients are strictly positive for large $r$ uniformly on $I$, and that of $R_+$ is $2+o(1)$. For $w\to0$ we have $Dg(\tau)=1-2d+o(d)$ as well, since $\delta/\tau\le\delta/t\le Dt$. The last expression of (6) is nonnegative, so in (10) we may replace $K$ by the smaller $2+10d$ in this case. All three coefficients are then $6d+o(d)$ and the residual coefficient is again $2+o(1)$. As $P=1-o(1)$, (10) forces $b=b_*$ and $Q=E=V=R_+=0$. In particular $R=0$ by (7), so $\tau=t$ by (6). This proves (1).

The argument also yields stability for each sufficiently large fixed $r$ and fixed $0<w<1-\epsilon_0$. Take any sequence of graphs with density tending to $D+\delta$ and booksize fraction tending to $f(t)$. The same estimates, up to errors tending to zero with $n$, force a balanced complete $r$-partite core and independent exceptional class of mass $t$ up to $o(n^2)$ edits. The crossing degrees converge in mean absolute deviation on that class to $g(t)$ with uniform splits among parts, by (5)–(9) and the definition of $R_x$. To justify the uniform inequalities for fixed $r$, apply the reduction to every graph with exact density parameter in $I$ and $b\le b_*+d^4$. The leading profile stability hypothesis still holds as $r\to\infty$. In (9) allow the additive error $(b-b_*)_+$, propagating only a bounded multiple of it through (7) and (8). Then (6) gives $\tau D(g(t)-g(\tau))\ge-O(\tau)(b-b_*)_+$, hence $\tau\ge t-O(d^4)$ since $-g'\ge D/2$. This gives $\tau\ge t/2$ as $t\gg d^2$. In particular the secant estimates remain valid and $K=O(1)$ since its denominator after cancellation equals $D\tau/2+\delta/(2t)\gg\tau+t$. Thus using the actual $K$, the strict lower coefficient margins hold for every such graph once $r$ is large, with an additive error $O((b-b_*)_+)$ in the final bound. Continuity of the root handles varying density at fixed $r$.

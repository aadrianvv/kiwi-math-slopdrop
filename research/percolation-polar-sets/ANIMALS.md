# Triangular lattice animals in the critical perimeter window

Research companion to [NEAR-CRITICAL](NEAR-CRITICAL.md). Only its leading profile and rapid uniform bounds are needed, not parameter differentiability. The question here is the scaling form [Stauffer, *Scaling theory of percolation clusters* (1979), §5.1, (45b), pp.53–54](https://courses.physics.ucsd.edu/2019/Spring/physics235/Stauffer.pdf#page=53), also (48b). The fixed-ratio formula (45a) away from the critical window is a **different** question.

Let $g_{n,t}$ be the number of connected sets of $n$ sites of the triangular lattice, up to **translation**, with exactly $t$ different neighboring sites outside the set. Count **all** neighbors including those in holes, once each, not edges or just the outer hull. With $V$ the origin cluster size in site percolation at parameter $p$ and $T$ its perimeter in this convention, write
$$
  q_p(n)=\mathbb P_p(V=n),\qquad
  N_n(p)=q_p(n)/n=\sum_t g_{n,t}p^n(1-p)^t .                      \tag{1}
$$
Indeed each translate class contributes $n$ sets containing zero, with the required sites open and precisely their outside neighbors required closed. Thus $N_n,g_{n,t}$ are Stauffer's $n_s,g_{st}$ with $s=n$; see his (7) as repeated on p.52.

Put
$$
 \sigma=36/91,\quad \tau=187/91,\quad b=t/n,\quad
 \mathcal L(b)=\frac{(1+b)^{1+b}}{b^b},\quad
                         z=\frac{(1-b)n^\sigma}{4},
$$
with $\mathcal L(0)=1$. This is the Leath exponential factor, with critical ratio $b_c=(1-p_c)/p_c=1$ here.

**Theorem.** For the positive profile $F$ of NEAR-CRITICAL,
$$
       g_{n,t}=\mathcal L(b)^n n^{-\tau-1/2}
                      \left\{\frac{F(z)}{2\sqrt\pi}+o(1)\right\}.   \tag{2}
$$
The error inside braces is uniform over integers $t\ge0$, also after multiplication by any fixed power of $1+|z|$. Thus (2) is a relative equivalent on $|t-n|\le C n^{1-\sigma}$, both sides included. No relative estimate is asserted here for a fixed $b\ne1$, and no statement about the count summed over all perimeters follows by ignoring the variation of $\mathcal L(b)^n$.

## 1. Smoothing the perimeter while preserving size

We give an elementary pattern argument; for general pattern theorems for lattice clusters see [Madras](https://arxiv.org/abs/math/9902161). Uniformly on any compact parameter interval in $(0,1)$, for $-\pi\le\theta\le\pi$,
$$
 |\mathbb E_p[e^{i\theta T};\, V=n]|
             \le q_p(n)e^{-c n\theta^2}+C e^{-cn}.                 \tag{3}
$$

In lattice coordinates $1,e^{i\pi/3}$ tile the sites by translates of $[-9,9]^2\cap\mathbb Z^2$. Reveal the box of zero. Subsequently select a still unexamined box when a site of it neighbors a site already known to be connected to zero. Choose deterministically from available boxes, e.g. by a fixed enumeration, and after a box is examined compute all known connections, including newly reached sites in previous boxes. For finite $V$ this process terminates: each new box is adjacent to the cluster, and all its sites and their exterior neighbors have their statuses resolved by the end, subject to the hiding below.

On examining a new box, test whether all its sites are open except precisely one of the following **seven-site sets** in centered coordinates:

* the sites $(i,0)$ with $i=-6,-4,-2,0,2,4,6$;
* the center and its six nearest neighbors.

On failure reveal the whole box. On success keep the choice of the two patterns hidden. Both have the same number of open sites. Every site on the box rim is open and the open set in the box is connected: in the first case go vertically away from the central row to the rim, and in the second case move outward increasing the graph norm $\max(|i|,|j|,|i+j|)$ until reaching the rim. The rim itself is connected. The incoming connection therefore attaches all open sites in the box. All effects on exterior connectivity are identical, and the exterior perimeter contribution outside the box does not change. The seven closed sites contribute seven to the perimeter in the first case but only six in the second.

Each examination after the initial box is a fresh trial with success probability $2p^{19^2-7}(1-p)^7$, uniformly positive on the stated compact interval. Conditional on the exterior record, the hidden choices are independent fair bits. This follows inductively since the identity of the next box, connectivity through the previous boxes and the stopping decision do not use any such choice; equivalently use independent trial and choice streams. The record determines $V$, and $T$ is a known number plus a fair binomial sum. If $V=n$, there have been at least $n/19^2-1$ trials, since that many boxes beyond the initial one are needed to contain the cluster. Except at unconditional cost $C e^{-cn}$ at least $c n$ must succeed: compare the first $\lfloor n/19^2\rfloor-1$ trials to independent trials continued if necessary after stopping. Use $|\cos(\theta/2)|\le e^{-c\theta^2}$ on the stated range to obtain (3).

## 2. The perimeter limit

Uniformly for bounded $x=(p-p_c)n^\sigma$ put $m_p=(1-p)/p$ and $v_p=(1-p)/p^2$. Conditional on $V=n$ one has
$$
 \sup_{t\in\mathbb Z}
 \left|\sqrt n\,\mathbb P_p(T=t\mid V=n)
       -\frac{1}{\sqrt{2\pi v_p}}
                      \exp\!\left(-\frac{(t-nm_p)^2}{2nv_p}\right)
       \right|\longrightarrow0.                                   \tag{4}
$$
To prove this, for fixed real $u$ let $p'=1-(1-p)e^{u/\sqrt n}$. By (1),
$$
 \mathbb E_p[e^{u(T-nm_p)/\sqrt n}\mid V=n]
          =e^{-u\sqrt n m_p}(p/p')^n\,q_{p'}(n)/q_p(n).
$$
The ratio tends to one by NEAR-CRITICAL, since $\sigma<1/2$ and $F$ is continuous and strictly positive on the compact range. The first two factors together are $\exp(v_p u^2/2+o(1))$ by Taylor expansion, with $v_p\to2$. This proves the central limit along every such sequence. In Fourier inversion use $\theta=w/\sqrt n$. By (3) the centered characteristic functions are bounded in modulus by $e^{-cw^2}+Ce^{-cn}/q_p(n)$, the latter term having vanishing integral over $|w|\le\pi\sqrt n$ because $q_p(n)\asymp n^{1-\tau}$. Convergence in $L^1$ to the Gaussian characteristic function follows and gives (4), including all integer residues.

## 3. Coefficient extraction

For bounded $z$ take $p=1/(1+b)$, so $t=n m_p$,
$$
 p^{-n}(1-p)^{-t}=\mathcal L(b)^n,\qquad
 (p-p_c)n^\sigma=\frac{(1-b)n^\sigma}{2(1+b)}= z+o(1).
$$
Now $g_{n,t}\mathcal L(b)^{-n}=N_n(p)\mathbb P_p(T=t\mid V=n)$. This identity, NEAR-CRITICAL and (4) prove (2) on the compact windows.

For $1/2\le b\le6$ use the same saddle parameter and (3) without conditioning. Fourier inversion bounds the joint mass by $C q_p(n)/\sqrt n+Ce^{-cn}$. Since $|(p-p_c)n^\sigma|\asymp |z|$ here, the scaled left side of (2) after division by $\mathcal L(b)^n n^{-\tau-1/2}$ is bounded by every inverse power of $1+|z|$, by NEAR-CRITICAL (13). For $0<b<1/2$ use just the bound by $q_p(n)$ on the joint mass and absorb the extra factor $\sqrt n$ using $|(p-p_c)n^\sigma|\asymp n^\sigma$. For $b=0$ or $b>6$ the count is zero. The same rapid decay applies to $F$, so the weighted uniform assertion follows.

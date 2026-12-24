# An elementary log-squared line-coverage bound for planar Brownian motion

Research draft. Let \(B\) be standard planar Brownian motion, \(W_\epsilon(T)=\{z:\operatorname{dist}(z,B[0,T])\le\epsilon\}\), and \(I\) any deterministic unit line segment. There are absolute \(c,C>0\) such that, uniformly in the starting point and the placement of \(I\),
\[
 \mathbb P\bigl(\mathcal H^1(I\cap W_\epsilon(1))\ge \theta\bigr)
 \le C\exp[-c\theta^2\log^2(1/\epsilon)]\qquad (0<\theta\le1,\ 0<\epsilon<1/2).
 \tag{1}
\]
In particular the probability of covering the segment is \(o(\epsilon^2)\). This provides an elementary answer to Yuval Peres's question, as explicitly posed in [Pemantle 1997, printed p.150, Remark 2](https://www.numdam.org/item/AIHPB_1997__33_2_147_0.pdf#page=5). [Theorem 1.1 and §3 of that paper](https://www2.math.upenn.edu/~pemantle/papers/coverage.pdf#page=3) gave the stronger-than-polynomial estimate with denominator \(\log^2\log(1/\epsilon)\) in the exponent, by martingale quadratic variation and local time; (1) removes that loss. For each fixed \(0<\theta<1\), Pemantle's lower bound (1.4) already has exponent \(O_\theta(\log^2(1/\epsilon))\) for the canonical unit segment and origin start, so the order of the negative log for fractional coverage is exact. At \(\theta=1\) his lower bound is only \(\exp[-C\log^4(1/\epsilon)]\); no matching full-coverage rate is claimed. Pemantle attributes an unpublished \(o(\epsilon^2)\) argument to Omer Adelman and describes its ordering of all the points of a fine discretization. The argument below only orders sampled points for a one-block moment, then uses many deterministic time blocks and uniform conditional estimates. Targeted searches did not locate the loss-free upper bound in this setting.

## 1. The expected mass of one sausage block

The same argument permits an arbitrary deterministic Borel measure \(\nu\) on the plane with the upper growth condition \(\nu(B(x,r))\le A r^s\) for all \(x,r\), where \(A>0\) and \(0<s<2\). For \(t\ge 4\epsilon^2\), let
\[
  a_\nu(t)=\sup_x \mathbb E_x[\nu(W_\epsilon(t))].
\]
Write \(\tau_z=\inf\{v\ge0: B_v\in\overline B(z,\epsilon)\}\). Starting at any point in \(\overline B(z,\epsilon)\), the expected occupation time of this ball during the next \(t\) units is at least \(c\epsilon^2\log(t/\epsilon^2)\): for \(v\in[\epsilon^2,t]\) the Gaussian transition density from the starting point is at least \(c/v\) everywhere in the ball. On \(\{\tau_z\le t\}\) the interval \([\tau_z,\tau_z+t]\) lies in \([0,2t]\). Thus the strong Markov property gives
\[
 c\epsilon^2\log(t/\epsilon^2)\,\mathbb P_x(\tau_z\le t)
 \ \le\ \int_0^{2t}\mathbb P_x(B_v\in\overline B(z,\epsilon))\,dv .
\]
Integrate with respect to \(\nu(dz)\). For \(v\le\epsilon^2\) the inner integrated probability is at most \(A\epsilon^s\); for \(v\ge\epsilon^2\), the Gaussian bound
\(\mathbb P_x(B_v\in\overline B(z,\epsilon))\le C\epsilon^2 v^{-1}\exp[-c|z-x|^2/v]\)
and summation over \(\sqrt v\)-annuli bound it by \(C_s A\epsilon^2v^{s/2-1}\), uniformly in \(x\). Integrating both ranges and dividing yields
\[
       a_\nu(t)\le \frac{C_s A\,t^{s/2}}{\log(\sqrt t/\epsilon)}.
       \tag{2}
\]
In particular for arclength restricted to any line segment one can use \(s=1,A=2\). No exponential killing, radial localization, or random time horizon is needed; the two deterministic horizons \(t,2t\) suffice.

## 2. Ordered hit moments and time splitting

For every integer \(m\ge1\) and every starting point,
\[
    \mathbb E_x[\nu(W_\epsilon(t))^m]\le m!\,a_\nu(t)^m.       \tag{3}
\]
Indeed, integrate the probability of hitting all the targets \(\overline B(z_i,\epsilon)\), \(1\le i\le m\), by time \(t\) against \(\nu^{\otimes m}\). On this event the targets can be visited in at least one of the \(m!\) orders (order their first entrance times, breaking ties by index). For a specified order, use successive first entrances at or **after** the previous entrance, so overlapping targets, repeated targets and ties at time zero are allowed. Fix the first \(m-1\) centers and stop at the \((m-1)\)st successive entrance on its occurrence by \(t\); conditional on the stopped path, integration over the final center costs at most \(a_\nu(t)\) by the strong Markov property and the uniform starting point in (2). Repeat backwards. This also proves (3) for a locally finite \(\nu\) of infinite total mass, by Tonelli. The exponential series gives \(\mathbb E_x e^{\nu(W_\epsilon(t))/(2a_\nu(t))}\le2\) when \(a_\nu(t)>0\); the zero case is trivial.

Divide \([0,1]\) into \(k\) deterministic intervals of length \(t=1/k\), and let \(Z_j\) be the mass covered during interval \(j\). The covered mass over all time is at most \(\sum_j Z_j\), regardless of overlaps. Iterating the conditional exponential bound at each block start (not asserting independence of the \(Z_j\)) gives
\[
    \mathbb P_x(\nu(W_\epsilon(1))\ge\theta)
           \le 2^k\exp[-\theta/(2a_\nu(1/k))].               \tag{4}
\]
Let \(L=\log(1/\epsilon)\), \(u=\theta L/A\), with \(0<\theta\le A\). For \(u\) above a fixed positive constant take \(k=\lfloor b_s u^{2/(2-s)}\rfloor\), for a small fixed \(b_s>0\); adjust the fixed cutoff to have \(k\ge1\). Since \(u\le L\), eventually \(k\) is at most a fixed power of \(L\), and \(\log(\sqrt{1/k}/\epsilon)\ge L/2\). Thus (2) gives \(\theta/(2a_\nu(1/k))\ge c_s u k^{s/2}\ge 2k\log 2\) by choosing \(b_s\) small. The bounded-\(u\) and bounded-\(L\) cases are included by increasing \(C_s\). In particular
\[
    \mathbb P_x(\nu(W_\epsilon(1))\ge\theta)
      \le C_s\exp[-c_s(\theta\log(1/\epsilon)/A)^{2/(2-s)}],
             \qquad 0<\theta\le A.                           \tag{5}
\]
The line case is (1). This is a fixed deterministic target estimate, not a simultaneous exclusion of every rectifiable curve from the trace.

## 3. The exact lattice line analogue

For the ordinary four-neighbor simple walk on \(\mathbb Z^2\), write \(I_N=\{(1,0),\ldots,(N,0)\}\) and \(\Xi_N=\#(I_N\cap\{S_0,\ldots,S_{N^2}\})\). Uniformly in initial position,
\[
        \mathbb P(\Xi_N\ge\theta N)
             \le C e^{-c\theta^2\log^2 N}
                \qquad(N\ge2,\ 0<\theta\le1).               \tag{6}
\]
For a block of \(m\) integer steps, hitting \(z\) by \(m\) yields at least \(\sum_{j=0}^m\mathbb P_0(S_j=0)\ge c\log(2+m)\) expected visits to \(z\) between its entrance and another \(m\) steps. This standard return estimate also follows from \(\mathbb P_0(S_{2k}=0)=(4^{-k}\binom{2k}{k})^2\), by the independent coordinate walks \(S^{(1)}+S^{(2)},S^{(1)}-S^{(2)}\). Summing over \(z\in I_N\) and enlarging to the entire horizontal line bounds the expected total visits before \(2m\) by \(C\sqrt{m+1}\), uniformly in the start. In fact the vertical coordinate has the law of the initial vertical coordinate plus half the position of a one-dimensional simple walk at time \(2j\) after \(j\) planar steps, so its maximal atom is \(O((1+j)^{-1/2})\). The analogue of (2) is therefore \(C\sqrt{m+1}/\log(2+m)\). Equation (3) holds identically for counting measure and discrete stopping times, with repeats permitted. Split \(N^2\) into \(k=\lfloor b (\theta\log N)^2\rfloor\) blocks of at most \(\lceil N^2/k\rceil\) steps, with the bounded-\(\theta\log N\) case treated trivially. The uniform one-block bound is at most \(CN/(\sqrt{k}\log N)\) for these block lengths; use it in (4) with threshold \(\theta N\) and small \(b\). This removes the same logarithmic loss from the lattice upper bound stated in Pemantle's Remark 1, with no interpolation or coupling to Brownian motion.
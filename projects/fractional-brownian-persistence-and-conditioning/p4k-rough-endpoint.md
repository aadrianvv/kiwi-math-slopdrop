# The rough endpoint of Riemann–Liouville persistence

For $H>0$ use [the Riemann–Liouville process and exponent](p4h-persistence-gaps.md)
$$
 R^H(t)=\int_0^t(t-s)^{H-1/2}\,dW(s),\qquad
 \Pr\{R^H(t)\le1,\ 0\le t\le T\}=T^{-\theta(H)+o(1)} .
$$
Let $X_H(t)=\sqrt{2H}e^{-Ht}R^H(e^t)$ and $m_H=\mathbf E\max_{[0,1]}X_H$. We have
$$
 \boxed{\displaystyle
       \theta(H)=\frac{m_H^2}{4\pi^2 H}
                   \left(1+O\!\left(\sqrt{H\log(1/H)}\right)\right),
                   \qquad \theta(H)\asymp H^{-2}
                   \quad(H\downarrow0).}
$$
This closes the order gap in [Aurzada and Kilian, Theorem 2](https://arxiv.org/pdf/2007.01254#page=4). We only use elementary bounds on $m_H$ here.

## 1. Controlling the covariance mass and the local maximum

Write $r$ for the stationary covariance of $X_H$, and $I=\int_{\mathbb R} r(t)dt$. By [the elementary substitution in (1)](p4h-persistence-gaps.md#1-a-covariance-formula),
$$
      r(t)=H\int_0^1 y^{H-1}
            (1+\sinh^2(t/2)/y)^{-1/2}\,dy .
$$
It is positive and decreasing on the positive half-line. In particular $r(t)\le CH e^{-t/2}$ for $t\ge1$. We have
$$
                     I=2\pi^2 H(1+O(H)).
$$
Indeed, in $r(t)/H$ replacing $y^H$ by one gives, for $t>0$,
$$
    \int_0^1\frac{dy}{\sqrt{y(y+\sinh^2(t/2))}}
       = 2\log\coth(t/4).
$$
The integral over $t>0$ equals $\pi^2$ by expanding $\log((1+e^{-t/2})/(1-e^{-t/2}))$ and summing the inverse squares of odd integers. The integrated error is $O(H)$ by $1-y^H\le H|\log y|$, since the integral in $t>0$ of $(1+\sinh^2(t/2)/y)^{-1/2}$ is $O(\sqrt y(1+|\log y|))$ by splitting at $\sqrt y$ and one.

Uniformly for $0<t\le1$,
$$
                   1-r(t)=(1+O(H))t^{2H}.                            \tag{1}
$$
Put $x=\sinh^2(t/2)\asymp t^2$, so $x<1$. In the integral for $1-r(t)$ the part $0<y<x$ is between $x^H(1-H/(H+1/2))$ and $x^H$, by bounding $(1+x/y)^{-1/2}$ by $\sqrt{y/x}$. The part $y>x$ is $O(H x^H)$ using $1-(1+x/y)^{-1/2}\le x/(2y)$, which proves (1).

Consequently $m_H\asymp H^{-1/2}$. For the lower bound apply Sudakov minoration to a grid with spacing $e^{-1/H}$ and canonical distances at least an absolute constant. For the upper bound the canonical covering numbers obey $\log N(\epsilon)\le C H^{-1}\log(C/\epsilon)$ up to the diameter by (1), so Dudley's entropy integral suffices.

## 2. Lower bound by an average of short maxima

Write $p(T)=\Pr(\max_{[0,T]}X_H\le0)$, so $\theta(H)=\lim_{T\to\infty}-T^{-1}\log p(T)$ as in the order proof. Put $l=H^2$, and write $m(l)=\mathbf E\max_{[0,l]}X_H$. Then
$$
                 m(l)\ge m_H-O(\sqrt{\log(1/H)})
$$
by covering the unit interval with $\lceil1/l\rceil$ intervals of length $l$ and bounding the upward deviations from $m(l)$ by Borell's inequality and a union bound.

Take $T=nl$ and consider
$$
      S=l\sum_{j=0}^{n-1}\max_{[jl,(j+1)l]}X_H .
$$
This is the supremum of centered Gaussian sums with one point selected per cell, and $\mathbf E S=T m(l)$. Each such sum has variance at most
$$
        n l^2\left(1+2\sum_{k\ge1}r((k-1)l)\right)
                      \le T(I+3l)
$$
by monotonicity. Since persistence requires $S\le0$, the lower tail in Gaussian supremum concentration gives
$$
        p(T)\le \exp\{-T m(l)^2/(2(I+3l))\}.
$$
Sending $n$ to infinity for each $H$ proves the desired lower bound.

## 3. Upper bound by a nearly constant mean shift

Nonnegative correlations imply $p(T+S)\ge p(T)p(S)$ by Gaussian association, so $\theta(H)\le-T^{-1}\log p(T)$ at every fixed $T$. Choose $T=H^{-1}$ and $A=4\log(1/H)$. Set $I_A=\int_{-A}^A r(t)dt=I(1+O(H^2))$. Put
$$
       V=\int_{-A}^{T+A}X_H(t)dt,\qquad
       b=\frac{m_H+4\sqrt{\log(1/H)}}{I_A}.
$$
Tilt by $\exp(-bV-b^2\mathbf E V^2/2)$. The covariance is unchanged and the mean on $[0,T]$ decreases by at least $b I_A$. Hence the tilted persistence probability $p_*$ is $1-O(H^7)$ by Borell on each of $\lceil T\rceil$ unit blocks. Relative entropy, projected onto the persistence indicator, yields
$$
       p_*\log(1/p(T))\le \tfrac12 b^2\mathbf E V^2+\log 2
                      \le \tfrac12 b^2(T+2A)I+\log 2 .
$$
Dividing by $T$ proves the upper bound with the stated error.

## 4. A ratio with fractional Slepian survival

For $0<H\le1/2$, let $S_H$ be the centered stationary Gaussian process of covariance $(1-|t|^{2H})_+$. Write $\theta_S(H)$ for its continuous zero-barrier survival rate, defined by the same negative-log limit as for $X_H$. This is the process in [Molchan (2012), §2.3, preprint Proposition 3](https://arxiv.org/pdf/1203.2446#page=5). For small $H$ he gives a lower bound of order $H^{-1}\log(1/H)$ and an upper bound of order $H^{-2}$. We obtain
$$
 \frac{\theta_S(H)}{\theta(H)}
   =\frac{\pi^2}{2}\big(1+O(\sqrt{H\log(1/H)})\big),
     \qquad \theta_S(H)\asymp H^{-2}.
$$

Indeed $S_H$ has a continuous version by the increment moments and its survival rate exists by association and the positive Gaussian small-ball probability after a downward shift. Such a shift is available on any compact interval by integrating the process over the interval enlarged by one unit on either side. Its covariance mass is exactly
$$
 I_S=2\int_0^1(1-t^{2H})\,dt=4H/(1+2H).
$$
On $[0,1]$ its increment variances are $2|t-s|^{2H}$. Consequently by (1) and the Sudakov–Fernique inequality in both directions its expected maximum is $(1+O(H))m_H$. Sections 2 and 3 apply verbatim with these replacements, since the covariance is nonnegative, nonincreasing on $[0,\infty)$ and has compact support. Thus $\theta_S(H)=m_H^2(1+O(\sqrt{H\log(1/H)}))/(2 I_S)$. Taking the ratio cancels the maximum. The proof uses no sharp numerical evaluation of $m_H$.

See the [source comparison](supporting/fractional/order-prior.md#additional-comparisons).

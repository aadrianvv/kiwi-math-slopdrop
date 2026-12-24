# From full flags to a superpolynomial gain on the universal face bound

For a centrally symmetric $d$-polytope $P$, let $s(P)$ count all nonempty faces, including $P$. The following lower bound approaches base $2$ from above; it is **not** a fixed-base $(2+\epsilon)^d$ bound, let alone Kalai's $3^d$ conjecture.

Put $D=d+1$, $S=s(P)+1$, and let $F(P)$ be the number of complete flags. For every integer $t\ge1$ with $q=2^t\ge D$, we prove the finite estimate
$$
 \log_2 S\ \ge\
 D+\frac{\log_2(F(P)/D!)+\sum_{j=0}^{D-1}\log_2(1-j/q)}{t}.
 \tag{1}
$$
In fact (1) holds without central symmetry.

Consequently, whenever $F(P)\ge c^d d!$ one has
$$
 \log_2 S\ge D+
 \frac{d\log_2 c-\log_2 D-D(D-1)/(2(q-D+1)\ln2)}{t}.
 \tag{2}
$$
For centrally symmetric $P$, using the [Winter flag–Mahler inequality, Corollary 2](https://arxiv.org/pdf/2610.09990#page=1) and the [Kuperberg lower bound](https://arxiv.org/abs/math/0610904) gives $c=\pi/2$. This gives unconditionally with these inputs
$$
      s(P)\ \ge\ 2^{\,d+(\log_2(\pi/2)-o(1))d/\log_2 d}.
$$
Using instead the [2026 sharp symmetric Mahler proof of OpenAI](https://github.com/openai/math/tree/main/preprints/The-symmetric-Mahler-conjecture-and-its-equality-cases-September-22-2026), one may take $c=2$, giving
$$
      s(P)\ \ge\ 2^{\,d+(1-o(1))d/\log_2 d}.
$$
These are two numerical applications of the same estimate, not separate results.

## 1. Complementary intervals

Let $Q$ be any interval of a polytope's face lattice, including its bottom and top. For every $x\in Q$,
$$
       |[\hat0,x]|\ |[x,\hat1]|\ \le\ |Q|.
 \tag{3}
$$
Indeed $y\mapsto(x\wedge y,x\vee y)$ is onto the product. For any proposed pair $a\le x\le b$, it suffices to find a complement to $x$ in $[a,b]$. Here is a short proof. For $x=a$ take $y=b$. Otherwise let $\mu$ be the Möbius function of the interval and, for $z\in[x,b]$, sum $\mu(a,y)$ over $y$ with $x\vee y=z$. The partial sum of these numbers over $z\le w$ for any $w\in[x,b]$ is $\sum_{a\le y\le w}\mu(a,y)=0$, since $w>a$. Thus each individual sum is zero. In particular there is a $y<b$ with $x\vee y=b$ if $x>a$, since $\mu(a,b)\ne0$ by the Eulerian property of face lattices. To ensure also $x\wedge y=a$, use the following standard strengthened argument.

Among $y$ with $x\vee y=b$, put
$$
       C(u)=\sum_{\substack{x\vee y=b\\ y\ge u}}\mu(u,y).
$$
For $a\le u\le x$ this is zero whenever $u<x$ by the same calculation with bottom $u$, and $C(x)=\mu(x,b)\ne0$. Since $\mu(u,y)=(-1)^{\operatorname{rk}u+\operatorname{rk}y}$, the numbers
$$
       B(v)=\sum_{\substack{x\vee y=b\\ x\wedge y=v}}
                           (-1)^{\operatorname{rk}y},\qquad a\le v\le x
$$
satisfy $\sum_{v\ge u}B(v)=(-1)^{\operatorname{rk}u}C(u)$. Möbius inversion in $[a,x]$ gives $B(a)=\mu(a,x)(-1)^{\operatorname{rk}x}\mu(x,b)\ne0$. Thus the required complement exists. Equivalently, one can use the classical fact that finite Eulerian lattices are relatively complemented.

## 2. Dyadic multichains

For any such interval $Q$, let $Z_Q(q)$ count multichains
$$
       \hat0=x_0\le x_1\le\cdots\le x_q=\hat1.
$$
For every integer $t\ge0$,
$$
       Z_Q(2^t)\le |Q|^t .
 \tag{4}
$$
At $t=0$ there is exactly one chain. Conditioning on the middle element and applying induction and (3),
$$
 Z_Q(2^t)
  =\sum_{x\in Q} Z_{[\hat0,x]}(2^{t-1}) Z_{[x,\hat1]}(2^{t-1})
  \ \le\ \sum_{x\in Q}\big(|[\hat0,x]|\ |[x,\hat1]|\big)^{t-1}
  \ \le\ |Q|^t .
$$
For the whole face lattice every complete flag, augmented by the empty face, has exactly $D$ strict steps. Placing these at any $D$ positions among $q$ yields distinct multichains: deleting repetitions recovers the flag, and the change positions are visible. Therefore
$$
       F(P)\binom{q}{D}\le Z_Q(q)\le S^t\qquad(q=2^t\ge D).
$$
Taking logarithms gives (1). In (2) we used $\ln(1-x)\ge-x/(1-x)$ on $0\le x<1$ and $D!=D\,d!$. This argument accounts for all finite-depth losses by the explicit product $\prod_{j<D}(1-j/q)$; there is no truncation hypothesis.

## 3. Application and scope

With the centre at zero, Winter's Corollary 2 states
$$
   \operatorname{vol}(P)\operatorname{vol}(P^\circ)
       \le \frac{2^d}{(d!)^2}F(P).
$$
Thus the lower bounds $\pi^d/d!$ or $4^d/d!$ for the volume product give precisely the constants claimed above. The flags in Winter's normalization run from a vertex through $P$; adjoining the empty face is a bijection. Take $t=\lceil\log_2(D\log_2 D)\rceil$ for $D\ge2$ in (2). The correction in its numerator is $O(D/\log D)$, while $t=(1+o(1))\log_2 d$. Dropping the empty face does not affect the stated asymptotics. In particular the improvement over $2^d$ is superpolynomial, though the extra term in the exponent is sublinear.

Kalai [explicitly asked about a fixed-base improvement](https://gilkalai.wordpress.com/2021/01/10/open-problem-session-of-huji-combsem-problem-5-gil-kalai-the-3%E1%B5%88-problem/) in reporting Nati's question. That stronger question is not answered here. The exact $3^d$ result of [Sanyal–Winter](https://arxiv.org/abs/2308.02909) concerns locally anti-blocking polytopes. The present bound has no such restriction.

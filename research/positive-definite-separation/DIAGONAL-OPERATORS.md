# Weak versus positive-definite separation under diagonal maps

**Research draft. Proposed proof, pending independent review.** Let $X=\ell_p$, $Y=\ell_q$ be real sequence spaces, $1\le p,q\le\infty$. At an infinite exponent one can take either $c_0$ or $\ell_\infty$ with the supremum norm. Suppose $T:X\to Y$ is a bounded diagonal map, $(Tx)_j=\alpha_j x_j$.

We consider the class $\mathcal{WP}$ of [Banaszczyk and Stegliński, *Positivity* **12** (2008), 241–268](https://doi.org/10.1007/s11117-007-2009-6). For every additive subgroup $G\subset X$ and $a\in X$ the required implication is:
* if $Ta$ is separated from $T(G)$ by a continuous positive-definite function on $Y$,
* then $a$ is separated from $G$ by a continuous character on $X$.

In the hypothesis one may normalize the function to have value one on $T(G)$ and a different value at $Ta$. In the conclusion the character is $e(f(x))$, $e(t)=\exp(2\pi i t)$, with $f\in X^*$, $f(G)\subset\mathbb Z$ and $f(a)\notin\mathbb Z$. Indeed a continuous character of a real normed vector space restricts to $t\mapsto e(t f(x))$ on each line $tx$; uniqueness makes $f$ linear and continuity at zero bounds $f$ on a ball by applying the character to all $tx$, $0\le t\le1$.

**Theorem.** Write $p'$ for the conjugate exponent. Then $T\in\mathcal{WP}$ if and only if the corresponding condition holds:
$$
\begin{array}{c|l}
\text{range} & \text{condition}\\ \hline
1\le p\le2 & \alpha\in\ell_q\\
2<p\le\infty,\ 2\le q\le\infty
&\alpha\in\ell_r,\quad 1/r=1/q+1/2-1/p\\
2<p\le\infty,\ 1\le q<2,\ q\ne p'
&\alpha\in\ell_{\min(q,p')}\\
2<p\le\infty,\ q=p'<2
&\displaystyle\sum_{\alpha_j\ne0}|\alpha_j|^q\log(e+1/|\alpha_j|)<\infty .
\end{array}
\tag{1}
$$
In the last expression $e$ without an argument denotes the base of natural logarithms. In particular on the critical line the ordinary $\ell_q$ condition is not enough.

**Scope and background.** The 2008 paper states a Hilbert-space characterization by Hilbert–Schmidt operators and treats diagonal operators in its §5; see also the authors' [2017 article](https://doi.org/10.4064/sm8559-10-2016). We make no claim of priority for their same-space cases. A direct full-text comparison with their §5 remains outstanding, so priority of the mixed cases is provisional. The sufficient direction is closely related to the classical theory of radonifying diagonal maps; see [Takahashi (1985), §4, Corollary 4.2 and reference [8]](https://doi.org/10.14492/hokmj/1381757692). The issue in the necessary direction is that the separation implication only asks for **one** character: failure of a general probability representation alone does not exhibit a subgroup witnessing failure. We give explicit subgroup constructions for all of (1), in particular the logarithm on the mixed line. Our proof does not require an infinite-dimensional Bochner theorem.

## 1. Sufficiency by probing finite-dimensional marginals

Let $\varphi$ be a normalized continuous positive-definite function on $Y$. Its restrictions to the initial coordinate spaces are characteristic functions by the ordinary finite-dimensional Bochner theorem. By uniqueness the probability measures are consistent. Thus there is a random sequence $\xi=(\xi_j)$, by the countable product extension theorem, with
$$
\varphi(y)=\mathbb E\,e\Big(\sum_j \xi_jy_j\Big)
\qquad\text{for finitely supported } y .
$$
We prove under (1) that $\alpha\xi\in\ell_{p'}$ almost surely, with the usual bounded-sequence interpretation for $p'=\infty$.

Use independent real variables $Z_j$, independent also of $\xi$, with a common characteristic function $\psi$ satisfying
$$
|\psi(t)|\le\exp(-c\min(1,|t|^u)).
\tag{2}
$$
For $u=2$ use the uniform law on $[-1,1]$. For $1\le u<2$ use a density proportional to $(1+|z|)^{-1-u}$. Indeed for small $|t|$ integrate $1-\cos(2\pi tz)$ on $[1/(4|t|),1/(2|t|)]$ to get a lower bound $c_u|t|^u$, and $\psi$ is real and positive near zero. Away from zero use continuity, strict modulus less than one, and decay at infinity.

Suppose deterministic weights $\beta_j$ satisfy $\|\beta Z\|_q<\infty$ almost surely, as a numerical norm even if $Y=c_0$. For $s\downarrow0$,
$$
\sup_N \mathbb E_Z[1-\operatorname{Re}\varphi(s(\beta Z)_{\le N})]\longrightarrow0.
$$
Here the subscript denotes truncation: the assertion follows by continuity at zero, the common bound $s\|\beta Z\|_q$ and domination. By (2) the expectation is at least
$$
\mathbb E_\xi\left[1-\exp\left(-c\sum_{j\le N}\min(1,|s\beta_j\xi_j|^u)\right)\right].
$$
If $\beta\xi\notin\ell_u$ the sum tends to infinity for every $s>0$. Taking $N\to\infty$ and then $s\downarrow0$ therefore proves $\beta\xi\in\ell_u$ almost surely.

* For $p\le2$, take $u=2$ and $\beta=\alpha$ and use $\ell_2\subseteq\ell_{p'}$.
* For $p>2$, $q\ge2$, put $1/b=1/2-1/p$. Factor $\alpha=\beta\gamma$ with $\beta\in\ell_q$, $\gamma\in\ell_b$, possible by (1) using powers $r/q,r/b$ of $|\alpha|$ and inserting signs (use $\beta=1$ for $q=\infty$). Take $u=2$ and apply Hölder.
* For $p>2$, $q<2$ take $u=p'$ and $\beta=\alpha$. For $0<t\le1$, splitting the density integral at $1$ and $1/t$ gives
  $$
  \mathbb E\min(1,|tZ_1|^q)\le C_{u,q}
  \begin{cases}
  t^{\min(q,u)},&q\ne u,\\
  t^q\log(e+1/t),&q=u.
  \end{cases}
  $$
  Thus $\sum_j\min(1,|\alpha_j Z_j|^q)<\infty$ almost surely, which suffices.

Under these conditions $Tx$ is the norm limit of its finite truncations for each $x\in X$: for $q=\infty$ either $p<\infty$ or (1) gives $\alpha_j\to0$. Hence
$$
\varphi(Tx)=\mathbb E\,e(f_\xi(x)),\qquad f_\xi(x)=\sum_j\alpha_j\xi_j x_j .
$$
The series defines a bounded linear functional almost surely, including for $X=\ell_\infty$ since then $\alpha\xi\in\ell_1$.

If $\varphi|_{T(G)}=1$, each $g\in G$ separately has $f_\xi(g)\in\mathbb Z$ almost surely. To avoid an uncountable intersection, the range of $f_\xi$ is in a separable normed space when $p>1$ (namely the embedded $\ell_{p'}$), so the open sets $\{f:f(g)\notin\mathbb Z\}$ have a countable subcover of their union. For $p=1$, take a countable dense subset of $G$ instead. Thus $f_\xi(G)\subset\mathbb Z$ simultaneously almost surely. A value $\varphi(Ta)\ne1$ now supplies a separating character.

## 2. Gluing finite obstructions

It suffices to build, arbitrarily far out in the coordinates, finite blocks with arbitrarily large parameter $R$, having the following properties. On such a block write $D$ for the corresponding finite diagonal map.
There are a compactly supported **finite** probability distribution on row vectors $v$, a point $a$ in the finite input space and a closed additive subgroup $H$ such that
$$
\begin{aligned}
&v D H\subset\mathbb Z,\qquad v D a\in 1/2+\mathbb Z\quad\text{for every row in the support},\\
&f(H)\subset\mathbb Z,\ f(a)\notin\mathbb Z
\quad\Longrightarrow\quad\|f\|_{p'}\ge 1,\\
&1-\mathbb E_v\cos(2\pi v y)\le C(\|y\|_q/R)^\eta\qquad\text{for all }y,
\end{aligned}
\tag{3}
$$
with fixed $C,\eta>0$ depending at most on $p,q$. We omit zero diagonal coordinates in building blocks.

Choose successive disjoint blocks with $R_i\ge 2^{2i}$. Embed the inputs by zero extension in $X$; put $b_i=2^{-i}a_i$ and let $G$ be generated by all $2^{-i}H_i$ and all $b_i-b_1$. Then
$$
\Phi(y)=\prod_{i\ge1}\mathbb E_{v_i}\cos(2\pi\,2^i v_i y_{(i)})
$$
is a normalized continuous positive-definite function on $Y$, where $y_{(i)}$ denotes restriction to the block. Indeed (3) gives uniform convergence on bounded sets by summable errors, and every finite product is a characteristic function. Each block character is integral on the corresponding rescaled subgroup image and has phase a half-turn at $Tb_i$; hence $\Phi|_{T(G)}=1$ and $\Phi(Tb_1)=-1$.

A separating functional $f\in X^*$ would have all $f(b_i)$ equal modulo one to the same nonintegral number. Consequently $2^{-i} f|_{(i)}$ annihilates $H_i$ modulo one but does not take an integer value at $a_i$, so $\|f\|\ge2^i$ for every $i$. This uses only the norms of finite restrictions, even on $\ell_\infty$. It is impossible.

In the constructions below take $H=\{x:Dx\text{ pairs integrally with every }v\}$. When the rows $vD$ are independent, every functional integral on $H$ is an integer combination of them: it vanishes on their joint kernel and the row map is onto. We also use the same conclusion for a full lattice of rows, by lattice biduality.

## 3. The two ordinary obstructions

**Coordinate test.** If $q<\infty$ and $\alpha\notin\ell_q$, take $R=\|\alpha\|_q$ on a block. Use rows $v_j=e_j^t/\alpha_j$ with probabilities $|\alpha_j|^q/R^q$ and input $a=(1/2,\ldots,1/2)$. The row map on the input is the identity. For $q\le2$ use $1-\cos(2\pi t)\le C|t|^q$; for $q\ge2$ use the second moment, bounded by the $q$th moment to power $2/q$. This proves (3) with $\eta=\min(q,2)$.

**Sign test.** For $p>2$ put $1/s=\max(0,1/2-1/q)$ and $1/r=1/p'-1/s$. Use all sign patterns $v=(\epsilon_j d_j)$ with equal probabilities, where $d_j>0$ satisfy
$$
\|\alpha d\|_{p'}=1,\qquad
\|d\|_s=1/R,\quad R=\|\alpha\|_r .
$$
This is the equality case of Hölder on the finite block (for $s=\infty$ use constant weights). Choose $a$ supported at the first coordinate with $\alpha_1d_1a_1=1/2$. The rows $vD$ generate the full lattice of vectors $(\alpha_j d_j k_j)$ for which the integers $k_j$ all agree modulo two: subtract sign patterns differing at one place and use the all-positive one. Thus any functional integral on $H$ but nonintegral at $a$ has every $k_j$ odd, giving norm at least one. Finally $\mathbb E(vy)^2=\|dy\|_2^2\le\|d\|_s^2\|y\|_q^2$. This proves (3) when $\alpha\notin\ell_r$.

The two tests suffice for every case of (1) except $q=p'<2$ with $\alpha\in\ell_q$.

## 4. A signed matrix at the critical exponent

Fix $1\le q<2$. For all sufficiently large $N=4^d$ there is an $N$ by $2N$ real matrix $U=(I_N\mid M)$ such that
$$
\begin{aligned}
\|z^t U\|_q&\ge c_q(\log N)^{1/q}\qquad(0\ne z\in\mathbb Z^N),\\
\sum_{i=1}^N \min(1,|(Uy)_i|^2)&\le C_q\|y\|_q^q\qquad(y\in\mathbb R^{2N}).
\end{aligned}
\tag{4}
$$

Use the field of order $2^d=\sqrt N$. Index the rows of $M$ by the lines $y=ax+b$ and the columns by the affine points $(x,y)$ over this field. For every power of two $m$ with $N^{1/4}\le m\le \sqrt N/2$ take disjoint sets $D_m$ of field elements of cardinality $m$; they fit since the sum of sizes is less than $\sqrt N$. Use the incidences for which $x-a\in D_m$, with entries of magnitude $m^{-1/q}$ and independent random signs. Others are zero. In each layer $m$ there are exactly $m$ entries in each row and in each column. Any two distinct rows meet in at most one occupied column.

For the first inequality of (4), if $\#\operatorname{supp}z\ge\log N$ use the identity block. Otherwise select a nonzero row coefficient. In each layer of this row at most $\log N$ of the entries are affected by other active rows. The unshared entries contribute at least $(m-\log N)/m\ge1/2$ to the $q$th power of the norm in that layer. There are $\gg\log N$ layers.

For the second inequality put $\chi(t)=\min(1,t^2)$. First, for a **fixed** column vector $x$ the independent row sums satisfy
$$
\begin{aligned}
\mathbb E\sum_i\chi((Mx)_i)
&\le\sum_i\min\left(1,\sum_j |M_{ij}|^2x_j^2\right)\\
&\le\sum_j\sum_m m\min(1,m^{-2/q}x_j^2)
\le C_q\sum_j|x_j|^q .
\end{aligned}
\tag{5}
$$
The last inequality splits the dyadic sum at $m=|x_j|^q$ and uses $1-2/q<0$. By row independence and $e^t\le1+(e-1)t$ on $[0,1]$,
$$
\mathbb P\left\{\sum_i\chi((Mx)_i)>K S\right\}
\le \exp\big(((e-1)C_q-K)S\big)
\quad (\|x\|_q^q\le S).
$$

Let $L=(\log N)^{1/q}$. For $\log N\le S\le 2N$, the number of integer vectors $w$ with $\|w\|_q^q\le S$ and all nonzero coordinates of magnitude at least $L$ is at most $\exp(C S)$: at most $S/\log N$ positions are used, each with at most $4N+1$ possible values. Summing the preceding probability bound over these vectors and over dyadic $S$ starting at $\log N$ and ending on first reaching $N$, we find that with probability tending to one
$$
\sum_i\chi((Mw)_i)\le C'_q\|w\|_q^q
\tag{6}
$$
simultaneously for every such integer vector. For norm power above $N$ it is automatic.

We also have with probability tending to one
$$
\|M\|_{2\to2}\le C_q(\log N)\,N^{-(2/q-1)/8}.
\tag{7}
$$
Here is an elementary verification. The sum of squares in any row or column is at most $\sigma^2=C_q N^{-(2/q-1)/4}$. For the symmetric dilation with off-diagonal blocks $M,M^t$ the expected trace of the $2k$th power is at most $2N(2k)^{2k}\sigma^{2k}$. Indeed a contributing closed walk must traverse every undirected edge at least twice, by independent signs. There are at most $(2k)^{2k}$ vertex equality patterns. For a fixed pattern retain two factors on each edge of its vertex-discovery tree, and bound all remaining factors by $\sigma$. Summing from the leaves of the tree costs at most $\sigma^2$ per edge, and the root has $2N$ choices. Markov with $k=\lceil\log(2N)\rceil$ and threshold $8k\sigma$ proves (7).

Fix a signing satisfying both (6) and (7). For arbitrary $x$, retain coordinates $|x_j|\ge2L$ and round these toward zero to integers, setting the others to zero to obtain $w$. Then $\|w\|_q^q\le\|x\|_q^q$, $\|x-w\|_\infty\le2L$, and $|x_j-w_j|\le |x_j|$. In particular
$$
\sum_i\chi((M(x-w))_i)
\le\|M\|_{2\to2}^2(2L)^{2-q}\|x\|_q^q
\le C_q''\|x\|_q^q.
$$
Combining with (6) via $\chi(s+t)\le2\chi(s)+2\chi(t)$ and using $\chi(s)\le |s|^q$ for the identity block gives (4). All these estimates allow $q=1$.

## 5. Assembling the logarithmic obstruction

Suppose $q=p'<2$, $\alpha\in\ell_q$, and the last sum of (1) diverges. Split a tail into dyadic classes
$$
J_j=\{k:2^{-j-1}<|\alpha_k|\le2^{-j}\},\qquad m_j=|J_j|,
\quad j\ge1.
$$
Then $\sum_j j\,2^{-jq}m_j=\infty$. Classes with $m_j\le 2^{jq/2}$ have summable contribution. On each remaining sufficiently large class take $2N_j$ coordinates, where $N_j$ is the largest power of four at most $m_j/2$. Thus $N_j\gg m_j$ and $\log N_j\gg_q j$.

Within one such class write $N=N_j$, $\beta=2^{-j-1}$. Use the $N$ rows of
$$
V=\frac{U}{c_q\beta(\log N)^{1/q}}
$$
with $c_q$ as in (4). The rows of $VD$ are independent, and every nonzero integral combination has $\ell_{p'}$ norm at least one, by (4) and $|\alpha_k|\ge\beta$ on the class. There is an input $a$ satisfying $VDa=\frac12\mathbf1$ by surjectivity. Also, writing $R_j^q=N\beta^q\log N$, the uniform row law satisfies
$$
1-\mathbb E_v\cos(2\pi v y)
\le\frac{C}{N}\sum_i\chi((Vy)_i)
\le C_q\frac{\|y\|_q^q}{R_j^q},
$$
by applying (4) to the scaled **input**.

Finally $\sum R_j^q=\infty$. Choose a finite union of these blocks, concatenate their inputs and use their row laws with probabilities proportional to $R_j^q$, each row extended by zero outside its own block. The integral row lower bound persists on the disjoint union, while the last estimate sums to (3) with $R^q=\sum R_j^q$ and $\eta=q$. This works beyond every prescribed finite set of coordinates. Gluing proves necessity on the critical line and completes the theorem. $\square$

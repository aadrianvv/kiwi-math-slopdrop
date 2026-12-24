# A linear interval for $n+2$ forms in every $n\ge6$

This extends the [six-variable linear-interval argument](froberg-six-eight-linear-offset.md). We use its §§4–6 (finite interpolation and coefficient degree lemma), with the precise comparison below; none of the six-variable Koszul estimates are needed.

**Theorem.** For $n\ge6$, $d\ge100$, the quotient by $n+2$ general forms of degree $d$ in $n$ variables over a field of characteristic zero has the conjectured Fröberg Hilbert function through degree
$$
     \left\lfloor
       \frac{(n+2)(d-1)+2+(d-3)/(2n^2+n-6)}3
     \right\rfloor .
$$
For each fixed $n$, this goes a linear number of degrees past the last degree of agreement for powers. Only one generator needs to vary away from a power. It is not a full-series claim.

## 1. Rank reduction in all dimensions

Work over $\mathbb C$ as in the six-variable proof. Use $S=\mathbb C[X_0,\dots,X_{n-1}]$ with dual variables $Y_j$. Put
$$
   a=3t-(n+2)d+n,\quad s=t-d,\quad m=s-a,\qquad
   E_t=[z^t]\frac{(1-z^d)^{n+2}}{(1-z)^n}.
$$
For now suppose $0\le a\le(d-3)/(2n^2+n-6)$. Thus $m\ge0$. In particular $t<n(d-1)/2$: after multiplying by six this follows from $(n-4)d>n+2a$. For smaller degrees with $a<0$, agreement of the power ideal with $E_t$ follows from [Boij–Lundqvist, Theorem 3.1 and Lemma 3.3](https://arxiv.org/pdf/2608.22823#page=6).

For general linear forms $v_i$, $0\le i\le n+1$, put
$$
    B=S/(v_1^d,\dots,v_{n+1}^d),\qquad
    K=\ker(v_0^d:B_s\to B_t),\quad C=\operatorname{coker}(v_0^d:B_s\to B_t).
$$
For any degree up to $t$, both $B$ and the generic quotient by $n+1$ degree-$d$ forms have the **signed** coefficients of $(1-z^d)^{n+1}/(1-z)^n$. Indeed the first $n$ forms are a regular sequence, and multiplication by the last is injective in the required degrees of their quotient: this holds on the monomial complete intersection with last form a general linear form to the $d$th power by strong Lefschetz, since target degrees are below its midpoint. The corresponding maximal ranks persist generically. Thus $\dim B_t-\dim B_s=E_t$, and for any extra last generator, the generic $n+1$ case gives a lower bound $E_t$ by dimensions alone.

The power formula [ibid., (3.1)] applies, since both their odd terminal $(n+1)(d-1)/2$ and even terminal $\lfloor n(n+2)(d-1)/(2(n+1))\rfloor$ reach the required integer degrees. Its upper binomial argument minus $n-1$ is
$$
          t+r(a-t)-kd .
$$
In row $r=0$ the allowed indices already give all terms of $E_t$ since $t<nd$. In row $r=1$ only $k=0$ contributes as $a<d$; at $r\ge2$ the argument difference is at most $2a-t<0$. Consequently
$$
       \dim C=E_t+L,\qquad \dim K=L=\binom{a+n-1}{n-1}.
$$
As in §1 of the six-variable proof, it suffices to have rank at least $L$ in the map
$$
       C^*\to S_d^*,\qquad \Lambda\mapsto k(\partial)\Lambda
$$
for every $0\ne k\in K$. The incidence argument then gives a generator making $B_s\to B_t$ injective. This supplies the upper bound $E_t$ in every desired degree by openness. For smaller degrees use the power specialization. All finitely many rank conditions hold simultaneously on a nonempty open subset, both for the restricted family and the generic family. There is no truncation issue: signed coefficients attained simultaneously by a standard graded quotient must be nonnegative throughout the interval, and if a zero occurs all subsequent attained coefficients vanish as well.

## 2. Chart, residue and the shifted determinant

The chart of §2 works with $n+1$ parameters $\tau_i$ and basis $b_0,\dots,b_n$. In detail, use the algebra modulo $\prod_{i=1}^{n+1}(T-\tau_i)$, with $b_j=T^j-e_1T^{j-1}+\cdots+(-1)^j e_j$ in terms of its elementary symmetric functions ($b_0=1$). The projection sends $b_0,\dots,b_{n-1}$ to $X_0,\dots,X_{n-1}$ and $b_n$ to zero. Since $Tb_n=(-1)^n e_{n+1}$, the projection kills $T^{-1}$ for nonzero distinct parameters. For $p=b_0+\sum_{j=1}^{n-1}u_j b_j$, $p_i=p(\tau_i)$, set
$$
 L_u(w)=\prod_i(1-w\tau_i p_i)\,\pi\left(\frac{p}{1-wTp}\right),\qquad
 R(u)=[w^m]\prod_i(1-w\tau_i p_i)^{-(s+1)} L_u(w)^t.
$$
The degree-$n$ term in $L_u(w)$ disappears by $\pi(T^{-1})=0$. As before $L_0(w)=\sum_{j=0}^{n-1}w^jX_j$, $v_0=X_0$, $v_i=L_0(1/\tau_i)$. The moving parameters $1/(\tau_i p_i)$ still give the same fixed projective points $[v_i]$ by evaluation idempotents. Since
$$
      (m+1)+(n+1)(s+1)=(n-1)t+2,
$$
the residue proof is unchanged. The $L$ candidates in $K$ are
$$
           X_0^{-d}[u^\alpha]R(u),\qquad
           \alpha\in\mathbb N^{n-1},\quad |\alpha|\le a .
$$
They have polynomial coefficients in $\tau$ and the same collision formula (3) through $j=n-1$.

For the witnesses in $C^*$ take
$$
 b=(2n+1)a,\quad e=\left\lceil\frac{a+2+(n-1)b}{2}\right\rceil,\quad
 M=s+1-3e,\qquad N=d-1-b .
$$
In particular
$$
 e\ge33a+1,\quad e>b,\quad
 2e+(2n-6)a\le(2n^2+n-6)a+3\le d .
$$
Thus $N\ge e$ and $M\ge1$ (use $3s=(n-1)d-n+a$ and $3e\le3d/2$).

Choose a set $J$ of $n-6$ of the $n+1$ nonzero labels. For $1\le j\le5$ let $H_j$ be the linear form in dual coordinates whose restriction to $L_0(w)$ is
$$
                 w^j\prod_{i\in J}(1-\tau_i w).
$$
This has degree at most $n-1$. Put $\Delta_\tau=\det(H_{i+j+1})_{0\le i,j\le2}$. The determinant vanishes to order at least three at $[v_0]$ and at all labels in $J$, where every entry vanishes. At the seven remaining points it has order at least two by rank one. At the collision it tends to precisely $\Delta'=\det(Y_{i+j+1})_{0\le i,j\le2}$.

As in §3 take $M+N$ hyperplanes through $n-1$ points apiece, omitting three labels each, with zero omitted $N$ times. The omission capacities at other labels are $N$ in $J$ and $N-e$ on the ordinary seven. The required count fits:
$$
       3M+2N\le(n+1)N-7e\quad\Longleftrightarrow\quad a+2+(n-1)b\le2e .
$$
Assign integral counts within capacities, concatenate stubs by label, and distribute cyclically, as no count exceeds $M+N$. Normalize each hyperplane on the curve by the polynomial with the prescribed roots as before. Their product $B_\tau$ tends to $Y_0^N Y_1^M$. Thus for every dual form $Z$ of degree $b$,
$$
 \Lambda_\tau(Z)=B_\tau\Delta_\tau^e Z\in C^*,\qquad
 \Lambda_0(Z)=Y_0^N Y_1^M(\Delta')^e Z .
$$
Indeed degree is $t$, and multiplicities at the extra labels in $J$ are at least $M+3e=s+1$, at ordinary ones at least $M+e+2e=s+1$.

## 3. Independence of all additional parameters

Use $n_{\rm out}$ below for the letter $n$ denoting a residual output degree in §§4–7 of the six-variable proof. The number of variables here remains $n$.

At the collision, perform the same triangular parameter change by series inversion modulo $T^n$. Thus the $X_j$ coefficient of $L_u$ is the $T^j$ coefficient of
$$
      \frac1{1-(w+\xi)T-\sum_{j=2}^{n-1}b'_jT^j}.
$$
The $\xi$ coefficient again supplies the nonzero factor $\binom{m+h_1}{h_1}$ and replaces $[w^m]$ by $[w^{m+h_1}]$, with the series thereafter evaluated at $\xi=0$. Consider any nonzero weight-homogeneous jet combination, and choose the lexicographically **least**
$$
          (h_{n-1},\dots,h_4)=(c_{n-1},\dots,c_4)
$$
in its support. The remaining indices $h_1,i=h_2,j=h_3$ satisfy $R=h_1+2i+3j$ fixed, $0\le R\le3a$. Put $C_0=\sum_{j=4}^{n-1}c_j$.

Take all integer parameters $p_j\in[a,2a]$ independently for $4\le j\le n-1$, with $P=\sum p_j$. As in (5), take $\ell\in[10a,11a],\ r\in[0,a],\ \rho\in[2a,5a]$. Use
$$
 Z=Y_0^{b-f}\left(\prod_{j=4}^{n-1}Y_j^{p_j}\right)
   Y_1^{\ell-2\rho}Y_2^{\rho-2r}(Y_1Y_3-Y_2^2)^r,
       \qquad f=P+\ell-\rho\le 2(n-4)a+9a=b.
$$
The lexicographic upper bound on the output exponents, read in order $Y_{n-1},\ldots,Y_4$, is
$$
                \big(p_j+e\,\mathbf 1_{j=5}-c_j\big)_{j=n-1,\ldots,4}.        \tag{A}
$$
In fact the highest exponent of the next parameter $b'_j$ can be supplied only through shifts in $Y_q$, $q\ge j$, with the $Y_j$ shift containing $b'_j$ to degree one with coefficient one. Starting at the largest index, reaching the displayed exponent requires exactly $c_j$ shifts at each index, all used to supply $b'_j$ itself. Thus no shift already used at a higher index is available. For $j>5$ the determinant is independent of that coordinate; at $j=5$ its leading coefficient is $(Y_1Y_3-Y_2^2)^e$ in the $e$th power, independent of $Y_4$. This proves (A) by descent: if a jet first differs from the chosen tuple at some index, it requires **more** shifts there and cannot reach (A). On (A) only the selected jets contribute, with the common nonzero factor
$$
                 \prod_{j=4}^{n-1}\binom{p_j+e\mathbf 1_{j=5}}{c_j}.
$$

Formula (6) is unchanged because the witness has $Y_0$ exponent $d-1-f$ and remaining degree $s+1+f$. On (A) one is left with exactly (7), with the same $A,B,u,\sigma$ and the replacements
$$
 \begin{split}
   n_{\rm out}&=e+h',\qquad O=2e+h'+P-C_0,\\
   D_0&=d+2e-C_0-1-\ell,\qquad Z_*=-d-a+C_0+R .
 \end{split}
$$
Here $O$ is the total degree outside $Y_0$. For any target layer $h\in[a,2a]$, throughout $h'\le h$ with $n_{\rm out}\ge0$,
$$
          1+f\le e\le O\le2e+2a+2(n-4)a\le d .
$$
Thus the factorial identity applies on every layer in question, and $d+O-1-f=D_0+\rho+h'$. In particular (8) is the same falling-factor multiplier, and at $\rho_*=k-D_0-h$ its companion in (9) is still $\rho_*+2e-\sigma=Z_*+k-(h-h')$. The argument in §5 cancels all lower layers, producing exactly (10) at layer $h$.

There $6a+1\le\sigma\le11a+1\le n_{\rm out}$, $0\le v=h-r+j\le3a$ and $g=e+r-j\ge32a+1$ for each falling-factor index $j$ of (10). The coefficient lemma in §6 shows that the normalized row polynomial in $D$ has degree exactly $h-r+p$, with $p$ fixed across the $r$ choices. This gives $a+1$ independent images on that layer. Taking the least surviving layer first gives another factor $a+1$. The $\ell$ choices have distinct residual weights on the same tuple (A), giving a third factor $a+1$. Finally **all** $(a+1)^{n-4}$ choices of the $p_j$ give distinct tuples (A). Taking the greatest tuple in any putative nonzero relation first proves independence across them, for rank at least
$$
               (a+1)^{n-1}\ge \binom{a+n-1}{n-1}=L .
$$
The same least-output-weight argument as in §7 extends this to arbitrary nonzero jet combinations, since the inputs used for interpolation are weight-homogeneous and so is the fixed factor of $\Lambda_0$.

## 4. Return to general parameters

All candidate coefficients and witnesses are polynomial in $\tau$. By compactness on the complex unit sphere of jet coefficients and closedness of the bad rank condition, the uniform rank lower bound persists near the collision. General $n+2$ points in projective $(n-1)$-space lie on a rational normal curve (see [Boij–Lundqvist, §2](https://arxiv.org/pdf/2608.22823#page=3)). Projective equivalence and reparametrization therefore put them in the slice $0,1/\tau_1,\dots,1/\tau_{n+1}$, so the open power ranks of §1 hold for a Zariski dense set of parameters, including choices sufficiently near the collision. The $L$ candidates are then linearly independent in $B_s$, since a vanishing class annihilates every witness. They form a basis of $K$. Their verified rank bound is thus the required one for all $0\ne k\in K$, completing the proof.

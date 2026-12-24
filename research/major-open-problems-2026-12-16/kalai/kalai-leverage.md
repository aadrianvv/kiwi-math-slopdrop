# A log-free leverage criterion for Kalai's face inequality

**Theorem.** Let $A\in\mathbb R^{r\times n}$ have full row rank, and write
\[
 Q=[-1,1]^n\cap\ker A,\qquad
 h_i=a_i^\top(AA^\top)^{-1}a_i,\qquad h=\max_i h_i ,
\]
where $a_i$ are the columns of $A$. If $h\le 1/2048$, then the number of nonempty faces including the body satisfies
\[
                         s(Q)\ge 3^n \exp(-4r/5).
\]
In particular $s(Q)>3^{n-r}$ for $r>0$. No general position or restriction on degeneracies is assumed. This is a sufficient condition, not the whole $3^d$ conjecture. For $r=0$ the result is trivial. The proof has been independently reviewed; the novelty screen is preliminary, with [hyperplane sections](https://hexagonmath.org/pdf/2611.01416v1#page=16) as a distinct prior scope. In particular, the two-point reverse hypercontractive and volume-sampling tools are standard in substance. The main step here is their combination with the ternary face encoding, quantization and a small expected inverse-frame error, not an asserted new hypercontractive inequality.

Premultiply by $(AA^\top)^{-1/2}$ and henceforth use $A,a_i$ for the normalized matrix and columns. Now $AA^\top=I$, $\|a_i\|^2=h_i$, $\sum h_i=r$. Put $S=\sum h_i^2\le rh$. A uniformly random cube face is chosen by independent uniform states $+1,-1,0$ for each coordinate, with 0 meaning **free**, i.e. belonging to the open interval $(-1,1)$ in the relative interior. The fraction $s(Q)/3^n$ is the probability this relative interior meets $\ker A$: intersection with the subspace gives a bijection from these ambient faces to nonempty section faces, by the unique minimal ambient face at a relative interior point of each section face.

## 1. Random marked coordinates and signed pairs

Mark coordinates independently with probability $p=1/4$, writing $F$ for the marked set, $R=[n]\setminus F$ and $\mathbb P$ for the law of $F$. Every marked coordinate is free. On $R$ generate two strings $\sigma,\tau$ of fair signs with independent coordinate pairs and correlation $-7/9$ within each pair. Use the ternary states $(\sigma_i-\tau_i)/2$ on $R$. Each sign state has probability $(3/4)(4/9)=1/3$ and zero has probability $1/3$ also, independently across coordinates.

Let
\[
 B=A_FA_F^\top,\qquad C=A_F^\top B^{-1}A_R
\]
whenever $B$ is invertible. For a sign string $\sigma$ let $Y(\sigma)$ be the integer vector obtained from $C\sigma$ by applying $y\mapsto\lfloor(y+1)/2\rfloor$ componentwise. If $Y(\sigma)=Y(\tau)$, the coordinates
\[
       x_R=(\sigma-\tau)/2,\qquad x_F=-C(\sigma-\tau)/2
\]
give a point of $\ker A$ in the prescribed relative interior. Indeed the bins are half-open of length 2, so every coordinate of $x_F$ has absolute value strictly less than one. Unmarked zeros take the valid interior value zero. We will lower bound this matching event, ignoring singular masks.

## 2. The elementary reverse inequality

For subsets $D,E$ of a uniform sign cube, with uniform measure $\mu$, the coupled sign strings above satisfy
\[
        \Pr(\sigma\in D,\tau\in E)\ge\mu(D)^{9/2}\mu(E)^{9/2}.       \tag{3}
\]
Changing $\tau$ to $-\tau$ and $E$ to $-E$ reduces this to correlation $7/9$. For completeness, induct on the number of coordinates, the empty cube being immediate. Conditional on the first two signs, apply the lower bound to the corresponding slices. With $q=9/2$, normalize the two slice probabilities for each set by their mean, giving pairs $1\pm s$ and $1\pm t$ (zero mean is trivial). Define
\[
 a(s)=\frac{(1+s)^q+(1-s)^q}{2},\qquad
 b(s)=\frac{(1+s)^q-(1-s)^q}{2}.
\]
The normalized lower bound is $a(s)a(t)+(7/9)b(s)b(t)$. It is at least one: indeed
\[
 a(s)^2-\frac79 b(s)^2=
  \frac89(1-s^2)^{9/2}+\frac{(1+s)^9+(1-s)^9}{18}\ \ge 1
\]
by the tangent bound at zero in $s^2$ for the first term and the constant and quadratic terms of the second. Now use $ac-|bd|\ge\sqrt{(a^2-b^2)(c^2-d^2)}$ when $a\ge |b|$, $c\ge |d|$, with the odd terms scaled by $\sqrt{7/9}$. This proves (3).

Write $H_F$ for the entropy of $Y(\sigma)$ under uniform $\sigma$ in natural logarithms. Apply (3) to each bin cell twice. If its masses are $q_y$, the conditional probability of a match is at least
\[
           \sum_y q_y^9 = E_{y\sim q}[\exp(8\log q_y)]
                                \ge\exp(-8H_F).                  \tag{4}
\]

## 3. Mask law tilted by volume

Use the new probability law $\mathbb Q$ with density $L(F)=\det B/p^r$ relative to $\mathbb P$. It is normalized by Cauchy–Binet: $\det B=\sum_{|I|=r,\, I\subseteq F}\det(A_I)^2$ and $\sum_{|I|=r}\det(A_I)^2=1$. In particular $\mathbb Q$ gives no weight to singular masks.

Equivalently choose a basis $I$ with weights $\det(A_I)^2$ and include it in $F$, sampling all remaining coordinates independently with probability $p$. The probability $i\in I$ is $h_i$, by applying Cauchy–Binet to $I_r+t a_i a_i^\top$ and comparing the linear coefficient in its determinant $1+t h_i$. Thus
\[
 E_{\mathbb Q}\operatorname{tr} B=pr+(1-p) S,\qquad
 E_{\mathbb Q}\log L\le (p^{-1}-1) S=3S                         \tag{5}
\]
by $\log\det(B/p)\le\operatorname{tr}(B/p)-r$.

Moreover
\[
 E_{\mathbb Q}\operatorname{tr} B^{-1}
 \le p^{-r}E_{\mathbb P}\operatorname{tr}\operatorname{adj} B
 =r/p .
\]
Indeed on invertible masks the adjugate identity gives equality inside the sum; on singular masks all principal minors are nonnegative, so adding their contributions is safe. Each of the $r$ principal minors of size $r-1$ has expectation $p^{r-1}$ by Cauchy–Binet on the corresponding row-deleted matrix with orthonormal rows (including the empty minor if $r=1$).

Consequently, with $v_i$ the squared norm of row $i$ of $C$ for $i\in F$,
\[
 E_{\mathbb Q}\sum_{i\in F}v_i
   =E_{\mathbb Q}\operatorname{tr}(B^{-1}-I)\le3r ,
\]
since $A_RA_R^\top=I-B$. Subtract the matrix $4 A_F^\top A_R$ from $C$ and denote the row norms of the difference by $b_i$. Since $\|A_R\|_{\rm op}\le1$,
\[
 E_{\mathbb Q}\sum_{i\in F} b_i^2
 \le E_{\mathbb Q}\operatorname{tr}(B^{-1}-8I+16 B)\le12S.       \tag{6}
\]

## 4. Entropy cost and conclusion

For a centered Rademacher sum $Z$ with coefficient vector of squared norm $v$, set $Y=\lfloor(Z+1)/2\rfloor$. We use
\[
                 H(Y)\le4v,\qquad H(Y)\le v/1000
                            \text{ if }v\le1/32.               \tag{7}
\]
The case $v=0$ is immediate. For $a>0$, comparison with the mass function proportional to $e^{-a j^2}$ gives
\[
 H(Y)\le a E Y^2+\log\left(\sum_{j\in\mathbb Z}e^{-aj^2}\right).
\]
If $v\ge1/8$, use $a=2$, $|Y|\le |Z|$ and $\log(1+2e^{-2}/(1-e^{-6}))<1/4$. Otherwise take $a=1/(2v)\ge4$. The usual exponential moment bound $\cosh x\le e^{x^2/2}$ gives $\Pr(|Y|\ge k)\le2e^{-a(2k-1)^2}$ for integers $k\ge1$. Therefore $E Y^2\le 2e^{-a}/(1-e^{-a})^2$ by summing the odd increments of squares and using \((2k-1)^2\ge 2k-1\), and the log term is at most $2e^{-a}/(1-e^{-a})$. This gives $H(Y)/v\le5a(a+1)e^{-a}$, decreasing for $a\ge4$, less than 4 there and less than $1/1000$ for $a\ge16$.

Each row of $4A_F^\top A_R$ has norm at most $4\sqrt h\le(1/\sqrt{32})/2$. Thus a row with $v_i>1/32$ satisfies $\sqrt{v_i}\le2 b_i$. By entropy subadditivity, (6) and (7),
\[
             E_{\mathbb Q} H_F
               \le \tfrac1{1000}E_{\mathbb Q}\sum v_i+
                                      16 E_{\mathbb Q}\sum b_i^2
               \le 3r/1000+192S .
\]
Using (4), changing measure only on invertible masks, and applying Jensen under $\mathbb Q$, we obtain
\[
 \frac{s(Q)}{3^n}\ge
 E_{\mathbb Q}\!\left[e^{-8H_F}/L\right]
 \ge \exp(-8 E_{\mathbb Q}H_F-E_{\mathbb Q}\log L)
 \ge \exp\left(-\frac{24}{1000}r-1539S\right)
 \ge e^{-4r/5}.
\]
The last inequality uses $S\le r/2048$. This gives a rank-independent leverage threshold without any union bound over the dimensions or coordinates.

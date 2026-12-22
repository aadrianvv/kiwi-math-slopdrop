# Symmetric mean-simplex inclusion: dimensions four and five

This supplements $\texttt{sylvester-symmetric-inclusion.md}$, using its $F,G$ and absolute cofactors $|a_i|$ of $d+1$ independent points. The same strict counterexample to inclusion monotonicity of the **first** mean volume exists for unconditional bodies in both dimensions $4,5$. The dimension-five pair can be arbitrarily close to the cube; the dimension-four construction is near the cylinder $[-1,1]\times B_2^3$, with $B_2^3$ the unit Euclidean ball in $\mathbb R^3$. No claim about dimension three.

The companion's bound $F\ge c_{d+1}G(0)$ comes from conditioning the signs of the absolute cofactors on their sum, replacing the absolute value of each signed sum by the conditional mean times its sign (and using zero on balanced sign patterns). We quantify the surplus. Throughout $G=G_K(0)$.

### Dimension five

For $K=[-1,1]^5$ the balanced signs have probability $20/64$; conditional on balance the first two are opposite with probability $3/5$. Averaging over a swap of these two gives a lower bound $\big||a_0|-|a_1|\big|$ by the triangle inequality. Given the four other columns, $|a_0|,|a_1|$ are independent copies of the absolute projection onto their common cofactor vector $h$ (the normal with cofactor magnitude). Almost surely at least two coordinates of $h$ are nonzero, by absolute continuity. The absolute projection then has a nonincreasing density on $[0,\infty)$ by convolution of symmetric uniform densities; it is not uniform because the density tends to zero at the positive endpoint of its support.

Such a variable is a mixture $L U$, $U$ uniform on $[0,1]$ independent of a nonconstant positive random length $L$, by integrating the indicator functions of the density superlevels with the respective lengths as weights. For independent copies, Jensen gives $\mathbb E|LU-L'U'|>(\mathbb E L)\mathbb E|U-U'|=\tfrac23\mathbb E(LU)$; the inequality is strict since for $U,U'$ in a small common interval near $1/2$ the signed difference has both signs with positive conditional probabilities. Consequently
$$
 F>\left(c_6+\frac{20}{64}\frac35\frac23\right)G
   =\left(\frac{15}8+\frac18\right)G=2G.
$$

### Dimension four

Let $K=[-1,1]\times B_2^3$. Sort the five absolute cofactors as $a\ge b\ge c\ge d'\ge e$, let $S$ be their sum, $D$ the sum of their ten pairwise absolute differences, and $P=\sum_{i<j}(2|a_i|+2|a_j|-S)_+$. Then
$$
 D-S=2(2a+2b-S)+(2a+2c-S)-2e\le 2P.
$$
For sign words with sum $+1$, the two negative labels form a uniform pair, so the exact surplus over the conditional mean bound is $2P/10$. The same holds for sign sum $-1$. Thus
$$
 F\ge\frac{15}8G+\frac{20}{32}\frac{2}{10}\mathbb E P
   =\frac{15}8G+\frac18\mathbb E P.
$$
As $\mathbb E S=5G$, it suffices to show $\mathbb E D>7G$.

Let $h=(h_1,h_\perp)$ be the cofactor vector of three independent columns, independent of $X,X'$ uniform on $K$. Write
$$
 A(h)=\mathbb E_X|h\cdot X|,\qquad
 B(h)=\mathbb E_{X,X'}|h\cdot(X+X')|.
$$
By $\big||u|-|v|\big|=|u+v|+|u-v|-|u|-|v|$ and symmetry,
$$
 \mathbb E D=20\,\mathbb E_h(B(h)-A(h)),\qquad \mathbb E_h A(h)=G.
$$
Define $T(h)=\partial_\lambda A(h_1,\lambda h_\perp)|_{\lambda=1}$. Then $\mathbb E_h T(h)=3G/4$: scaling the three tangential rows of a random determinant by $\lambda$ multiplies the absolute determinant by $\lambda^3$, and the derivative is the sum of four equal-expectation terms from scaling just one column, each of expectation $\mathbb E_h T(h)$. Differentiation passes through expectation by boundedness and almost-sure nonsingularity.

We claim
$$
 B(h)\ge \tfrac43 A(h)+\tfrac1{40}T(h).
$$
By homogeneity take $|h_\perp|=1$ and write $u=|h_1|$ (the case $h_\perp=0$ gives equality). Then $T=A-uA'$. The projection law is that of $uU+V$, where $U$ is uniform on $[-1,1]$ and $V$ independent with density $3(1-v^2)/4$ on $[-1,1]$. Thus $|V|$ has density $3(1-t^2)/2$ on $[0,1]$ and $|V+V'|$ has density $3(2-t)^3(t^2+6t+4)/80$ on $[0,2]$ by convolution. For fixed $t\ge0$, the functions $\mathbb E|uU+t|$ and $\mathbb E|u(U+U')+t|$ equal $u/2+t^2/(2u)$ for $t\le u$, respectively $2u/3+t^2/(2u)-t^3/(12u^2)$ for $t\le 2u$, and equal $t$ beyond those ranges. Integrating gives
$$
\begin{array}{c|c|c}
 &A&B\\\hline
 0\le u\le1 &(15+10u^2-u^4)/40&(162+126u^2-42u^4+18u^5-u^7)/315\\
 u\ge1 &(5u^2+1)/(10u)&(210u^3+63u-10)/(315u^2).
\end{array}
$$
For $u\ge1$, the difference $B-4A/3-T/40$ is $(777u-400)/(12600u^2)>0$. For $0\le u<1$, put $v=u/(1-u)$. The same difference times $100800(1+v)^7$ is
$$
 495+3465v+17745v^2+54075v^3+80556v^4+58848v^5+20928v^6+3016v^7>0.
$$
This proves the claim. Consequently
$$
 \frac{\mathbb E_h B(h)}{G}\ge\frac43+\frac{3}{160}=\frac{649}{480}>\frac{27}{20},
$$
proving $\mathbb E D>7G$, hence $F>2G$.

### Conclusion

Both bodies have $G_K(e_1)=2G$ by the cylinder identity of the companion. Apply its cap argument unchanged, first approximating the four-dimensional cylinder by $\{(s,w):|s|^p+\|w\|_2^p\le1\}$, and the five-dimensional cube by its $\ell_p$ balls. Strict convexity and unconditionality hold for $1<p<\infty$ in both approximations. The normalized deficit at the base center persists and yields the required strict opposite monotonicity.

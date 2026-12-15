# Almost regularity above half density

A companion to [DENSE](DENSE.md) and [CUTOFF](CUTOFF.md). The finite polynomial sign checks are given in [HALF-REPLAY](HALF-REPLAY.md).

**Theorem.** Fix any $p_0>1/2$. There is an $n_0(p_0)$ such that for every $n\ge n_0(p_0)$ and every integer $m\le\binom n2$ with $2m/n\ge p_0 n$, **every** simple graph maximizing the number of spanning trees among graphs with those $n,m$ has maximum and minimum degrees differing by at most one.

The cutoff in order is not effective. No conclusion is drawn at $p_0=1/2$ or at densities tending to $1/2$ without a fixed margin. This is a further partial result on the same almost-regularity question as DENSE, not a characterization of the optimizers.

The key additional comparison reroutes one unit of degree through a second edge. The two resulting upper bounds have different defects. A weighted sum, expanded near the clique on the lower-degree vertex's complement neighborhood, can be bounded using just six edge sums.

## 1. Limiting conventions and the spectral window

Take a sequence of counterexamples of growing order; retain $t=d+1$ with $d=2m/n$, $A$ the complement adjacency matrix, $T=A/t$, $H=(I+T)^{-1}$ and $K_{ij}=\langle u_i,H u_j\rangle$ with $u_i=A\mathbf e_i$ and
$$
             \langle f,g\rangle =\frac1t\sum_i f_i g_i,\qquad
             \int f=\langle f,\mathbf1\rangle .
$$
DENSE §§2–3 give degrees $d+O(1)$, a spectral gap of order $n$ for the original Laplacian, and the inverse expansion (4) there.

Pass to a subsequence with $(n-t)/t\to\rho\le1/p_0-1<1$. By CUTOFF we need only treat $2/3\le\rho<1$. Put
$$
          a=\frac1{1+\rho},\quad p=\rho a,\quad
          r=1-\rho,\quad \kappa=1-2p=ar.
$$
In particular $T\mathbf1=\rho\mathbf1+o(1)$ and $H\mathbf1=a\mathbf1+o(1)$. We use $o(1)$ for errors tending to zero along the subsequence. **In identities and inequalities between bounded scalar expressions, and between vectors in the normalized norm, we henceforth suppress such errors** except when discussing uniformity or pointwise estimates. This is equivalent to taking limits of the finitely many bounded scalar expressions after a further subsequence. The operators used below have bounded norms, so the convention is stable under their application. It never requires replacing a finite matrix by a graph limit.

The proof of CUTOFF §§1–3, up to and including the score comparison
$$
 \phi(1-\rho)\le \phi(-\beta)+
       \phi\big(\sqrt{\rho(1-\rho)-\beta^2}\big),\qquad
 \phi(z)=\log(1+z)-z+z^2/2,
$$
works unchanged for each fixed $\rho\in[2/3,1)$. Indeed the comparisons use the second construction there; its two edge types have positive limiting densities, and the residual removed degree $(1-\rho)t+o(t)$ is below half the residual order. All logarithms stay away from their singularity, and the square budget exceeds $\rho^2$ since $\phi(1-\rho)>0$. Here $-\beta$ is the limiting smallest eigenvalue of $T$. In particular $\beta\le\sqrt{\rho r}$. We can use
$$
      -bI\le T\le\rho I,\quad aI\le H\le(1-b)^{-1}I,
      \quad b=7/25\ \text{throughout},\qquad
      b=9/40\ \text{also if }\rho\ge19/20 .
 \tag{1}
$$
For the latter use $\sqrt{1/20}<9/40$. For the former suppose $\beta\ge7/25$. On each interval $r\in[l/60,h/60]$ from the following triples,
$$
      (l,h,j)=(0,9,222),(9,12,286),(12,15,331),
                    (15,18,363),(18,20,380),
$$
the square root in the score comparison is less than $j/1000$. With $F_k(z)=\sum_{i=3}^k(-1)^{i+1}z^i/i$, each triple satisfies
$F_7(j/1000)+F_7(-7/25)<F_8(l/60)$. The log series and monotonicity of $\phi$ contradict the comparison. The replay includes these rational checks.

Choose vertices $x,y$ with degree gap $d_x-d_y\ge2$ and put $u=u_x$, $v=u_y$, $w=v-u$. Write $R,B,C,D$ for the four classes on which $(u,v)$ respectively equal $(0,1),(1,0),(1,1),(0,0)$. We also denote their indicator vectors by the same letters. Their limiting masses, after taking a subsequence, are
$$
        (\alpha,\alpha,\gamma,\delta)
          =(\alpha,\alpha,\rho-\alpha,1-\alpha).
$$
By DENSE §§3–4 we may assume $0<\alpha\le\rho$. Put
$$
          S=R+C=v,\qquad F=B+D=\mathbf1-v,\qquad
          P=H-aI,\quad e_x=\langle u,Pu\rangle,\quad e_y=\langle v,Pv\rangle .
$$
Thus $K_{xx}=p+e_x$, $K_{yy}=p+e_y$ and $P$ is positive semidefinite in the limiting sense.

## 2. Two exchange inequalities

### 2.1 The single exchange

DENSE (6) and its centering give, with $U_0=2R+\alpha(u+v)-2\alpha\mathbf1$,
$$
  \frac{\langle w,H U_0\rangle}{\alpha}\le1,
  \qquad\text{equivalently}\qquad
  \kappa-e_x+e_y+\frac2\alpha\langle w,PR\rangle\le0 .
 \tag{2}
$$

### 2.2 A pointwise choice of intermediate vertex

Write $S_i$ for the complement neighborhood of vertex $i$. Suppose $i,j$ vary along the sequence and $|S_i\setminus S_j|/t$ stays bounded below by a positive constant. Outside any bounded set of forbidden vertices there is a $b_*\in S_i\setminus S_j$ with
$$
                         K_{ib_*}-K_{jb_*}\le p+o(1).
 \tag{3}
$$
Indeed put $w'=u_i-u_j$, $h=H w'$. These vectors are uniformly bounded entrywise: for $h$ use its bounded normalized norm and $h=w'-Th$, with bounded row functionals of $T$. Also $\int h=o(1)$ by near regularity. Let $m_*$ be the largest value of $h$ on the indicated allowed set, and $g=(h-m_*\mathbf1)_+$. With $L_G$ the original graph Laplacian, $L_G h/t=w'+o(1)$ in normalized norm by $L_G+J_{\rm all}=\operatorname{diag}(d_i+1)+A$, where $J_{\rm all}$ is the all-ones matrix. Hence
$$
            \langle g,L_G g/t\rangle\le
            \langle g,L_G h/t\rangle\le o(1).
$$
The first inequality follows edge by edge from monotone one-Lipschitz truncation; the last holds since positive contributions from $w'$ occur only at the bounded forbidden set. The spectral gap and the fact that $g$ vanishes on a set of positive limiting mass give $\|g\|=o(1)$. Thus $Th\le\rho m_*\mathbf1+o(1)$ **uniformly** by nonnegativity and the row bounds. At a maximizing allowed vertex $b_*$ we have $1=h_{b_*}+(Th)_{b_*}$, so $m_*\ge a-o(1)$. Since $K_{ib_*}-K_{jb_*}=(THw')_{b_*}=1-m_*$, (3) follows.

### 2.3 Rerouting the degree transfer

Choose $z$ in the original neighborhood of $x$ and $j$ in $S_y$, each outside $\{x,y\}$. When $z=j$ this is the single exchange, giving
$$
                   1\le K_{xx}-K_{yy}+2(K_{yj}-K_{xz})+o(1).
 \tag{4}
$$
When $z\in D$, $j\in R\cup C$, we claim
$$
                  1\le K_{xx}-K_{yy}+2(K_{yj}-K_{xz})+2p+o(1)
 \tag{5}
$$
uniformly over these choices.

In fact, if $b_*\in S_z\setminus S_j$ is outside $\{x,y,z,j\}$, remove the two original edges $xz,jb_*$ and add the two nonedges $yj,zb_*$. For this five-vertex change the determinant comparison gives
$$
          1\le d_x-d_y-1\le K_{xx}-K_{yy}
                 +2(K_{yj}-K_{xz}+K_{zb_*}-K_{jb_*})+o(1).
$$
To see the constant explicitly, let $\Delta$ denote the Laplacian change, $B_0=(L_G+J_{\rm all})^{-1}$. The changed determinant is positive for large order by the spectral bound. Optimality gives
$$
  0\ge t^2\operatorname{tr}(B_0\Delta)
            -\tfrac{t^2}2\operatorname{tr}(B_0\Delta B_0\Delta)+o(1).
$$
The Taylor error is uniform by bounded rank and $\|B_0\|_{\rm op}=O(n^{-1})$. By DENSE (4) the first term is $d_x-d_y+K_{yy}-K_{xx}+4+2(K_{xz}+K_{jb_*}-K_{yj}-K_{zb_*})+o(1)$, and the subtracted term is $\operatorname{tr}(\Delta^2)/2+o(1)=5+o(1)$ using the entrywise expansion on the bounded support. This proves the displayed comparison.

For (5), if uniformity failed take a violating subsequence with $|S_z\setminus S_j|/t$ converging. A positive limit allows (3) for the pair $z,j$. At limit zero the two columns differ in normalized norm by $o(1)$ since their sums differ by $O(1)$. All corresponding differences of $K$ entries are then uniformly $o(1)$. If $j\in R$ use (4) with both choices equal to $j$, replacing $K_{xj}$ by $K_{xz}+o(1)$. If $j\in C$ there must be an allowed $b_*$: otherwise $j$ has at least two more complement neighbors than $z$ since $j$ sees both $x,y$ in the complement, $z$ sees neither, and the mutual $zj$ contribution cancels. Such a degree gap between near-identical columns contradicts DENSE (5), whose right side tends to zero for any legal single exchange of that pair. With an allowed $b_*$ the displayed two-edge comparison now proves (5).

Average (4)–(5) by coupling the uniform choices of $z$ and $j$. The former set has normalized size $1+o(1)$, the latter $\rho+o(1)$. Couple every eligible $z\in R$ to itself, possible since $\rho<1$ and these vertices are also eligible $j$; the remaining first choices are in $D$. Thus (5) incurs its extra $2p$ on mass $\delta+o(1)$ only. As $(K_{yi})_i=THv$ and $(K_{xi})_i=THu$, the respective averages of $K_{yj},K_{xz}$ are
$$
     \frac{\langle v,THv\rangle}{\rho}=p-\frac{e_y}\rho,\qquad
     \langle\mathbf1-u,THu\rangle=e_x ,
$$
using $TH=I-H$. Consequently
$$
                  \kappa-2p\delta+e_x+(1+2/\rho)e_y\le0 .
 \tag{6}
$$

## 3. Eliminating smaller exclusive classes by (2)

We give the sign certificates precisely; §6 explains their elementary verification.

For $0<\alpha\le1/5$ use CUTOFF (11), with its denominator taken at $\rho=1$ and $b=7/25$. The denominator is nondecreasing in $\rho$ there. For $c=5/4$, $P_0=(1+c)^2+1-\alpha^2$, $N_0=(1-c)^2+1-\alpha^2$, $J_0=(c+2-\alpha)^2+(c-\alpha)^2$, the required positive polynomial is
$$
 2P_0^2-(2c+\tfrac{25}{18}N_0)(4P_0-(1-\alpha)J_0).
 \tag{7}
$$
It gives $\langle w,H U_0\rangle/\alpha>1$.

For the following two closed rectangles use the indicated spectral parameter from (1):
$$
\begin{array}{c|c|c}
\alpha&\rho& b\\ \hline
[1/5,2/3]&[2/3,1]&7/25\\
[1/5,37/50]&[19/20,1]&9/40
\end{array}
$$
Set $c=3/2$, $V_0=(cw+U_0)/2,\ Y_0=(cw-U_0)/2$ and take the class-constant test
$$
               f=(3/2-9\alpha/10,-13/20,-9\alpha/20,-2\alpha/5).
$$
Write $M_0=(1+\rho)(1-b)$. Completing a square for $V_0$ and taking the secant upper bound for $(1+x)^{-1}$ on $[-b,\rho]$ for $Y_0$ gives
$$
\begin{aligned}
 c M_0\langle w,H U_0\rangle
 &\ge M_0(2\langle V_0,f\rangle-\|f\|^2-\langle f,Tf\rangle)\\
 &\qquad -(1+\rho-b)\|Y_0\|^2+\langle Y_0,T Y_0\rangle .
\end{aligned}
$$
Let $m_i$ be the four masses in order $R,B,C,D$, and $k_{ij}=Y_{0,i}Y_{0,j}-M_0 f_i f_j$, using class values here. Define prices
$$
 b_B=k_{BB},\qquad b_C=2k_{BC}-b_B,\qquad
 b_R=2k_{RC}-b_C,\qquad b_D=2k_{RD}-b_R .
$$
For each unordered pair of classes including diagonal pairs set $g_{ij}=k_{ij}-(b_i+b_j)/2$. Four vanish identically. Each ordered mass of complement edges from class $i$ to class $j$ is between zero and $m_i m_j$, and its row sums are $\rho m_i$. Subtracting the prices reduces strict positivity of the previous lower bound minus $cM_0\alpha$ to the following $2^6$ sufficient checks per rectangle:
$$
 -cM_0\alpha+\sum_i m_i\big[M_0(2V_{0,i}f_i-f_i^2)
 -(1+\rho-b)Y_{0,i}^2+\rho b_i\big]
 +\sum_{i\le j}\epsilon_{ij}(2-{\bf1}_{i=j})m_i m_j g_{ij}>0
 \tag{8}
$$
for every binary choice on the six remaining pairs. These checks contradict (2).

## 4. The coupled inequality near large exclusive classes

It remains to take $0<\delta\le1/3$, $0<r\le\delta$, subject to the coverage in §5. Put $q=\gamma+\delta$, $l=C-D$. We use capital $C,D$ both for classes and their indicators as before; no other vector is denoted by these letters. For $0<s<\alpha$ combine (2) and (6) with weights $\alpha/2,(\alpha-s)/2$. The result is $Q\le0$, where
$$
 Q=\alpha\kappa-\alpha p\delta+s(p\delta-\kappa/2)
   -\tfrac{s}{2}P_{ll}+(2+(\alpha-s)/p)P_{vv}
     -(1-s)P_{lv}-2P_{Cv}+P_{lC}.
 \tag{9}
$$
Here $P_{ij}=\langle i,Pj\rangle$ for vector subscripts. This uses $u+v=\mathbf1+l$, $w=2v-l-\mathbf1$ and $R=v-C$.

### 4.1 Three residual columns

Write
$$
 k=\rho v-Tv,\qquad z=\gamma v-TC,\qquad y'=TD-\delta F,
 \qquad X=(k,z,y').
$$
All three columns are nonnegative on $S$ and nonpositive on $F$ in the limiting convention. For example $k$ on $S$ is the missing mass to $S$, and on $F$ the negative of the mass to $S$. Pointwise signs and bounds on masses used below hold up to uniform $o(1)$ by the class sizes and near regularity. Define
$$
 (E,U,V,W,J,K)=
  \left(\int_S k,\ \int_C k,\ -\int_D k,\ \int_C z,\ \int_C y',\ -\int_D y'\right).
$$
These are respectively the missing ordered $SS$ mass, the cross $CF$ and $SD$ masses, missing $CC$ mass, cross $CD$ mass, and missing $DD$ mass. Symmetry and the row sums give
$$
 \int_S X=(E,U,V),\quad \int_F X=(-E,-U,-V-r\delta),\quad
 \int_C X=(U,W,J),\quad \int_D X=(-V,-J,-K).
 \tag{10}
$$

Use the positive multiplier $L=(1+\rho)^2\rho$, and set
$$
\begin{aligned}
 A_1&=\rho(2+(1-s)q+2\gamma+\gamma q-sq^2/2)
                  +(\alpha-s)(1+\rho),\\
 B_1&=(1+\rho)\rho(3-s+(1-s)q+\gamma),\\
 C_1&=(1+\rho)\rho(1-s+\gamma-sq),\\
 M&=\begin{pmatrix}
 A_1&-B_1/2&-C_1/2\\
 -B_1/2&L(1-s/2)&L(1-s)/2\\
 -C_1/2&L(1-s)/2&-Ls/2
 \end{pmatrix}.
\end{aligned}
$$
Then
$$
\begin{aligned}
 LQ={}&(1+\rho)\rho\delta(\alpha r+s\gamma+s\delta r/2)
   +A_1 E-B_1 U-C_1 V\\
 &\quad +L[(1-s/2)W+(1-s)J-sK/2]
   +\sum_{i,j=1}^3 M_{ij}\langle X_i,H X_j\rangle .
\end{aligned}                                                     \tag{11}
$$

Here are details to check the identity. Put $Z=z+y'-a q k$, $Z_C=z-a\gamma k$. Directly
$$
 Hv=av+aHk,\quad HC=C-a\gamma v+H Z_C,\quad
 Hl=l-a\gamma v+a\delta F+H Z .
$$
Thus, writing $(i,j)_H=\langle i,Hj\rangle$,
$$
\begin{aligned}
 P_{vv}&=a^2(E+(k,k)_H),\\
 P_{lv}&=a(U+V-aqE)+a(Z,k)_H,\\
 P_{Cv}&=a(U-a\gamma E)+a(Z_C,k)_H,\\
 P_{ll}&=p q-a(\gamma^2+\delta^2)+W+2J+K
      -2a q(U+V)-a\delta^2 r+a^2q^2 E+(Z,Z)_H,\\
 P_{lC}&=p\gamma-a\gamma^2+W+J
      -a\gamma(U+V)-a q U+a^2\gamma q E+(Z,Z_C)_H .
\end{aligned}
$$
Substitution in (9) gives (11).

### 4.2 Bounding the remainder by a linear expression

Take $\xi=7/10$, $N=(0,\xi,-1)^T$ and
$$
       \Delta=A_1(M_{22}+2\xi M_{23}+\xi^2 M_{33})
                    -(M_{12}+\xi M_{13})^2 .
$$
Our certificates give $A_1>0,\ \Delta>0,\ -\det M>0$. Then
$M+\ell NN^T$ is positive semidefinite for $\ell=-\det M/\Delta$: its restriction to $N^\perp$ is positive definite by the first two signs in basis $(1,0,0),(0,1,\xi)$, and its determinant is $\det M+\ell\Delta=0$.

For a parameter $h>0$ specified in §5, use three test columns $Y=C f^T-D t_*^T$ where
$$
             f=(h\delta,0,0)^T,\qquad t_*=(h\delta,0,h\delta)^T .
$$
For three-component vectors abbreviate $[i,j]=i^T M j$. Expanding $X=(I+T)Y+Z_*$ in the last sum in (11) and using (10) gives a lower bound
$$
\begin{aligned}
 &2[f,(U,W,J)^T]+2[t_*,(V,J,K)^T]\\
 &\quad-[f,f]\,(\gamma+\gamma^2-W)
       -[t_*,t_*]\,(\delta+\delta^2-K)+2[f,t_*]J
       -\tfrac{25}{18}\ell\|Z_*N\|^2 .
\end{aligned}                                                     \tag{12}
$$
Indeed, the exact residual is $\sum M_{ij}\langle Z_{*,i},H Z_{*,j}\rangle\ge-\ell\langle Z_*N,H Z_*N\rangle$, by the positive semidefinite comparison and positivity of $H$. Then use (1).

Let $A_*=1+h\delta$. A usable linear bound $\|Z_*N\|^2\le\mathcal E$ is
$$
\begin{aligned}
 \mathcal E={}&2\xi^2\delta U+A_*^2\delta(2V+r\delta)\\
 &+2h\delta[\xi(\delta U+J)-A_*(\delta(V+r\delta)+K)]\\
 &+h^2\delta^2(\delta+3\delta^2)
       -2\delta A_*\xi(2U+V-E-W-J).
\end{aligned}                                                     \tag{13}
$$
To verify, $Z_*N=\xi z-A_*y'-h\delta(D+\delta F)$. The last summand of this vector is supported on $F$, giving the second and the square term of the third line in (13). For the remaining square put $u_1=|z|$, $u_2=|y'|$, both at most $\delta$. Cauchy–Schwarz applied to $\xi{\bf1}_{[0,u_1]}-A_*{\bf1}_{[0,u_2]}$ on $[0,\delta]$ gives
$$
   (\xi z-A_*y')^2\le
      \delta[\xi^2 u_1+A_*^2 u_2-2\xi A_*\min(u_1,u_2)] .
$$
On $R$, $u_1,u_2\le k$: the missing mass to $C$ is bounded by the missing mass to $S$, and the mass to $D$ by the mass to $F$. Thus the integral of the minimum is at least $\int_R(u_1+u_2-k)=2U+V-E-W-J$. This proves (13).

## 5. Linear constraints and the remaining sign tests

Form the affine function of the six masses obtained by taking the right side of (11), replacing its last sum by (12), using (13), and multiplying by $\Delta$. Write it as
$$
                \mathcal B+\Lambda(E,U,V,W,J)+k_0K .
$$
Equivalently, multiply the first terms of (11) and (12) by $\Delta$ and add $(25/18)\det M\cdot\mathcal E$. The function is a lower bound on $\Delta L Q$. We show it is positive, contradicting (9).

The masses are nonnegative and satisfy
$$
          2U-W\le E,\quad U+V-J\le E,\quad
          W\le U,\quad J\le\min(U,V),\qquad
          K\le\min(\delta^2,V+r\delta).
 \tag{14}
$$
Indeed the first inequality counts missing $SS$ mass involving $C$, and the second counts $SF$ mass involving $C$ or $D$. For the last use $K=-\int_D y'\le-\int_F y'$.

The cone in the first five coordinates is generated by these eight rows:
$$
\begin{array}{rrrrr}
2&0&0&0&0\\
2&0&2&0&0\\
2&1&0&0&0\\
2&1&1&0&0\\
2&1&1&0&1\\
2&1&2&0&1\\
2&2&0&2&0\\
2&2&2&2&2
\end{array}
$$
For a direct check, if $E=0$ the five coordinates are zero. Normalize otherwise to $E=1$. Then $0\le U\le1$, $\max(0,2U-1)\le W\le U$, $0\le J\le U$, $J\le V\le1-U+J$. For fixed $U$ take the interval endpoints for $W,J,V-J$ independently. Each such choice is piecewise affine in $U$ with only possible interior break at $1/2$. At $U=1/2$ the points with $W=1/2$ are interpolations between $U=0$ and $U=1$ using upper $W$ throughout. The remaining endpoints are exactly the displayed rows divided by two.

Use these three parameter domains and corresponding rational tests:
$$
\begin{array}{c|c|c|c}
 \delta&r&s&h\\ \hline
 (0,1/10]&[0,\delta]&3/10&13/20\\
 [1/10,13/50]&[0,\delta]&3/10&1/2\\
 [13/50,1/3]&[1/20,\delta]&1/5&3/10
\end{array}
$$
Together with §3 these cover all required parameters. In particular if $\delta\ge13/50$ and $r\le1/20$, then $\alpha\le37/50$ and $\rho\ge19/20$. The use of $r=0$ in sign checks is only a polynomial endpoint, not a graph-theoretic assertion. Each listed $s$ satisfies $0<s<\alpha$.

In each of these three domains the 18 strictly positive expressions checked are
$$
\begin{array}{ll}
 A_1,\ \Delta,\ -\det M; & \mathcal B,\quad \mathcal B+r\delta k_0;\\
 \Lambda(w_*) & \text{for each of the eight rows }w_*;\\
 V_*(\mathcal B+\delta^2 k_0)+\delta\gamma\Lambda(w_*)
   &\text{for each row with third coordinate } V_*>0 .
\end{array}                                                       \tag{15}
$$
To see sufficiency, take $\eta$ to be the minimum of $\Lambda(w_*)/V_*$ over those five rows. The cone then gives $\Lambda(E,U,V,W,J)\ge\eta V$, with $\eta>0$. By (14) the affine lower bound is at least
$$
             \mathcal B+k_0K+\eta\max(0,K-r\delta),
          \qquad 0\le K\le\delta^2 .
$$
This piecewise linear function is positive at $0,r\delta,\delta^2$ by (15), since $\delta^2-r\delta=\delta\gamma$. This completes the contradiction apart from the sign checks.

## 6. Verifying all polynomial signs

The companion [exact replay](HALF-REPLAY.md) uses the rational polynomial ring in two variables. Its function for (7) uses $\alpha=x/5$. For (8) it maps $x,y\in[0,1]$ affinely onto the two coordinates of each rectangle. For (15) it sets $\delta=l+(h_0-l)x$ for the indicated interval endpoints and $r=r_{\min}+(\delta-r_{\min})y$, with $r_{\min}$ the indicated lower endpoint. In the first coupled domain $x=0$ is not required.

For a polynomial $G(x,y)=\sum g_{ij}x^i y^j$ of bidegrees $m,n$, the script checks that every coefficient
$$
      c_{ab}=\sum_{i\le a,\ j\le b} g_{ij}
                    \binom{m-i}{a-i}\binom{n-j}{b-j}
$$
is nonnegative. Indeed
$$
 G(x,y)=\sum_{a,b} c_{ab}x^a(1-x)^{m-a}y^b(1-y)^{n-b}.
$$
The four corner coefficients are checked strictly positive. For the mass tests on the first coupled domain a common power of $x$ is first removed, and only the two corner coefficients with $a=m$ need be strictly positive. This certifies strict positivity for **every** $x>0$ including $y=0,1$; the removed power is positive there as well. Thus there is no inference from a finite grid to the near-one regime. There is also no demand for uniform slack as $\rho\to1$: for the graph sequence the limit satisfies $\delta\ge1-\rho>0$ because $p_0>1/2$ is fixed.

The tally is one sign in (7), $2\cdot64$ in (8), and $3\cdot18$ in (15), totaling 183. The five rational log bounds in §1 are separate. The replay certifies these arithmetic statements, not the comparison or exchange arguments, the reduction to these polynomials, or any finite-order enumeration.

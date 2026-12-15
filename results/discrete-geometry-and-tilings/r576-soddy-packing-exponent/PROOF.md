# A flux bound for the three-dimensional Apollonian sphere packing

**Theorem.** Let five mutually tangent disjoint oriented balls in three dimensions consist of the exterior of the unit sphere and four interior balls. Starting with these, generate all Descartes configurations by replacing any one member by the other solution tangent to the remaining four. Count each resulting interior ball **once**, with radius $r$. Then
$$
                              \sum r^{\,5/2-10^{-8}}<\infty .
\tag{1}
$$
In particular the packing exponent is **strictly below** $5/2$. So too is the upper Minkowski dimension of the residual set in the closed unit ball, and hence its Hausdorff dimension. The proof uses a finite rational sign certificate, included below.

This is an upper bound, not a determination of the exponent. [Boyd (1971), Theorem 1 and table of bounds](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/2E5541C00D7CE76D146174B0524D0B26/S0008414X0005327Xa.pdf/div-class-title-on-the-exponent-of-an-osculatory-packing-div.pdf#page=6) gives a general osculatory bound $\beta_3=(3+\sqrt7)/2$. The specific packing and its polyspherical coordinates are classical, from [Boyd (1973)](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/4FA4574BC1C1C24E9DACDBCCC51A48B9/S0008414X0005032Xa.pdf/the-osculatory-packing-of-a-three-dimensional-sphere.pdf), abbreviated B73. Boyd's [1974 (15)](https://msp.org/pjm/1974/50-2/pjm-v50-n2-p04-s.pdf) gives a heuristic estimate. [Borkovec, de Paris and Peikert (1994)](https://doi.org/10.1142/S0218348X94000739) report a numerical estimate near $2.4739465$. Neither extrapolation is used. This is **not** the planar disk packing, whose exponent is around $1.306$.

## 1. Individual balls rather than words

B73, §§2–4, especially (12)–(17), (20), (22) and (29), gives a convenient reduction. Write $b=(b_1,\ldots,b_5)$ for the original signed curvatures, with $b_1=-1$, $b_i\ge1$ for $i>1$. Then $3\sum b_i^2=(\sum b_i)^2$. The original balls have coordinate columns $e_i$; each replacement sends its column to the sum of the other four columns minus the column itself. We may keep the replacement in the same place as noted in B73. The resulting column $a$ determines the ball, with signed curvature $a\cdot b$. Thus the set of columns is the union $\mathcal A$ of the five orbits of the $e_i$ under the involutions
$$
             (S_i a)_i=-a_i,\qquad
             (S_i a)_j=a_j+a_i\quad(j\ne i).
\tag{2}
$$
Indeed replacement in slot $i$ means right multiplying the column matrix by $S_i$, so individual columns are arbitrary words applied to the basis vectors. We sum over this **set**, not over words or over configurations containing a ball.

Write $H=\sum a_i$. The integers $a_i$ satisfy $2\sum a_i^2-H^2=1$ by (2); $H$ remains odd and positive. For the latter, a first move to nonpositive height would have $a_i\le-(H+1)/2$, contradicting $2a_i^2+(H-a_i)^2/2\le H^2+1$. Each height has only finitely many vectors.

For clarity, every vector in $\mathcal A$ can be reached by strictly increasing moves from a basis vector. From any vector, descend by applying (2) at a negative coordinate, lowering $H$ by $2|a_i|$. If two coordinates are negative, the two choices can be continued by the other and then the first, giving the same vector with all three moves descending: the pair $(-u,-v)$ goes to $(v,u)$ in either order, and the other coordinates receive the same total change. By induction on $H$ the terminal vector is unique. Thus it is constant along each edge, since a zero-coordinate move is a loop and all others have a descending orientation. The terminal vectors of our orbits are the starting vectors. For noninitial vectors $H-2a_j\ge1$ for all $j$: the first ascent gives this, and each subsequent ascent preserves these quantities off the chosen index and changes the chosen one to $H+4a_i$. Applying it also to each neighbor (an initial vector can be adjacent only at height $3$) shows that for $H>3$
$$
 -1/4\le x_i:=a_i/H<1/2,\qquad
 \sum_i x_i=1,\qquad \sum_i x_i^2=\tfrac12+\tfrac1{2H^2}.
\tag{3}
$$
In fact $H+4a_i\ge1$ there.

On the limiting domain
$$
         \mathcal X=\{x\in[-1/4,1/2]^5:\ \sum x_i=1,\ \sum x_i^2=1/2\}
$$
one has $b\cdot x>0$. Indeed, with $B=\sum b_i>0$, Cauchy–Schwarz after subtracting the coordinate averages gives $b\cdot x\ge B/5-\sqrt{2B^2/15}\sqrt{3/10}=0$, with equality possible only at $x_i=1/2-3b_i/(2B)$, excluded at $i=1$. Compactness gives $a\cdot b\gtrsim_b H$ for all large $H$.

By B73 Theorem 5 and §5 (Theorem 9 and the remark following its proof), these generated interior balls are disjoint and fill the unit ball up to measure zero. Thus (1) follows from the same sum for $H^{-1}$. It gives the dimension claim directly: the $\epsilon$-neighborhood of the residual set lies, inside each ball, in a layer of volume $O(\min(r^3,\epsilon r^2))$, and costs $O(\epsilon)$ outside the unit ball. For $s=5/2-10^{-8}$ use $\min(r^3,\epsilon r^2)\le\epsilon^{3-s}r^s$.

## 2. An edge flux

For index $i$ let $t=x_i$, $h=1+t$ and define invariants
$$
 \begin{split}
 z&=9t^2/h^2,\qquad y_j=(4x_j+t-1)/h\quad(j\ne i),\\
 P_i&=\sum_{j\ne i}y_j^3,\qquad Q_i=\prod_{j\ne i}y_j,\qquad
 C_i=\frac{h}{12}\sum_{j<k,\ j,k\ne i}\frac1{1-x_j-x_k},\\
 U_i&=1152z+53Q_i-61P_i,\qquad
 V_i=1315-1691z+172Q_i+95P_i,\qquad
 B_i=U_i+C_i V_i .
 \end{split}
\tag{4}
$$
These are used for $H>3$, and on $\mathcal X$ except the permutations of $(0,0,0,1/2,1/2)$, called cusps. On the edge from $a$ to $S_i a$, put
$$
 F_s(a,i)=-H^{-s}\,\frac{x_i}{(1+x_i)^{s+1}} B_i.
\tag{5}
$$
It is antisymmetric: $H+a_i$, $H-a_j-a_k$ for $i\notin\{j,k\}$, and $4a_j+a_i-H$ for $j\ne i$ are unchanged, whereas $a_i$ changes sign. Set the flux to zero on both ends of any edge incident to height $\le3$; this affects only finitely many vectors.

We verify $B_i>0$ for all sufficiently large $H$. On the noncusp limiting domain $\sum_{j\ne i}y_j=0$, $\sum_{j\ne i}y_j^2=4-8z/3$, $0\le z\le1$. Hence $|P_i|\le8$, $|Q_i|\le1$. The three partitions of the four indices into pairs give numbers $u=(y_j+y_k)/2$ up to sign. Then $|u|<1$, $\sum u^2=1-2z/3$ and $C_i=\frac13\sum(1-u^2)^{-1}$. In particular $C_i\ge1$ and if $z>0$, $C_i\le(2+3/(2z))/3$ by concentrating the sum of the $u^2$ in one term. In $B_i$, the coefficients of $Q_i$ and $P_i$ are $53+172C_i$ and $95C_i-61$, both positive. Therefore
$
 B_i\ge1152z+435+(383-1691z)C_i>0 .
$$
For a negative coefficient use the last upper bound for $C_i$, giving $(74/3)z-931/6+383/(2z)>0$. For sequences converging to a cusp this reasoning still applies at a large coordinate (all denominators in its $C_i$ stay nonzero); at a small coordinate $V_i\to1487$ and $C_i\to+\infty$. This proves the assertion by subsequences.

The key inequality is
$$
    D_{5/2}(x):=-\sum_{i=1}^5
          \frac{x_i}{(1+x_i)^{7/2}} B_i>\frac{3}{100}
        \qquad(x\in\mathcal X\text{ off the cusps}).
\tag{6}
$$
It is certified in §§4–5. The pair denominators in (4) are important: they let the net flux stay positive even close to a cusp.

## 3. Cusps and summability

Consider a sequence in (3) with $H\to\infty$, $x_4,x_5\to1/2$, and write $\delta=1-x_4-x_5$. Then $\delta\ge1/H$ and
$$
      \sum_{i\le3}x_i=\delta,\qquad
      \sum_{i\le3}x_i^2=\delta+O(\delta^2).
$$
For each $i\le3$, the $y_j$ for $j=4,5$ are $1+O(\delta)$; the other two are $-1+O(\sqrt\delta)$ with sum $-2+O(\delta)$. Thus $Q_i=1+O(\delta)$, $P_i=O(\delta)$ and $V_i=1487+O(\delta)$. Only the pair $4,5$ gives unbounded terms in $C_i$. The three small coordinates' total contribution to (6) tends to
$$
 \lim -\frac{1487}{12\delta}
       \sum_{i\le3}x_i(1+x_i)^{-5/2}
       =1487/8 .
$$
At each large coordinate $z\to1$, $P_i\to8/9$, $Q_i\to-1/27$, $C_i\to9/8$. Thus the net limit is
$$
                       1487/8-\frac{41075/54}{(3/2)^{7/2}}>1 .
$$
By compactness and (6), $D_{5/2}(x)>1/50$ for all sufficiently large $H$ in (3).

Changing the exponent to $s=5/2-10^{-8}$ preserves a positive lower bound for $D_s=-\sum x_i(1+x_i)^{-s-1}B_i$. Indeed for $\delta_{jk}=1-x_j-x_k$,
$$
 \sum_{i\notin\{j,k\}} x_i^2
 \le\delta_{jk}+1/(2H^2)\le(3/2)\delta_{jk},\qquad
 \sum_i C_i x_i^2\le2 .
\tag{7}
$$
Use $\delta_{jk}\ge1/H$. By (3)–(4), $|y_j|\le3$, $|U_i|,|V_i|<40000$ and $|\log(1+x_i)|\le4|x_i|/3$. Thus throughout this interval of exponents $|\partial_s D_s|\le 600000$ by (7), as $(4/3)^{7/2}<3$. Consequently $\sum_i F_s(a,i)\ge cH^{-s}$ for all sufficiently large heights.

Sum this inequality, allowing a bounded total correction for finitely many exceptions, over $\{a\in\mathcal A:H\le T\}$. All internal edge terms cancel. Each remaining edge for large $T$ goes to larger height, so has $a_i>0$ and nonpositive flux by the sign of $B_i$. Indeed $H(S_i a)\le3H(a)$, so the endpoints on the inside are themselves large. It follows that $\sum_{a\in\mathcal A}H^{-s}<\infty$, proving (1) subject to (6).

## 4. Reduction of (6) to a polynomial sign

Write $\widetilde U_i=h^4U_i,\ \widetilde V_i=h^4V_i$. Approximate the factor $h^{-15/2}$ in the resulting expression by $P(t)/P(0)$, where
$$
 P(t)=\sum_{k=0}^{44}
          \frac{(15/2)_k}{k!}\left(\frac{1-8t}{9}\right)^k
$$
and $(a)_k$ denotes the rising factorial. The error is bounded by $10^{-9}|t|$. Indeed $P$ truncates $(9/8)^{15/2}h^{-15/2}$; the tail in absolute value and the tail of its derivative are each $<10^{-10}$ using $|1-8t|\le3$, first omitted majorant $(15/2)_{45}/(45!\,3^{45})<2\cdot10^{-14}$ (multiply by $45\cdot8/3$ for the derivative) and successive ratios below $1/2$. For the normalization at zero use the bound $4\cdot10^{-14}$ on the undifferentiated tail, $1<P(0)<3$ and $|(h^{-15/2})'|<100$. The normalized error vanishes at zero, giving the claim by the derivative bound. Since $|\widetilde U_i|,|\widetilde V_i|<10^5$ on $\mathcal X$ and (7) holds there without the $H^{-2}$ term, the total error in (6) is $<10^{-3}$.

Put $W=\prod_{j<k}(1-x_j-x_k)$, positive off the cusps. The replay verifies
$$
    \sum_i -x_i P(x_i) W(\widetilde U_i+C_i\widetilde V_i)>W/10 .
\tag{8}
$$
Since $P(0)<3$, this proves (6).

Here is the small domain used for the check. For the elementary symmetric functions $e_i=e_i(x)$, $e_1=1$, $e_2=1/4$. Put
$$
     A=-e_3,\qquad e_4=A(2Y-1/2),\qquad
     e_5=A(Y-Z).
$$
Then $\sum x_i^2(1/2-x_i)=3A$, so $A>0$ except at cusps. Writing $f(t)=\prod(t-x_i)$ gives $f(1/2)=AZ$. We have the bounds
$$
                  0<A\le1/8,\quad -1/4\le Y\le1/8,\quad 0\le Z\le1/16 .
$$
The first follows from $1/2-x_i\le3/4$ and the square sum. For the second, Newton sums give $\sum x_i^2(1/2-x_i)^2=A(1-8Y)\in[0,9A/4]$. For the third use $f'(1/2)=A(1/2+2Y)$ and $f(1/2)\le (3/50) f'(1/2)$ by the harmonic mean of the five differences of sum $3/2$, or directly when one vanishes.

Other necessary conditions used by the replay are $f(-1/4)\le0$ and nonnegative determinants of the Gram matrices
$$
                 \left(\sum_i w(x_i)x_i^{j+k}\right)_{0\le j,k<l}
$$
for $w=1,\ l=3,4,5$ and $w=1-2t,\ l=3,4$. The script only discards a box if an inequality is strictly violated or if the target is already strictly positive there.

To see the polynomial construction in (8), take $t=x_i$ and use the elementary symmetric functions of the other four coordinates, obtained by removing $t$. Their monic quartic evaluated at $1-t$ is the product of the four factors of $W$ incident to $i$. If $a,b,c,d$ are the elementary symmetric functions of $r-x_j$ for the four remaining indices, the product of all six pair sums of those four numbers is $abc-c^2-a^2d$ by expansion. Evaluate this at $r=1/2$ to get the other part of $W$; its half derivative in $r$ supplies that product times the reciprocal sum in $C_i$. The same elementary functions at $r=(1-t)/4$ supply $Q_i$ and $P_i$ after multiplying by $256$ and applying the cubic Newton sum with factor $-64$, respectively, before division by powers of $h$. Finally trace each polynomial over $t=x_i$ by Newton sums and remove common powers of $A>0$.

## 5. Exact replay

On each interval $t=(x+y u)/16$, $0\le u\le1$, the ordinary degree-$n$ Bernstein coefficient at index $a$ of $t^i$, multiplied by $C16^n$ with $C$ a common multiple of $\binom nj$, is
$$
       16^{n-i}\sum_{j=0}^{\min(i,a)}
          \binom ij x^{i-j}y^j \binom aj\, C/\binom nj .
$$
Apply this in each axis. The initial grid uses exact integers with a common positive scale per polynomial. It is then divided by a positive integer and **rounded down** to signed 64-bit integers of absolute value at most $2^{59}$. Subsequent bisections use de Casteljau's midpoint rule, with each average rounded down by arithmetic right shift; the additions fit in signed 64 bits. This gives lower bounds on scaled Bernstein coefficients by induction. Strict positivity of all lower bounds certifies strict positivity throughout the box. Dropping an unhelpful test only forfeits a possible certificate, and both children are checked at every split. There is no floating-point sign test.


Run `python check.py` using Python 3.10 or later, SymPy and NumPy, without disabling assertions. The [bundled verifier](check.py) implements the integer calculation above.

Expected output: `(18, 14, 11, 0) 777 (805, 22)` (degrees, terms, and the number of boxes including internal nodes with maximum depth).

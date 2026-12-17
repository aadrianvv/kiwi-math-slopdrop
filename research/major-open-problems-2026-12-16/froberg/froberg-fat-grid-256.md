# 256 general fat points in projective four-space, all multiplicities

Companion to the [81-point theorem](froberg-fat-grid.md). Characteristic zero. The grid is fixed; the only arithmetic certificates are for a first derivative in multiplicity $4$ and a second-order correction in multiplicity $3$. The passage to arbitrarily large multiplicities is algebraic, not extrapolation.

**Theorem.** For every positive $m$ and every $t\ge0$, the dimension of the homogeneous degree-$t$ forms in five variables vanishing with multiplicity at least $m$ at $256$ general points of $\mathbb P^4$ is
\[
 \max\left(0,\binom{t+4}4-256\binom{m+3}4\right).
\]
The largest degree with zero dimension is $4m+2$ for $m=1,2,3$ and $4m+3$ for $m\ge4$. In particular general linear forms $L_1,\ldots,L_{256}$ in five variables raised to any one positive power $d$ have the Fröberg series; the same holds for arbitrary general degree-$d$ forms.

## 1. Grid and filtration

Use affine variables $x=(x_1,\ldots,x_4)$, $G_i(x_i)=\prod_{j=0}^3(x_i-j)$, $Z=\{0,1,2,3\}^4$, $D=\mathbb K^Z$. Write $Q_h\subset D$ for the functions represented by degree $\le h$ polynomials, zero for $h<0$. A basis consists of $x^\beta$ with $0\le\beta_i<4$, $|\beta|\le h$, by reduction using $G_i$ and tensor interpolation. In particular $Q_{12}=D$. With
\[
 w_z=\prod_i G_i'(z_i)^{-1},\qquad
 \langle p,q\rangle=\sum_{z\in Z} w_z p(z)q(z)
\]
we have $Q_h^\perp=Q_{11-h}$. Indeed one-variable Lagrange interpolation gives a zero weighted sum in degrees $<3$ in any one coordinate, and $\beta_i\mapsto 3-\beta_i$ gives the dimension equality.

Let $H_j=\mathbb K[Y_1,\ldots,Y_4]_j$ denote the homogeneous degree-$j$ polynomials, of dimension $h_j=\binom{j+3}3$ for $j\ge0$ and zero otherwise. Let $J_0$ be the jet map from affine polynomials of degree $\le t$ to $\bigoplus_{j=0}^{m-1} D\otimes H_j$, using local parameters $Y_i=G_i(x_i)$ at each $z$. Their linear parts are invertible. These are exactly the degree-$t$ projective conditions after dehomogenization. The polynomial basis
\[
 x^\beta G^\alpha,\qquad 0\le\beta_i<4,\quad |\beta|+4|\alpha|\le t
\]
is triangular by its distinct leading monomials. In layer $j=|\alpha|<m$ its leading jet vectors independently span $Q_{t-4j}\otimes H_j$. Thus the old kernel is exactly the span of $|\alpha|\ge m$, by looking successively at minimal layers of a relation. Similarly the cokernel filtered from lower to higher jet orders has successive pieces $(D/Q_{t-4j})\otimes H_j$. In particular if only its two highest layers can fail, the subspace of cokernel classes represented in the highest layer is canonically
\[
 C_1=(D/Q_{t-4m+4})\otimes H_{m-1};
\]
after quotienting by this subspace, the remaining cokernel is
\[
 C_2=(D/Q_{t-4m+8})\otimes H_{m-2}.
\]
To see this explicitly, lower layers are eliminated in order. Any old image vector supported in the two highest layers uses only basis columns beginning there: the lower leading coefficients are independent. Its layer $m-2$ therefore belongs to $Q_{t-4m+8}\otimes H_{m-2}$, and if this layer is zero then its top layer belongs to $Q_{t-4m+4}\otimes H_{m-1}$. No splitting compatible with all higher Taylor terms is assumed. If $m=1$, ignore $C_2$.

## 2. First and second variations at $t=4m+3$

Here the old kernel identifies with $U_m=Q_3\otimes H_m$, using the unique grid representatives of degree at most three. The only cokernel layers are
\[
 C_1=(D/Q_7)\otimes H_{m-1}\simeq Q_4^*\otimes H_{m-1},\qquad
 C_2=(D/Q_{11})\otimes H_{m-2}\simeq Q_0^*\otimes H_{m-2}.
\]
Indeed $t-4(m-3)=15\ge12$. Move each point $z$ to $z+\epsilon v_z$ and evaluate by translation back to $z$, always expressing the jets in the original $Y$ parameters. Write the resulting map $J(\epsilon)=J_0+\epsilon J_1+\epsilon^2 J_2+\cdots$. The four functions $a_i(z)=G_i'(z_i)(v_z)_i$ are independently arbitrary. For $F\in U_m$ write $F_z(Y)$ for its coefficient values at $z$ and use the abbreviation $\partial_a=\sum_i a_i(z)\partial_{Y_i}$. Define
\[
 A_m(F)=[\partial_a F_z]_{D/Q_7},\qquad
 B_m(F)=[\partial_a^2 F_z]_{D/Q_{11}}. \tag{1}
\]
The first induced variation into the old cokernel lands in $C_1$ and equals $A_m$. Indeed, applying one derivative to the grid polynomial representing $F$ cannot lower the vanishing order by more than one; the component of order $m-1$ comes only from differentiating the $G_i$ factors and using the constant coefficients at the grid points. Likewise $J_2 F$ has order at least $m-2$ with that component exactly $\frac12\partial_a^2 F_z$ when $m\ge2$. These assertions also follow by examining the lowest total degree in the formal variables $(\epsilon,Y)$: the initial homogeneous piece is $F_z(Y+\epsilon a(z))$.

If $F\in\ker A_m$, choose a correction polynomial $P$ with $J_0P=-J_1F$. It exists by definition, and can be chosen with $|\alpha|=m-1$ and grid coefficient polynomials of degrees $\le7$. Its leading values are $P_{z,m-1}=-\partial_a F_z$. Therefore the component of $J_2 F+J_1P$ in layer $m-2$ is
\[
 \tfrac12\partial_a^2 F_z+\partial_a P_{z,m-1}
   =-\tfrac12\partial_a^2 F_z.
\]
There are no lower layers. Its class modulo the old image and the whole top layer is exactly $-\frac12 B_m(F)$. This class is independent of the correction because two corrections differ by an old kernel element, whose first variation is supported in the top layer. It is also independent of the representative modulo the old image by the filtered cokernel calculation in §1.

It follows that injectivity of $A_m$ gives generic jet injectivity, whereas surjectivity of the stacked map $(A_m,B_m)$ gives generic jet surjectivity. For the latter choose old columns spanning the old image, old kernel elements mapping to a basis of $C_1$ under $A_m$, and elements of $\ker A_m$ mapping onto a basis of $C_2$ under $B_m$. Stack-surjectivity guarantees both choices. Evaluate these three groups respectively as ordinary moving columns, moving columns divided by $\epsilon$, and moving columns for $F+\epsilon P$ divided by $\epsilon^2$. The limits at zero are independent by the two successive quotients just proved. This certifies the rank over $\mathbb K(\epsilon)$ and hence on a nonempty open of the point parameter space. The analogous argument with only the first two groups proves the injection assertion.

## 3. Two fixed ranks, all $m$

Section 5 gives a single choice of four functions $a_i$ for which
\[
 \operatorname{rank}(A_3,B_3)=664=66h_2+h_1,\qquad
 \operatorname{rank}A_4=1225=35h_4 .
\]
We use the stacked map notation, not the rank of a composition. Thus the former is onto and the latter injective. The same coefficient functions may be used in every multiplicity. All maps (1) commute with each $\partial_{Y_i}$ on the source and the two targets. Since $\partial_{Y_1}:H_j\to H_{j-1}$ is onto for $j\ge1$ (and the map to zero is onto), stacked surjectivity descends to $m=2,1$. If $m>4$ and $A_m(F)=0$, all order-$m-4$ partial derivatives of $F$ lie in $\ker A_4$, hence vanish; then $F=0$ in characteristic zero. This proves the central rank for all multiplicities.

## 4. Adjacent tests and dimensions

At $t=4m+2$ the kernel is $Q_2\otimes H_m$ and the top layer quotient pairs with $Q_5$. The lower layers cause no obstruction to an injective first variation into the top. For each $i$ choose $w_z a_i(z)=1$ on
\[
 E_i=\{3e_i-\beta_i e_i+\textstyle\sum_{j\ne i}\beta_j e_j:\ \beta\ge0,\ |\beta|\le2\},
\]
and zero off it. The sets are disjoint because $z_i>\sum_{j\ne i}z_j$ on $E_i$. They lie in the grid lower set $|z|\le5$, so all sixty evaluations are independent on $Q_5$: on that lower set the degree-$\le5$ binomial basis $\prod_i\binom{x_i}{\gamma_i}$ gives a triangular matrix with diagonal one. Each set separately interpolates $Q_2$ by affine equivalence to the lower simplex $|\beta|\le2$. Consequently the four coefficient maps $p\mapsto[a_i p]$ on $Q_2$ are injective with independent images, giving injectivity by vanishing of all four partial derivatives.

At $t=4m+4$ only the top cokernel layer remains, paired against $Q_3$. It suffices to use the *subspace* $Q_3\otimes H_m$ of the old kernel: additional degree-four coefficients and $|\alpha|=m+1$ terms are harmless. Use only $a_1$, with $w_z a_1(z)=1$ on $|z|\le3$ and zero elsewhere. The perfect degree-three evaluation on this lower simplex makes the coefficient map to $Q_3^*$ onto, and $\partial_{Y_1}$ is onto, proving surjectivity.

For the exact signs, old kernel minus old cokernel equals the original domain minus target. In degrees $4m+2,4m+3,4m+4$ respectively it is
\[
 15h_m-106h_{m-1}-5h_{m-2},\quad
 35h_m-66h_{m-1}-h_{m-2},\quad
 66h_m+h_{m+1}-35h_{m-1}.
\]
Here $\dim Q_5=126-20=106$ and $\dim Q_4=70-4=66$. The outside expressions are strictly negative and positive respectively, since $1<h_m/h_{m-1}\le4$. The middle expression is $74,85,36$ for $m=1,2,3$, and negative for $m\ge4$ by $35h_m/h_{m-1}\le35\cdot7/4<66$. Thus the adjacent transitions are exactly as claimed. Injection descends and surjectivity ascends by the homogenizing coordinate. For each fixed $m$, only finitely many open rank conditions are needed. The degree-$t$ orthogonal complement of $\sum_i L_i^d S_{t-d}$ is the vanishing space with $m=t-d+1$ at the dual points, by the monomial calculation in coordinates with a single $L_i$ along one axis. Therefore the quotient has the positive part of $\binom{t+4}4-256\binom{t-d+4}4$ for $t\ge d$; this vanishes by $2d-2$ if $d\ge2$, and the binomial ratio decreases with $t$. This proves the truncated Fröberg series before any Koszul terms can enter. Degree one is immediate; general forms inherit the ranks by openness.

## 5. Exact certificate

Take $a_i(z)$ to be the integer residues generated below, in the given grid order. All formulae reduce modulo $251$, since $G_i'(z_i)$ has only factors $\pm1,\pm2,\pm3$. A full-rank minor over this field therefore gives the same rank over characteristic zero. In order $j=1,2$, rows are indexed by a test monomial $x^b$ in $Q_4,Q_0$ respectively and a target monomial $Y^g$, and columns by $Y^\alpha x^\beta$. For $\ell=\alpha-g\ge0$ of weight $j$, the entry is
\[
 \frac{j!}{\ell!}\frac{\alpha!}{g!}\sum_{z\in Z}w_z a(z)^\ell z^{b+\beta},
\]
zero otherwise. This is the ordinary multinomial expansion of (1); the scalar $-1/2$ does not affect rank. The fifth printed number is a reproducibility checksum, not used as a probabilistic rank estimate. Exact operations are ordinary integer arithmetic except for explicitly prescribed unsigned 32-bit wraparound in the seed and checksum. Products in the sums have bound $250^4$ with at most 256 summands; an unreduced row entry is at most $250+1225\cdot250^2<2^{31}$, so all operations are exact.

```js
// Pure JavaScript (Node.js). No imports.
function certificate(m) {
    const p = 251, range = n => Array.from({length:n}, (_,i) => i);
    const inv = range(p).map(x => range(p).find(y => x*y%p === 1) || 0);
    function leq(n,d) {
        if (!n) return [[]];
        return range(d+1).flatMap(i => leq(n-1,d-i).map(b => [i,...b]));
    }
    const Q = d => leq(4,d).filter(b => b.every(x=>x<4));
    const Y = d => leq(4,d).filter(b => b.reduce((s,t)=>s+t,0) === d);
    const Z = Q(12), P = Q(3), top = Y(m);
    const index = Object.fromEntries(top.map((b,i) => [b,i]));
    const ncols = top.length*P.length;
    let seed = 42;
    function random() {
        seed = (Math.imul(1664525,seed)+1013904223) >>> 0;
        return seed % p;
    }
    const motion = Z.map(() => range(4).map(random));
    const w = Z.map(z => inv[z.reduce((s,t) =>
        range(4).reduce((v,j) => t===j ? v : v*(p+t-j)%p,s), 1)]);
    const val = (x,b) => x.reduce((a,t,i) => a*t**b[i]%p,1);
    const ev = b => Z.map(z => val(z,b));
    const V = P.map(ev);
    const pivots = [];
    let rank = 0, checksum = 0;
    function add(r) {
        for (let i=0; i<ncols; ++i) {
            const v = r[i]%p;
            if (v===0) continue;
            const b = pivots[i];
            if (!b) {
                for (let j=i; j<ncols; ++j) r[j] = r[j]*inv[v]%p;
                pivots[i]=r;
                rank++;
                checksum = (Math.imul(checksum,65537)+v) >>> 0;
                return;
            }
            for (let j=i; j<ncols; ++j) r[j] += (p-v)*b[j];
        }
    }
    for (let order=1; order<=(m===3 ? 2 : 1); ++order) {
        const derivs = Y(order);
        const powers = derivs.map(a => motion.map(v => val(v,a)));
        for (const b of Q(order===1 ? 4 : 0)) {
            const test = ev(b);
            const M = powers.map(u => V.map(column =>
                u.reduce((s,t,h) => s+w[h]*t*test[h]*column[h],0)%p));
            for (const g of Y(m-order)) {
                const r = new Int32Array(ncols);
                for (const [j,a] of derivs.entries()) {
                    const alpha = a.map((v,i)=>v+g[i]);
                    const off = index[alpha]*P.length;
                    let fac = order===2 && a.includes(1) ? 2 : 1;
                    for (let i=0; i<4; ++i)
                        for (let l=0; l<a[i]; ++l) fac *= alpha[i]-l;
                    for (let i=0; i<P.length; ++i)
                        r[off+i] = M[j][i]*fac%p;
                }
                add(r);
            }
        }
        console.log(m,order,ncols,rank,checksum);
    }
}
certificate(3);
certificate(4);
```

Output:

```
3 1 700 660 2240432877
3 2 700 664 3018804416
4 1 1225 1225 3852359447
```

## 6. Prior boundary

[Évain's Theorem 3](https://arxiv.org/pdf/math/0407144#page=2) and [Paul's Theorem 5.3](https://arxiv.org/pdf/1205.1773#page=23) give emptiness through degree $4m$, not the two adjacent rank thresholds here. The literature also contains perfect-power Waldschmidt-constant results, which do not prescribe the exact finite-multiplicity Hilbert function. Priority for the adjacent thresholds and full function remains provisional. The certificate in §5 was independently replayed.
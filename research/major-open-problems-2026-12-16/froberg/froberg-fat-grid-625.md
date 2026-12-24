# A third-order grid pivot: 625 general points in projective four-space

Proof addendum, characteristic zero. See the [81-point](froberg-fat-grid.md) and [256-point](froberg-fat-grid-256.md) cases. Here only one fixed $760\times700$ first-order minor check is needed; the complementary surjectivity test uses an exact third-order cancellation that works for all multiplicities.

**Theorem.** For $625$ general points in $\mathbb P^4$, the dimension of the forms of degree $t\ge0$ vanishing to multiplicity at least $m\ge1$ is
\[
 \max(0,\binom{t+4}4-625\binom{m+3}4).
\]
The transition from zero to positive is between $5m+4$ and $5m+5$ if $m\ge2$, and between $8$ and $9$ if $m=1$. Consequently the Fröberg series holds in five variables for $625$ general linear forms raised to any one positive power $d$, and hence for arbitrary general degree-$d$ forms.

## 1. Base calculation

Dehomogenize and set $G_i=\prod_{j=0}^4 (x_i-j)$, $Z=\{0,\ldots,4\}^4$, $D=\mathbb K^Z$, $w_z=\prod_i G_i'(z_i)^{-1}$. Let $Q_h\subset D$ denote values of polynomials of degree $\le h$ (zero if $h<0$). As in the preceding grid cases, $Q_h$ has basis $x^\beta$, $0\le\beta_i<5$, $|\beta|\le h$ by monic division and interpolation. Its perpendicular under $\langle b,q\rangle=\sum_z w_z b(z)q(z)$ is $Q_{15-h}$: use Lagrange interpolation in one coordinate of degree below four and complement exponents by $4-\beta_i$. Thus $Q_{16}=D$.

Write $H_j$ for homogeneous degree-$j$ polynomials in four variables $Y_i$, $h_j=\dim H_j=\binom{j+3}3$, with both zero for $j<0$. At each point the $Y_i=G_i(x_i)$ are local parameters by the invertible diagonal differential. The grid jet map $J_0$ on degree-$\le t$ polynomials takes values in $\bigoplus_{j=0}^{m-1}D\otimes H_j$. In the triangular polynomial basis
\[
 x^\beta G^\alpha,\qquad 0\le\beta_i<5,\quad |\beta|+5|\alpha|\le t,
\]
the $|\alpha|=j<m$ terms independently span $Q_{t-5j}\otimes H_j$ in their minimal jet layer. Thus only $|\alpha|\ge m$ terms are in the kernel, and the cokernel filtered by jet order has pieces $(D/Q_{t-5j})\otimes H_j$. Indeed a combination of old columns supported from layer $j$ up has no contribution from columns with minimal layer below $j$, by independence successively in each layer. In particular the highest layer embeds modulo its own available coefficients, whether or not the lower layers are full. These arguments use the triangular leading terms only, not a splitting of the whole Taylor evaluation.

Move $z$ to $z+\epsilon v_z$, evaluating the jets by translation back to $z$ and then using the fixed original parameters $Y$. Put $a_i(z)=G_i'(z_i)(v_z)_i$, freely arbitrary functions. For a column $p(x)B(G(x))$, $B\in H_j$, the term of minimal total degree $j$ in $(\epsilon,Y)$ is exactly $p(z)B(Y+\epsilon a(z))$. In particular order-$s$ perturbation has no jet component in degrees below $j-s$, and at degree $j-s$ its coefficient is $p(z)\partial_a^s B/s!$ with $\partial_a=\sum_i a_i(z)\partial_{Y_i}$. This is valid for polynomials and formal power series in the indicated coordinates, including when the leading expression happens to vanish.

## 2. Injectivity at $t=5m+4$, $m\ge2$

The kernel is $Q_4\otimes H_m$, with the degree-four-or-less grid basis representatives. The highest cokernel layer is $(D/Q_9)\otimes H_{m-1}\simeq Q_6^*\otimes H_{m-1}$. The first variation
\[
 A_m:Q_4\otimes H_m\to Q_6^*\otimes H_{m-1},\qquad
 p\otimes B\mapsto\sum_i [a_i p]\otimes\partial_{Y_i}B
\]
is injective when $m=2$ by the exact certificate in §5. For the same choice of $a_i$, $A_m$ is injective in every $m\ge2$, since it commutes with the partial derivatives in $Y$ and a nonzero homogeneous polynomial in characteristic zero has a nonzero derivative of order $m-2$. The corresponding generic jet map is injective: take old columns spanning the old image together with old kernel columns evaluated under the motion and divided by $\epsilon$. Their limits are independent by the injection into the top cokernel layer. This argument does not need the rest of the cokernel to vanish.

## 3. Surjectivity at $t=5m+5$

Here the old kernel is $Q_5\otimes H_m$ together with $H_{m+1}$, using the grid monomial representatives of $Q_5$. Its top cokernel layer is $(D/Q_{10})\otimes H_{m-1}\simeq Q_5^*\otimes H_{m-1}$; the quotient by that layer is $(D/Q_{15})\otimes H_{m-2}\simeq Q_0^*\otimes H_{m-2}$. There are no further defects since $t-5(m-3)\ge16$.

Move only the first coordinate. Choose $a=a_1$ supported on $\Lambda=\{z\in Z: |z|\le5\}$, nonzero on every element of $\Lambda$, such that $\sum_z w_z a(z)^3\ne0$. This is possible because it is the complement of finitely many proper polynomial zero sets over an infinite field; in particular the coefficient of any one pure cube is nonzero. Evaluation $Q_5\to\mathbb K^\Lambda$ is an isomorphism by the triangular binomial basis $\prod_i\binom{x_i}{\beta_i}$ indexed by this lower set. Hence multiplication $p\mapsto[a p]$ from $Q_5$ to $D/Q_{10}\simeq Q_5^*$ is invertible: its pairing matrix is congruent to $\operatorname{diag}(w_z a(z):z\in\Lambda)$. The first variation of the $Q_5\otimes H_m$ block fills the full highest cokernel layer, since $\partial_{Y_1}:H_m\to H_{m-1}$ is onto.

It remains to fill the next layer if $m\ge2$. Let $p$ be the polynomial representative of degree $\le5$ with $p(z)=a(z)$ on $\Lambda$. For $B\in H_{m+1}$ take the moving polynomial of degree at most $t$
\[
 R_\epsilon(x)=B(G(x))-\tfrac{\epsilon}{2}p(x)(\partial_{Y_1}B)(G(x)).
\]
Its moving jet has zero coefficients at orders $\epsilon^0$ and $\epsilon^1$. In order $\epsilon^2$ the only possible surviving layer is $m-1$, and there the coefficient is
\[
 \tfrac12(a^2-p a)\partial_{Y_1}^2 B=0
\]
pointwise on the entire grid, not merely modulo the old image. In order $\epsilon^3$ no layer below $m-2$ occurs and that layer is
\[
 \left(\tfrac16a^3-\tfrac14p a^2\right)\partial_{Y_1}^3 B
 =-\tfrac1{12}a^3\partial_{Y_1}^3 B.
\]
Higher Taylor terms of $G_i$ or $p$ cannot enter this layer, by the minimal-total-degree calculation of §1. The class in $D/Q_{15}$ is nonzero on the scalar factor by the chosen cube sum; $\partial_{Y_1}^3:H_{m+1}\to H_{m-2}$ is onto. Thus these columns divided by $\epsilon^3$ fill the quotient by the highest cokernel layer in the limit. More explicitly, select ordinary old-image basis columns, first-order columns divided by $\epsilon$ mapping to a basis of the top layer, and these third-order columns divided by $\epsilon^3$ mapping to a basis of its quotient. All have limits independent by the two successive quotients, so the moving jet map is onto over $\mathbb K(\epsilon)$ and therefore for general centers. No choice-independent Schur formula is needed: the second-order term of the displayed actual columns vanishes identically.

## 4. Transition degrees

At $5m+4$ the domain minus target is
\[
 70 h_m-190 h_{m-1}-5 h_{m-2},
\]
using $\dim Q_4=70$, $\dim Q_6=210-20=190$, $\dim Q_1=5$. It is negative for $m\ge2$ since $h_m/h_{m-1}\le5/2$. At $5m+5$ it is
\[
 122(h_m-h_{m-1})+h_{m+1}-h_{m-2}>0,
\]
using $\dim Q_5=126-4=122$. The special case $m=1$ is ordinary point interpolation, because $\binom{12}4=495<625<715=\binom{13}4$: general point evaluations reach maximal rank by choosing each successive point outside the zeros of any nonzero polynomial in the current kernel. Injection descends and surjectivity ascends by the homogenizing coordinate. For each $m$ the required open conditions thus hold simultaneously at general points.

As before, the orthogonal complement of $\sum_i L_i^d S_{t-d}$ for $t\ge d$ is the space of forms of degree $t$ with multiplicity at least $m=t-d+1$ at the dual points: one checks transverse exponents for a coordinate linear form and changes coordinates. The dimension is the positive part of $\binom{t+4}4-625\binom{t-d+4}4$. For $d\ge2$ it is zero by $2d-2$ and the binomial ratio decreases for $t\ge d$, so this is the truncation of $(1-z^d)^{625}/(1-z)^5$. For $d=1$ spanning is immediate. The powers specialization implies the general-form result by ordinary rank openness in the finitely many needed degrees.

## 5. Exact first-order certificate

Use $a_i(z)$ equal to the integer residues generated below. Reducing mod $251$ is valid since every $G'_i(z_i)$ is invertible modulo this prime. For rows $x^b Y^g$ with $x^b\in Q_6$, $|g|=1$, and columns $Y^\alpha x^\beta$ with $|\alpha|=2$, $x^\beta\in Q_4$, the entry when $\alpha=g+e_i$ is
\[
 \alpha_i\sum_z w_z a_i(z) z^{b+\beta}
\]
and otherwise zero. Integer sums in the moment table are bounded by $625\cdot250^4<2^{53}$, and the running unreduced row entries by $250+700\cdot250^2<2^{31}$. All numerical operations are exact, with unsigned $32$-bit wraparound used only for the specified seed and the optional checksum. The rank is full column rank in characteristic zero by a nonzero minor.

```js
// Pure JavaScript (Node.js). No imports.
function certificate(m) {
    const p = 251, range = n => Array.from({length:n}, (_,i) => i);
    const inv = range(p).map(x => range(p).find(y => x*y%p === 1) || 0);
    function leq(n,d) {
        if (!n) return [[]];
        return range(d+1).flatMap(i => leq(n-1,d-i).map(b => [i,...b]));
    }
    const Q = d => leq(4,d).filter(b => b.every(x=>x<5));
    const Y = d => leq(4,d).filter(b => b.reduce((s,t)=>s+t,0) === d);
    const Z = Q(16), P = Q(4), top = Y(m);
    const index = Object.fromEntries(top.map((b,i) => [b,i]));
    const ncols = top.length*P.length;
    let seed = 42;
    function random() {
        seed = (Math.imul(1664525,seed)+1013904223) >>> 0;
        return seed % p;
    }
    const motion = Z.map(() => range(4).map(random));
    const w = Z.map(z => inv[z.reduce((s,t) =>
        range(5).reduce((v,j) => t===j ? v : v*(p+t-j)%p,s), 1)]);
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
    const derivs = Y(1);
    const powers = derivs.map(a => motion.map(v => val(v,a)));
    for (const b of Q(6)) {
        const test = ev(b);
        const M = powers.map(u => V.map(column =>
            u.reduce((s,t,h) => s+w[h]*t*test[h]*column[h],0)%p));
        for (const g of Y(m-1)) {
            const r = new Int32Array(ncols);
            for (const [j,a] of derivs.entries()) {
                const alpha = a.map((v,i)=>v+g[i]);
                const off = index[alpha]*P.length;
                let fac = 1;
                for (let i=0; i<4; ++i)
                    for (let l=0; l<a[i]; ++l) fac *= alpha[i]-l;
                for (let i=0; i<P.length; ++i)
                    r[off+i] = M[j][i]*fac%p;
            }
            add(r);
        }
    }
    console.log(m,ncols,rank,checksum);
}
certificate(2);
```

Output: `2 700 700 3034340321` (multiplicity, columns, rank, checksum).

## 6. Prior boundary

[Évain, Theorem 3](https://arxiv.org/pdf/math/0407144#page=2) and [Paul, Theorem 5.3](https://arxiv.org/pdf/1205.1773#page=23) give emptiness through $5m$, not these adjacent transitions. More generally the first-coordinate-zero slice in Évain's specified last induction step for $k^4$ points has at most $k^3\binom{m+2}3$ elements since the final shift only increases the first coordinate. This is already strictly less than $\binom{km+k+1}3$, needed for staircase containment at $km+k-2$: the difference is $(k^3-k)(m+1)/6$. This rules out direct containment from that specific construction at the claimed injection thresholds for $81,256,625$ points, without ruling out other degenerations. Searches for the exact all-multiplicity Hilbert function did not locate an earlier match; priority remains provisional. The proof was checked independently and the §5 certificate replayed.
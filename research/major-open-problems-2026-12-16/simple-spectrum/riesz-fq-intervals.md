# One Fourier quasicrystal Riesz spectrum for any finite family of multiband sets

Write $e(x)=\exp(2\pi i x)$. A Fourier quasicrystal here is a measure whose support and Fourier-transform support are locally finite point sets and whose total variation and Fourier-transform total variation are tempered. Our measure has unit masses.

**Theorem.** Let $\Omega_1,\ldots,\Omega_s\subset\mathbb R$ be finite unions of bounded intervals of the same positive measure $L$. Given any $\delta>0$, there is a single real sequence $(\lambda_l)_{l\in\mathbb Z}$ such that

1. $\sup_l |\lambda_l-l/L|<\delta$;
2. $\{e(\lambda_l x):l\in\mathbb Z\}$ is a Riesz basis of $L^2(\Omega_i)$ for **every** $1\le i\le s$;
3. the frequencies are the simple zeros of a finite exponential polynomial with imaginary exponents and only real zeros. In particular $\sum_l\delta_{\lambda_l}$ is a Fourier quasicrystal and the frequency set is Bohr almost periodic.

There are no arithmetic hypotheses on lengths or locations. The family is finite, and the basis bounds are allowed to depend on it and on $\delta$.

The ordinary existence theorem for a finite union of intervals is due to [Kozma–Nitzan](https://arxiv.org/abs/1210.6383). Compare also [Olevskii–Ulanovskii, §§3–4](https://arxiv.org/abs/1304.0648) on small perturbations and rational endpoints. For the Fourier quasicrystal conclusion we use [Olevskii–Ulanovskii, Theorem 1(i)](https://numdam.org/item/10.5802/crmath.142.pdf). Our construction uses periodic folding with many carriers, but the excess and missing folded sheets are matched by a **common finite sequence of translations**. A separate carrier realizes each matching step in the derivative of synthesis, using a real perturbation.

## 1. A matching lemma for step functions

Consider finitely many pairs of nonnegative integer-valued step functions $(p_i,h_i)$ on the line, with finitely many jumps, all supported inside a common interval of length less than $1/4$. In each pair suppose $p_i h_i=0$ almost everywhere and $\int p_i=\int h_i$. Ignore endpoints throughout, merging touching positive intervals into one component of positivity. Set
\[
              J(f)=\sum_x \max\{0,f(x+)-f(x-)\}.
\]
There exists a sequence of at most $\sum_i(J(p_i)+J(h_i))$ numbers $0<\tau<1/4$ such that the following rule exhausts every pair.

At each step match **all** points $z$ of $\{p_i>0\}$ to points $w$ of $\{h_i>0\}$ with $w=z+\tau$ or $w=z-\tau$. These incidences are one-to-one up to endpoints (no point on either side has two partners). Decrease each function by one on its matched part, leaving it unchanged elsewhere. This rule is the same on the circle modulo one, since all supports and all shifts are so small.

To prove the lemma, omit exhausted pairs. In one remaining pair denote the extreme endpoints of the positive supports by $[a,b]$ for $p$ and $[c,d]$ for $h$. For a proposed $\tau\ge0$ put
\[
         w_+=(d-a-\tau)_+,\qquad w_-=(b-c-\tau)_+ .
\]
Require $w_+$ to be no larger than the lengths of the **leftmost** positive component of $p$ and the **rightmost** one of $h$. Require $w_-$ to fit the rightmost component of $p$ and the leftmost one of $h$. Also require $w_++w_-\le\min(b-a,d-c)$. Impose these inequalities simultaneously for every pair.

They hold strictly at the largest support distance $\max_i\max(d_i-a_i,b_i-c_i)$ and fail at zero: if $d>a$, the leftmost component of $p$ cannot extend all the way to $d$ since $h$ is positive immediately to the left of $d$. If $d\le a$ use the other orientation. Thus the smallest feasible $\tau$ is strictly positive, less than $1/4$, and at least one inequality is tight.

For this $\tau$, pairs at $+\tau$ are exactly the left strip of $p$ of width $w_+$ translated onto the right strip of $h$ of the same width. Indeed $z+\tau\le d$ forces $z\le d-\tau$, and the component requirements ensure the entire possible strip is present. The pairs at $-\tau$ are exactly the opposite strips of width $w_-$. The span requirements keep these strips disjoint on both sides. The simultaneous one-layer decrement preserves equality of masses.

For either function $f$, decrementing a left strip of positive width decreases the initial upward jump by one and can add at most one positive jump at the inside end of the strip. Decrementing a right strip reduces the final downward jump in magnitude and cannot increase the positive jump sum at its inside end (the jump there decreases by one). Thus $J(f)$ never increases. More precisely, the left decrement strictly decreases $J$ if its inside end is a downward jump, and the right decrement does so if its inside end is an upward jump. If the strips meet, their union is the full span, positive throughout, and subtracting one on the span decreases $J$ by one. These statements include a single strip covering a full span. Hence a tight component-length or span inequality strictly decreases at least one $J$: at the end of a positive component there is a jump to or from zero. The nonnegative integer sum of all $J$'s proves termination with the claimed bound.

## 2. Folding around one short seam

Let $r_i$ be the number of disjoint intervals in $\Omega_i$ after merging overlaps, $r=\sum_i r_i$. Choose an integer $N\ge r$, arbitrarily large, such that every endpoint of every scaled set
\[
                      E_i=(N/L)\Omega_i
\]
is within $\eta$ of an integer, where $0<\eta<1/(16r)$. This is simultaneous recurrence of the endpoints divided by $L$ on a finite torus: take differences of far-apart indices in a convergent subsequence of their positive integer multiples. Put $\mathbb T=[-1/2,1/2)$ modulo one, and
\[
 I_i(z)=\{k\in\mathbb Z:z+k\in E_i\},\quad n_i(z)=|I_i(z)|.
\]
All indices belong to a fixed finite set. The mean of $n_i$ is $N$, and outside $[-\eta,\eta]$ it is constant since all jumps lie in that seam. The constant differs from $N$ by at most $2\eta\cdot 2r_i<1$, by integrating the deviation from the constant and using total jump variation at most $2r_i$. Therefore it is $N$.

Set $p_i=(n_i-N)_+$ and $h_i=(N-n_i)_+$, viewed in the seam on the real line. They meet the lemma's hypotheses, and $J(p_i)+J(h_i)\le r_i$: the sum of the absolute jump variations is the variation of $n_i$, and each compactly supported step function has variation $2J$. Fix the resulting common shifts
\[
                   \tau_1,\ldots,\tau_M,\qquad M\le r\le N .
\]
We will use one distinct carrier for each shift.

## 3. Carriers and full minors

Take $N$ distinct offsets $\theta_1,\ldots,\theta_N$ in $(0,1)$, as close as desired to $(j-1)/N$, respectively. Write $x_j=e(\theta_j)$. Choose them so that the following finitely many minors, one collection per possible nonempty index set $I=I_i(z)$, never vanish. Put $n=|I|$.

* For $n\le N$, any $n$ columns of the matrix $(x_j^k)_{k\in I,\,1\le j\le N}$ are independent.
* For $n>N$, put $p=n-N$. Augment the $N$ columns by $(k x_j^k)_{k\in I}$ for **any** $p$ distinct $j$'s. The resulting $n$ columns are independent. Here $p\le r_i\le N$ by §2.

To see this, the determinants are Laurent polynomials in the $x_j$. None is identically zero: specialize to distinct positive real $x_j$. A nontrivial left kernel gives a nonzero real Laurent polynomial with at most $n$ terms vanishing at the indicated nodes, doubly at the selected nodes in the second case (the extra conditions are $x_j$ times its derivative). This is impossible by Descartes' rule of signs after clearing negative exponents, counting positive roots with multiplicity. A nonzero Laurent polynomial cannot vanish on a product of open arcs by successive univariate uniqueness, so all these conditions can be imposed in any prescribed open box of angles.

Temporarily suppress $i$. The folded output space for $L^2(E)$ is $L^2(\mathbb T;\mathbb C^{I(z)})$, with its natural direct-integral meaning. The input space is $L^2(\mathbb T;\mathbb C^N)$, by applying ordinary Fourier synthesis in $m\in\mathbb Z$ to each carrier's coefficients. At the frequencies $m+\theta_j$ the exponential synthesis becomes multiplication by
\[
   A(z)_{k,j}=e(\theta_j(z+k)),\qquad k\in I(z).
\]
It has full possible rank and closed range, with a common positive lower bound on the complement of its kernel: apart from unit column phases only finitely many matrices occur. Empty fibres are allowed. Let
\[
      \mathcal H_0(z)=\ker A(z),\qquad
      \mathcal P_0(z)=\ker A(z)^* .
\]
These are the input kernel and output cokernel fibres, of dimensions $h(z),p(z)$, respectively. We write the same symbols without $(z)$ for their spaces of square-integrable sections. For the standard input vectors $e_j$ and for
\[
        b_j(z)=\big((z+k)e(\theta_j(z+k))\big)_{k\in I(z)}
\]
we have two useful consequences.

* On $\mathcal H_0(z)$ any $h(z)$ coordinate functionals are independent: setting those coordinates to zero leaves a square nonsingular matrix on the remaining coordinates.
* In $\mathcal P_0(z)$ the projections of any $p(z)$ of the vectors $b_j(z)$ are independent. Modulo the range of $A(z)$ the $z$ term drops out, and the rest are the augmenting columns above, up to unit phases.

In particular the analogous independence holds for any smaller number. These facts persist quantitatively after imposing zero coordinates or orthogonality to previously used vectors, as made precise below.

## 4. An invertible first variation

On the input write $f=(f_1,\ldots,f_N)$. For $1\le j\le M$ put
\[
   (T_j f)(z)=b_j(z)
       \frac{ f_j(z+\tau_j)+f_j(z-\tau_j)}2 .
\]
These bounded operators are defined separately for every target, with the same shifts and carriers. They are the linear terms, apart from $2\pi i$, for carrier displacements proportional to $\cos(2\pi m\tau_j)$.

Follow the matching lemma. On an input point $w$ matched at step $j$, restrict $\mathcal H_{j-1}(w)$ further by the single equation $f_j(w)=0$, obtaining $\mathcal H_j(w)$. On an output point $z$ matched at this step restrict $\mathcal P_{j-1}(z)$ by orthogonality to $b_j(z)$, obtaining $\mathcal P_j(z)$. Leave the other fibres unchanged. These are measurable subspaces. Their dimensions equal the successive residual functions $h,p$, by §3 and the fact that the carrier is fresh. In particular the final two spaces are zero.

Let $\Pi_{\mathcal P}$ denote orthogonal projection. The compression
\[
             \Pi_{\mathcal P_{j-1}}T_j\big|_{\mathcal H_{j-1}}
\]
has kernel exactly $\mathcal H_j$, and maps $\mathcal H_{j-1}\ominus\mathcal H_j$ boundedly invertibly onto $\mathcal P_{j-1}\ominus\mathcal P_j$. Indeed, on the residual supports **all** incidences at $\pm\tau_j$ were matched, with no collisions. On each matched strip the map is a measure-preserving translation and a rank-one map between the indicated fibres: evaluate the $j$th coordinate and multiply by the projected $b_j(z)/2$. The coordinate functional is nonzero on the residual input and the projected vector is nonzero on the residual output by the corresponding full-minor conditions. Their nonzero norms are uniformly bounded below. For the input, the unit diagonal of phases in $A(z)$ preserves the imposed coordinate zeros and coordinate-functional norms. For the output, the range of $A(z)$ depends only on $I(z)$, and modulo this range the selected vectors differ from fixed ones by unit phases alone. Thus there are only finitely many norms to consider, from the index sets and subsets of previously selected labels. This proves the assertion, including the vacuous zero pivot when this target was not touched at a step.

We now choose **fixed** positive real coefficients $c_1,\ldots,c_M$ so that
\[
          \Pi_{\mathcal P_0}\left(\sum_{j=1}^M c_jT_j\right)
                      \Big|_{\mathcal H_0}
       :\mathcal H_0\longrightarrow\mathcal P_0
                 \quad\text{is boundedly invertible}              \tag{1}
\]
for all targets simultaneously. Proceed backwards. The empty sum is an isomorphism between the final zero spaces. Suppose coefficients after $j$ have been chosen to give an isomorphism after compression to $\mathcal H_j,\mathcal P_j$. In the previous spaces, decompose into the pivot orthogonal differences followed by these residual spaces. The already chosen sum has invertible lower right block. The new term $c_jT_j$, after compression, contributes **only** an invertible pivot times $c_j$ in the upper left block (or nothing on a zero pivot). Taking the Schur complement of the fixed lower right block, bounded invertibility follows for all sufficiently large $c_j$. There are only finitely many targets, so use the same choice for all. This proves (1) without comparing higher-order remainders at different amplitude scales.

## 5. Real-rooted modulation and the basis

For a real parameter $\epsilon$ near zero use the exponential polynomials
\[
  F_j(\zeta)=
  \begin{cases}
  \sin(\pi\zeta)-\pi\epsilon c_j
          \cos(2\pi(1/2-\tau_j)\zeta),&1\le j\le M,\\
  \sin(\pi\zeta),&M<j\le N.
  \end{cases}
\]
They have only simple real roots $\zeta_{m,j}$, one near each $m\in\mathbb Z$. To verify this, fix a disk radius $\rho\in(0,1/4)$ about each integer. Outside the disks $|\sin(\pi\zeta)|\ge C_\rho\exp(\pi|\operatorname{Im}\zeta|)$, by periodicity of the modulus, compactness at bounded heights and the explicit sine formula at large heights. The perturbing cosines have strictly smaller exponential type since $0<\tau_j<1/4$. Thus for small $|\epsilon|$ the perturbation is strictly smaller everywhere outside the disks and on their boundaries. Rouché gives exactly one root counting multiplicity per disk and none elsewhere; conjugation makes it real. On the real line the root displacement is $O(|\epsilon|)$ uniformly, by the sine lower bound in a radius-$\rho$ interval about each integer. Expansion gives
\[
 \zeta_{m,j}-m
      = \epsilon c_j\cos(2\pi m\tau_j)+O(\epsilon^2),
                          \qquad 1\le j\le M,                    \tag{2}
\]
uniformly in $m$: the factor $(-1)^m$ in the derivative of the sine cancels the same factor in the cosine at $m$. The remaining carriers are unchanged.

On each $E_i$ take frequencies $\theta_j+\zeta_{m,j}$. In the folded coordinates their synthesis is
\[
          A+2\pi i\epsilon\sum_{j=1}^M c_j T_j+O(\epsilon^2)
                                                        \tag{3}
\]
in operator norm. In fact multiplying the original input coefficients by the displacements is a diagonal operator of norm $O(|\epsilon|)$, and its linear term acts in each carrier's Fourier coordinate by the translated average in $T_j$. Expand the remaining exponential $e((\zeta_{m,j}-m)x)$ in powers: the $l$th operator term is $A$ preceded by the $l$th power of the displacement multiplier and followed by multiplication by $(2\pi i x)^l/l!$. Boundedness of the sets $E_i$ gives a convergent operator series and a uniform $O(\epsilon^2)$ tail; the linear-term replacement uses the uniform remainder in (2).

Split the input as $\mathcal H_0^\perp\oplus\mathcal H_0$ and the output as $\operatorname{ran} A\oplus\mathcal P_0$. The upper left corner of (3) stays invertible, and the two off-diagonal corners are $O(\epsilon)$. The lower right Schur complement is $2\pi i\epsilon$ times (1) plus $O(\epsilon^2)$ in norm. Thus (3) is invertible for every sufficiently small nonzero $\epsilon$, simultaneously for all the targets. This includes the case where no pivots are needed, in which $A$ itself is invertible.

Scale back, setting
\[
             \lambda_{Nm+j-1}=(N/L)(\theta_j+\zeta_{m,j}).
\]
They have the claimed Riesz basis properties by dilation. In §3 choose the offsets so close to $(j-1)/N$ that their scaled errors are less than $\min(\delta/2,1/(8L))$. After the above finite choices, take $|\epsilon|$ small enough that the scaled root displacements are less than the same quantity. Then the frequencies are separated and have the promised displacement bound. The finite exponential polynomial
\[
                    \prod_{j=1}^N F_j\big((L/N)z-\theta_j\big)
\]
has exactly these roots, all real and simple. The Fourier quasicrystal conclusion is therefore precisely [Olevskii–Ulanovskii, Theorem 1(i)](https://numdam.org/item/10.5802/crmath.142.pdf). Finally the convolution of this counting measure with any smooth compactly supported function is a uniform limit of trigonometric polynomials: the Fourier-transform point masses multiplied by the rapidly decreasing Fourier transform of the test function are absolutely summable, since the total variation of the transformed measure is tempered. This is Bohr almost periodicity.

The construction is for each prescribed **finite** family, not a single universal frequency set for all interval unions of a given measure.

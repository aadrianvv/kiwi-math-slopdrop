# Uniform dimension reduction for the proportional-index functional

Use (1)–(7) of [the proportional-index variational note](PROOF.md). For a positive semidefinite matrix $G$ of size $m$, put
$$
 B(G)=\max_{\epsilon_i=\pm1}\epsilon^TG\epsilon,\quad
 W_a(G)=\mathbb E_{J\sim{\rm Bern}(a)}\sqrt{\det G_{JJ}},\quad
 F_a(G)=e^{a(m-B(G))/2}W_a(G).
$$
Write $\Lambda_D(a)$ for the maximum of $F_a$ on singular positive semidefinite matrices of size at most $D$ and $\Lambda(a)=\sup_D\Lambda_D(a)$.

**Theorem.** On any compact interval $K\subset(0,1)$, uniformly for $a\in K$,
$$
            0\le\Lambda(a)-\Lambda_D(a)\le C_KD^{-1/4}.
\tag{1}
$$
Consequently the unrestricted maximum $M_{N,k}$ of the variational note satisfies
$$
                M_{N,k}=\Lambda(k/N)+O_K(N^{-1/4})
                  \qquad(k/N\in K)
\tag{2}
$$
by its sandwich (5) with $D=\lfloor N/2\rfloor$. Thus size $O_K(\varepsilon^{-4})$ suffices for additive accuracy $\varepsilon$ in the limiting functional. This is a dimension bound, not a polynomial-time global optimization algorithm. Neither exponent is claimed sharp.

The proof compresses the diffuse coordinates of a kernel vector into a small symmetric block. The law used to compare diameters must have the prescribed means **exactly**: an error in a mixed term could otherwise be magnified by the head dimension.

## 1. A prescribed-mean sign law

Let $M$ be a sufficiently large integer, let $v$ be a unit vector of any finite size with $\|v\|_\infty\le M^{-1}$, and $|t|\le\sqrt M$. There is a random sign vector $\xi$ such that
$$
    \mathbb E\xi=t v,\qquad
    \left\|{\rm off}\left(\mathbb E\xi\xi^T-(t^2-1)vv^T\right)
                            \right\|_{\rm F}\le C/M .
\tag{3}
$$
Here $\operatorname{off}$ zeroes the diagonal, which is **not** covered by this estimate.

**Proof.** Start with independent signs of means $\mu_i=t v_i$, put $X_i=\xi_i-\mu_i$, and tilt their law by $\exp[-M(\sum v_iX_i)^2/2]$, normalizing it to a probability. Denote the intermediate law by a tilde.

Gaussian Fourier inversion expresses unnormalized expectations, up to a common constant, as integrals against $e^{-z^2/(2M)}dz$ of products of the one-coordinate characteristic functions $\psi_i(z)=\mathbb E e^{izv_iX_i}$. Insertions of $X_i$ replace their factors by $\chi_i(z)=\mathbb E X_i e^{izv_iX_i}$. For any set $S$ of at most two omitted coordinates, write $\Psi_S=\prod_{i\notin S}\psi_i$. Uniformly for $|z|\le cM$ with a sufficiently small absolute $c$,
$$
 \begin{split}
 |\Psi_S| &\le e^{-c' z^2},\\
 |\Psi_S-e^{-z^2/2}| &\le
  C e^{-c' z^2} M^{-2}[(1+t^2)z^2+|t|\,|z|^3+z^4],\\
 |\operatorname{Im}\Psi_S| &\le
  C e^{-c' z^2} M^{-2}(|t|\,|z|^3+z^4).
 \end{split}
\tag{4}
$$
Indeed $|\psi_i|^2=1-(1-\mu_i^2)\sin^2(zv_i)$, and the omitted squared mass is at most $2/M^2$. In the logarithm the quadratic term is $-(1-\mu_i^2)z^2 v_i^2/2$, the cubic term is imaginary of size $O(|\mu_i|\,|zv_i|^3)$ because $\mathbb E X_i^3=-2\mu_i(1-\mu_i^2)$, and the remainder is $O(|zv_i|^4)$ by boundedness. Sum using $\sum v_i^4\le M^{-2}$. To compare exponentials, interpolate between the two logarithms, whose real parts are both at most $-c'z^2$; for the imaginary part use $|\sin s|\le |s|$.

Likewise, for $|z|\le cM$,
$$
 \chi_i(z)=izv_i(1-\mu_i^2)
      +O\big(|v_i|M^{-2}(|t|z^2+|z|^3)\big).
$$
Globally $|\chi_i|\le |zv_i|$ by subtracting one in the exponential. The integrals outside $|z|\le cM$ are therefore exponentially small, retaining factors $|v_i|$ for each insertion.

The normalizing integral is $\int e^{-(1+1/M)z^2/2}dz+O((1+t^2)/M^2)$, bounded below by a positive constant. For a single insertion take real parts, using the imaginary estimate of (4) on the linear term. For two distinct insertions the main integral is $-v_i v_j$ times the Gaussian second moment integral, whose ratio to the Gaussian mass is $(1+1/M)^{-1}$. Integrating the displayed errors gives
$$
 |\widetilde{\mathbb E}X_i|\le C|v_i|(1+|t|)M^{-2},\qquad
 |\widetilde{\mathbb E}X_iX_j+v_i v_j|\le C|v_i v_j|/M\quad(i\ne j).
$$
This proves the second part of (3) for the tilted law after adding back the means. Its mean differs from $tv$ by a vector $b$ of norm at most $C(1+|t|)M^{-2}$.

If $b\ne0$, mix the tilted law with weight $1-\theta$ and independent signs of means $tv-(1-\theta)b/\theta$ with weight $\theta=4|b|$. These means lie in $[-1,1]$ since $\|tv\|_\infty\le M^{-1/2}$. This restores the exact mean. The off-diagonal second moment of the correction law differs from the target by Frobenius norm $O(1+|t|)$ by expanding the outer product with a mean correction of bounded norm. Thus mixing costs $O((1+|t|)^2/M^2)=O(1/M)$. For $b=0$ no change is needed. $\square$

## 2. The compression

Fix a positive superlevel $F_a(G)\ge c_K$ small enough to include all near-optimal competitors, using the size-one zero matrix as a lower bound. By (6)–(7) of the variational note,
$$
                   \|G-I\|_{\rm F}\le C_K,\qquad F_a(G)\le1 .
\tag{5}
$$
Take a unit vector in $\ker G$. If the matrix already has size at most $2M^4+M$, nothing is needed. Otherwise keep as head indices the $M^4$ largest absolute kernel coordinates and also the $M^4$ largest diagonal deviations $|G_{ii}-1|$. The head size $l$ is at most $2M^4$. Write
$$
   G=\begin{pmatrix}A&C\\ C^T&H\end{pmatrix},\qquad
   m=l+q
$$
with $q$ the tail size. The remaining kernel coordinates have absolute value at most $M^{-2}$, and the tail satisfies
$$
                    \max_i|H_{ii}-1|\le C_K M^{-2}.
\tag{6}
$$

### 2.1. Small kernel tail

If the remaining kernel mass in Euclidean norm is at most $1/M$, the minimum eigenvalue $\lambda$ of $A$ is $O_K(M^{-2})$. Indeed the head part $z$ of the kernel vector has squared norm at least $1-M^{-2}$ and $z^TAz$ equals the tail quadratic energy by the kernel equation. Drop that eigenvalue to zero, obtaining $A'\preceq A$.

We have $B(G)\ge B(A)+\operatorname{tr}H$ by averaging tail signs. The wedge product bound on splitting head and tail, followed by the determinant estimate of the variational note, gives
$$
      W_a(G)\le W_a(A) W_a(H)
                 \le W_a(A)e^{a(\operatorname{tr}H-q)/2}.
$$
Hence $F_a(G)\le F_a(A)$. By $\sqrt s-\sqrt t\le\sqrt{s-t}$ for $s\ge t\ge0$, Jensen and the principal minor determinant identity,
$$
  \big(W_a(A)-W_a(A')\big)^2
       \le\det((1-a)I+aA)-\det((1-a)I+aA')
       \le C_K\lambda\, e^{a(\operatorname{tr}A-l)} .
$$
For the last step expand the one changed eigenvalue factor and bound the product of the others by the exponential of their summed deviations. As $B(A')\le B(A)$ and $B(A)\ge\operatorname{tr}A$, we get $F_a(A')\ge F_a(G)-O_K(1/M)$.

### 2.2. Retaining one tail direction

Otherwise normalize the tail part of the kernel vector to $v$, so $\|v\|_\infty\le1/M$. Write $y=Cv$, $\beta=v^THv$, let $u$ be the all-ones unit vector of size $M$, and form
$$
       G'=\begin{pmatrix}
               A&y u^T\\
               u y^T&I_M+(\beta-1)uu^T
           \end{pmatrix}.
\tag{7}
$$
This is positive semidefinite: it is the compression of $G$ to the head and direction $v$, with identity added on the orthogonal complement in the new tail. It is still singular since the original kernel vector lay in that compression subspace.

Put $L=\operatorname{tr}H-q-(\beta-1)$. For any head signs $s$ and any new tail signs $\tau$, set $t=u^T\tau$, so $|t|\le\sqrt M$. Use the law (3) on the original tail, keeping $s$ fixed. The mixed term is exactly $2t s^Ty$, and
$$
 \mathbb E\xi^T H\xi
     =\operatorname{tr}H+(t^2-1)(\beta-1)+O_K(1/M).
$$
Indeed (3) pairs with $\operatorname{off}(H)$ of bounded Frobenius norm, and replacing $\sum_i v_i^2 H_{ii}$ by one costs $O_K((1+t^2)/M^2)$ by (6). Compare with the energy of $(s,\tau)$ for (7), whose tail part is $M+(\beta-1)t^2$. Maximizing over the latter signs gives
$$
                 B(G')\le B(G)-q+M-L+O_K(1/M).
\tag{8}
$$

To compare volumes, first fix a selected head set $J$ and average over the original Bernoulli tail $T$. Write $B_0=(1-a)I+a H$ and $b_0=1-a+a\beta$. Expansion on the tail diagonal followed by the Schur complement gives
$$
 \mathbb E_T \det G_{J\cup T,J\cup T}
 =\det B_0\,\det(A_{JJ}-a C_{J,:} B_0^{-1} C_{J,:}^T).
\tag{9}
$$
Equivalently expand the block matrix with top-left block $A_{JJ}$, mixed block $\sqrt a C_{J,:}$ and bottom block $B_0$. In the direction $v$ and its orthogonal complement, the determinant bound by diagonal blocks gives
$$
      \det B_0\le b_0 e^{aL}.
$$
Indeed on the complement the summed eigenvalue deviations of the compression of $H$ equal $L$. Also $B_0^{-1}\succeq vv^T/b_0$ by Cauchy–Schwarz. Both Schur complements in the resulting comparison are positive semidefinite; enlarging in this order cannot decrease the determinant. Thus, defining
$$
      f_J(p)=(1-p+p\beta)\det A_{JJ}
                          -p\,y_J^T\operatorname{adj}(A_{JJ})y_J,
$$
with the second term zero for an empty head set, (9) implies
$$
             \mathbb E_T\sqrt{\det G_{J\cup T,J\cup T}}
                          \le e^{aL/2}\sqrt{f_J(a)}.
\tag{10}
$$
Here we used Jensen and the rank-one determinant formula, valid also for singular principal matrices.

For the new tail, conditional on a selected subset $T'$ of size $pM$, the corresponding determinant of $G'$ is exactly $f_J(p)$: rotate the selected part of $u$ to one coordinate and use its squared norm $p$. Both endpoints of this affine function are nonnegative. If $f_J(a)>0$, divide by this value and let $X=f_J(|T'|/M)/f_J(a)$. Then $\mathbb EX=1$ and $\operatorname{Var}X=O_K(1/M)$, since nonnegativity at both endpoints bounds the normalized slope by $1/\min(a,1-a)$. As $2\mathbb E(1-\sqrt X)=\mathbb E(1-\sqrt X)^2\le\mathbb E(1-X)^2$,
$$
           W_a(G')\ge(1-O_K(1/M))e^{-aL/2}W_a(G).
\tag{11}
$$
This also handles $f_J(a)=0$, which contributes nothing to (10). The factor $e^{-aL/2}$ in (11) cancels exactly against the diameter gain in (8) after including the size change in (3) of the variational note. We obtain $F_a(G')\ge F_a(G)-O_K(1/M)$.

In both cases a singular matrix of size at most $2M^4+M$ suffices, independently of the original size. Taking the supremum over all starting matrices on the superlevel and then choosing $M=\lfloor(D/3)^{1/4}\rfloor$ proves (1), enlarging the constant for bounded $D$. This proves the claims. $\square$

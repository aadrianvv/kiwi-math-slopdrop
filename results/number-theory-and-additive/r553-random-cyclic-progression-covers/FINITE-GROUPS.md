# Unrestricted covers: extension to all finite groups

*Companion to the [cyclic proof](UNRESTRICTED.md), extending the same lower-bound argument.*

## Claim and order conventions

Let $G$ be **any** finite group of order $n$ and let $S$ be a uniform $k$-subset, $1\le k<n$. Use the product $ST=\{st:s\in S,\ t\in T\}$, and define
$$
          \kappa_{\rm right}(S)=\frac{k}{n}\min\{|T|:ST=G\}.
$$
Put $H=k^2/n$, $p=k/n$ and $\ell=-\log(1-p)$. If $H\to\infty$, the bound
$$
     \kappa_{\rm right}(S)\ge\frac p\ell
                 (\log H-3\log\log H-A)
$$
holds with high probability, for an absolute $A$, uniformly over the group structure. The left-translate statement follows on replacing $S$ by the equally distributed $S^{-1}$ and inverting products. Both bounds hold simultaneously with high probability by the union bound.

We use the parameters and stages in the companion proof. Here are all the changes needed; no commutativity is required.

## 1. Reading and encoding

For fixed $U$, the condition $y\notin SU$ reads the positions $yu^{-1}$, $u\in U$, of the sample. Each position occurs exactly $|U|$ times across the tests, so Section 2 is unchanged. Use the energy
$$
    E(V)=|\{(a,b,c,d)\in V^4:ab^{-1}c=d\}|.
$$
In Section 3 sample $Y_i=a_i b_i^{-1}$ for independent uniform $a_i,b_i\in V$ and independently $Z_j$ uniform on $V$. Use the dictionary of products $Y_i Z_j$ in this order. For each target $d$, the probability of a hit is its triple representation count divided by $|V|^3$, and the maximum atom of either list distribution is at most $1/|V|$. Thus the same variance bound, removal size and cumulative description count hold.

## 2. Replacement for Section 4.1

Give real functions on $G$ the inner product from uniform measure. Define orthogonal permutation operators $P_r f(x)=f(xr)$. Then
$$
          P_a P_b=P_{ab},\quad P_b^*=P_{b^{-1}},\quad
          \operatorname{tr}(P_r)=n\,1_{\{r=1_G\}}.
$$
For the average operator $M_R=|R|^{-1}\sum_{r\in R}P_r$ we obtain
$$
 \operatorname{tr}\big((M_RM_R^*)^2\big)
      =\frac{n E(R)}{|R|^4}\le k L^3\rho^{1-4/32},                       \tag{A}
$$
under the same energy and size assumptions as in Section 4.1, namely $E(R)\le\rho t^3$ and $|R|\ge\rho^{1/32}m$. The trace equals the sum of fourth powers of the singular values.

**Short operator approximation.** For any $r_1,\ldots,r_b$ and independent fair signs $\epsilon_i$, set $X=\sum_{i=1}^b\epsilon_i P_{r_i}$. For integer $h\ge1$,
$$
   \mathbb E\|X\|_{\rm op}^{2h}
      \le\mathbb E\operatorname{tr}((XX^*)^h)
      \le n(2h-1)!!\,b^h\le n(2h)^h b^h.                                \tag{B}
$$
Indeed, a word with any index occurring oddly has expectation zero. Each remaining word admits a partition into identical-index pairs, hence the pairing count is an upper bound. Each trace has magnitude at most $n$ by orthogonality. This proof applies to any lists of orthogonal matrices.

Now sample the $r_i$ independently from $R$, and put $M'=b^{-1}\sum_i P_{r_i}$. Subtract an independent copy inside the norm by Jensen, randomize the swaps of the paired samples by independent signs, and apply the triangle inequality. This gives
$$
       \mathbb E\|M'-M_R\|_{\rm op}\le2b^{-1}\mathbb E\|X\|_{\rm op}
                                    \ll\sqrt{\log(2n)/b},
$$
by (B) with $h=\lceil\log(2n)\rceil$. Thus a list of length $O(\rho^{-1/4}\log(2n))$ can be chosen with $\|M'-M_R\|_{\rm op}\le\rho^{1/8}/4$.

Let $\mathcal V$ be the span of left singular vectors of $M'$ of singular value at least $\rho^{1/8}$, and $\Pi$ its orthogonal projection. Each corresponding right singular vector $v_i$ has $\|M_R v_i\|_2\ge3\rho^{1/8}/4$. Orthogonality gives
$$
 \sum_i\|M_R v_i\|_2^4
    \le\sum_i\|M_R^*M_R v_i\|_2^2
    \le\operatorname{tr}((M_RM_R^*)^2).
$$
Hence (A) implies $\dim\mathcal V\ll kL^3\rho^{3/8}$. Also $\|(I-\Pi)M_R\|_{\rm op}\le2\rho^{1/8}$. The space is determined by the sampled list, so its log-count is $O(\rho^{-1/4}\log^2 n)$.

For any $|F|\le1$ take $g=M_R F$ and clip $\Pi g$ to $[-1,1]$ to obtain $g_0$. Then $\|\Pi g\|_2\le1$ and $\|g-g_0\|_2\le2\rho^{1/8}$. These are the precise estimates used in (9)–(10) of the companion.

## 3. Sampling, parity, and survival

In Section 4.2 use an orthonormal basis $f_1,\ldots,f_D$ of $\mathcal V$ in place of the selected characters. The coefficient vectors still have Euclidean norm at most one. The signed-sample comparison uses
$$
    \mathbb E_{X,\epsilon}\sum_{j=1}^D
          \left|\sum_{i=1}^a\epsilon_i f_j(X_i)\right|^2=aD
$$
for uniform independent $X_i$, by orthonormality. It is enough to take expectation over both signs and samples; no entrywise bound on the basis vectors is needed. Bounded differences uses only the **clipped** functions. Uniformity, conditioning and the small-error union bounds are therefore unchanged.

Write $W(U)=G\setminus SU$, let $B$ denote the blue points, and take $F_U(y)=(-1)^{|\{(b,u)\in B\times U:bu=y\}|}$. The candidate witnesses are precisely the distinct sampled points in $yU^{-1}$. At $y=sr$ with $r\in R$ and $U\cap R=\varnothing$, the point $s$ is not a witness: $su=sr$ would imply $u=r$ by left cancellation. Thus fixing $s$ red does not affect witness parity. This proves exactly the same color average as Section 4.3, with $s+r$ replaced by $sr$. Finally, every point of $W(U)$ lost on adjoining $R$ has a representation $sr$; the multiplicative survival argument in Section 5 uses only this fact. This proves the claim.

## Comparison

[Bollobás–Janson–Riordan, §§4 and 7](https://arxiv.org/pdf/0910.3815#page=8) already treat arbitrary finite groups in the near-linear worst-efficiency range and state Newman's read-degree bound in Remark 4.3. The new scope is the same near-quadratic lower range as in the cyclic proof, without commutativity. The short operator approximation is routine spectral sampling, not an independent priority claim: compare [Alon–Roichman, *Random Cayley graphs and expanders*](https://doi.org/10.1002/rsa.3240050203) and [Landau–Russell, *Random Cayley graphs are expanders: a simple proof*](https://www.kurims.kyoto-u.ac.jp/EMIS/journals/EJC/Volume_11/PDF/v11i1r62.pdf). Estimate (B) and the symmetrization above are supplied explicitly, including the non-self-adjoint case.

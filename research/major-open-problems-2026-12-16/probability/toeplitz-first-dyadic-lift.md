# First dyadic lift of random binary Toeplitz/Hankel matrices

Research draft; this is **not** asymptotic nonsingularity. For H_n=(ξ_(i+j))_(0≤i,j<n) with iid fair bits, fix k≥1. Given mod-2 corank k, the normalized first Schur lift on the kernel is an asymptotically uniform binary k×k Hankel matrix in the canonical consecutive-shift basis described below, with error O_k(e^(−c_k n)) in total variation. Consequently
* Pr(4 divides det H_n)=5/16+O(e^(−c n));
* limsup Pr(8 divides det H_n)≤17/64;
* limsup Pr(det H_n=0 over Q)≤1/4.
Reversing columns transfers all statements to random binary Toeplitz matrices, not to the hypothesized limit zero. No assumptions about correlation between bits at different n. The real question appears in [a 2013 MathOverflow thread](https://mathoverflow.net/questions/128961/probability-of-random-0-1-toeplitz-matrix-being-invertible) and a [2014 follow-up](https://mathoverflow.net/questions/154811/probability-a-random-toeplitz-matrix-is-singular). Elkies 2002 Fourier criterion for fixed nonuniform finite-field input requires ||μ̂||₁<√p, which fair binary input fails for all odd primes; see https://nyjm.albany.edu/j/2002/8-5.html. Uniform finite-field rank formulas are prior.

## 1. Canonical rank stratum and distribution of the recurrence

Work first over F₂. Let r=n−k, let d be the largest order of a nonsingular leading principal submatrix (d=0 if none), and let h=t^d+Σ_(i<d)h_i t^i be the monic recurrence from the first leading d×d system, h=1 if d=0. Write b=r−d≥0. The sequence obeys this recurrence on indices j=0,…,n+k−2, i.e. Σ_i h_i ξ_(i+j)=0, extending a forward recurrence through bit number 2n−b−2 inclusive. This is precisely García-Armas–Ghorpade–Ram https://arxiv.org/pdf/1011.1760 Lemma 5.5 (zero-based conversion), with their Lemma 5.2 when d=0. It follows that the k shifted vectors h,th,…,t^(k−1)h belong to the kernel and are a basis: max convolution start n−1+k−1=n+k−2, degree d+k−1≤n−1, and all have distinct leading terms.

Here is the conditional distribution on a canonical h: let A=F₂[t]/h of dimension d and choose linear functional ℓ on it to encode the first d values. Set σ_j=ℓ(t^j) for all j≥0, the full forward extension. Before rank/d conditioning, each of the 2^d initial options is equally possible and final b bits are independent uniform after forcing the n+k−1 recurrence outputs; overall Pr(condition recurrence for h)=2^(−(n+k−1)), for every h with d≤r. The conditioning that h is canonical at rank r is equivalent to:
(i) ℓ(PQ) is a nondegenerate pairing on A, since H_d is precisely its matrix;
(ii) if b>0, the first defect ξ_(2n−b−1)−σ_(2n−b−1) is 1. Indeed the full H is its core moment matrix H(σ), rank d if (i) holds, plus the defect supported in the last b×b square. That corner defect has full rank b iff its first anti-diagonal entry is nonzero (else rank≤b−1). The two column spaces are independent: any vector from the core space is itself a moment evaluation ℓ(t^i g) for some g and if all its first d coordinates vanish then g=0 by (i); vectors supported in the last b coordinates have those first d coordinates zero. Symmetry and rank factorization give additive ranks (combined column bases form a tall full rank matrix U; represent each matrix on its own column basis by an invertible symmetric coefficient block, and U D Uᵀ has full combined rank). For d+1≤j<n+1, the leading core of H_j has rank≤d and the nonzero corner defect there has rank at most max(0,2j−2n+b)<j−d, because j≤n and d+b=r<n. Thus no leading principal order exceeds d. The converse d=0 uses the rank of the trailing triangular corner, and the zero-dimensional A is innocuous (such h will be exceptional). Nearest tail condition simply fixes one of b independent bits after specifying ℓ, so ℓ is uniform over the nondegenerate functionals.

Concretely identify A^* with A by ℓ_g(x)=ℓ_0(gx), with ℓ_0 the coefficient of t^(d−1). Its pairing is perfect: a nonzero polynomial P of degree j tested against t^(d−1−j) gives its leading coefficient. Then (i) is precisely g a unit. For h=t^l f with f(0)=1 and f monic degree s=d−l, Chinese remainder splits the t-primary and f-primary components (drop a zero component). Uniform units on A project to uniform units on E=F₂[t]/f. Every moment in the Schur entries and polar forms below has index ≥2l and ignores the t-primary component. On E, coordinate expressions will use t invertible.

## 2. First Schur lift and its characters

Choose as columns of an integer change-of-basis matrix the binary shift vectors h,t h,… plus any basis of a complement mod 2, lifted to integer vectors. The matrix is invertible over Z₂. The Gram form of H on the complement is invertible mod 2 because the whole radical is precisely K. In block form the cross block is divisible by 2, so the Schur complement on K is even, and after dividing it by 2 its reduction mod2 is just the restriction of H to the lifted shift vectors divided by 2. The Schur correction enters only at order 4. Thus the first lift is k×k binary Hankel with entry Q_(a+b), where for 0≤j≤2k−2,
Q_j=(1/2)Σ_(i,i′) h_i h_(i′) ξ_(i+i′+j) mod 2.
All entries are integers before reduction because Hh=0 modulo 2. Their underlying sequence indices lie between 2l and 2d+2k−2≤2n−b−2, i.e. within the recurrence region; they depend solely on ℓ on E.

For a nonzero λ∈F₂^(2k−1), the sum Q_λ=Σ_j λ_j Q_j is a quadratic function on E^*: each ξ_a depends linearly there over F₂, and lifting a binary XOR gives integer sum minus twice pair interactions modulo 4. More directly if linear forms ξ_a(ℓ), ξ_a(ℓ′) are lifted as bits, ξ_a(ℓ+ℓ′)=ξ_a(ℓ)+ξ_a(ℓ′)−2ξ_a(ℓ)ξ_a(ℓ′), proving its polar form is
B_λ(ℓ,ℓ′)=Σ_(j,i) λ_j h_i ξ_(2i+j)(ℓ) ξ_(2i+j)(ℓ′).
Indeed in the double i,i′ sum modulo 2 only equal indices survive. No assumption of independent recurrence bits beyond the initial ℓ is made.

View these bilinear forms as tensors in E⊗E. Write T(U)=(t⊗t)U; multiplication by t is invertible and preserves tensor matrix rank. Up to the invertible factor T^(2l), B_λ=λ(T)B where B=Σ_(i=0)^s f_i t^(2i)⊗t^(2i). Apply λ(T) once more; commutativity and characteristic 2 give λ(T)^2=λ(T²), so the result is the image of the diagonal tensor Σ_j (fλ)_j t^j⊗t^j under Frobenius on both factors. The elements 1,t,…,t^(s−1) are a basis, and at most deg λ+1 further exponents occur (j≥s); these add at most that many to rank in either direction, hence rank before Frobenius ≥wt(fλ)−2(deg λ+1). The Frobenius kernel has dimension δ=Σ_P deg(P) floor(v_P(f)/2), since f|g² iff each v_P(g)≥ceil(v_P(f)/2). Applying Frobenius to both sides loses at most 2δ in tensor rank. Finally rank(λ(T)B_λ)≤wt(λ) rank(B_λ). In particular
rank(B_λ) ≥ [wt(fλ)−2(deg λ+1)−2δ]/wt(λ).
The second application of λ(T) is what avoids possible mixed-even/odd parity cancellations. The bottom k×k residual is uniform in the indicated basis, not independent entry by entry on the full square.

## 3. Bad recurrences and unit conditioning

Exclude h for which some fλ has ≤n/4 nonzero coefficients or δ>n/16. For fixed k only O_k(1) nonzero λ. For the first type, multiplication by λ is injective on polynomials and the product degree is at most n+O_k(1); choices of l and degree introduce no more than a polynomial factor. Binary entropy H₂(1/4)<1 bounds their total number by O_k(2^((1−c)n)). For the second type some monic polynomial D of degree δ>n/16 has D² | h. Union over D: at fixed degree δ there are 2^δ monic polynomials and at most 2^(n−2δ) possible h of degree<n per divisor, so the count is O(2^(n−n/16)). Each fixed h occurs with probability at most 2^(−(n+k−1)), as above. Since k fixed and Pr(corank k) is a positive constant for n>k, bad h cost exponentially small even after conditioning. For good h the polar rank is ≥c_k n for all λ≠0 and large n.

On the full linear space E^*, a quadratic additive character of polar rank R has average of modulus at most 2^(−R/2), by squaring and summing the polar character (only its radical can contribute). Restricting to any subspace of codimension a costs at most 2a in rank. Under the identification ℓ=ℓ_g, use inclusion-exclusion over distinct irreducibles P|f for g a unit. The subspace D|g for each squarefree divisor D of f has codimension deg D=a, so its contribution to the unconditional average is at most 2^(−a)·2^(−(R−2a)_+/2)≤2^(−R/2). There are 2^ω terms, and the unit density is ∏_(P|f)(1−2^(−deg P))≥2^(−ω). Thus conditional bias is bounded by 2^(2ω−R/2). Uniformly for deg f≤n, ω=o(n): at degrees≤(log₂ n)/2 there are at most 2√n monic choices, and each higher factor costs > (log₂ n)/2 degrees. This gives exponentially small bias for fixed k and every nontrivial λ. Fourier inversion on F₂^(2k−1) proves the stated total variation convergence.

## 4. Consequences and remaining obstruction

By prior Daykin finite-field rank counts, as restated in García-Armas–Ghorpade–Ram Theorem 5.1, for 1≤k<n the probability of mod2 corank k is 3·2^(−2k−1), and corank≥k is 2^(−2k+1). If k=1, 4 divides det exactly if Q₀=0; if k≥2 the determinant is automatically divisible by 4, and k=0 is odd. This gives 5/16 with exponential error. Mod8, k≥3 contributes exactly 1/32, k=2 contributes asymptotically (3/32)/2 because the size-two first lift is singular with probability 1/2, and k=1 contributes at most 3/16+o(1), so the upper bound is 17/64. For actual singularity, every fixed k≥1 requires singularity of the first lift; the limiting conditional probability for that necessary condition is 1/2 for each k, again by Daykin. Bound high k by the unconditioned geometric tail, then send the cutoff to infinity. The resulting limsup bound is 1/4.

This only gives the first carry Schur law. In particular k=1 with Q₀=0 remains: the next bit already includes the Schur correction (Hh/2)ᵀ·(odd complement)^(−1)·(Hh/2) modulo 2. In recurrence field components this is evaluation against an ℓ-dependent characteristic vector involving inverse square roots of the unit parameter, not a quadratic polynomial in ℓ. The first-lift Fourier analysis cannot simply be iterated. Proving every fixed carry decorrelates (or a different full mechanism) remains needed for limsup zero. Priority remains provisional; the analytic argument is independent of the enumeration below.


## 5. Independent small-order replay

Unit-pivot elimination modulo four, with both row and column swaps, counts exactly. When the remaining block has no unit, every entry is even. A remaining block of size at least two then has determinant divisible by four; for a single entry one checks equality to zero modulo four.

```cpp
#include <cstdio>
#include <algorithm>
int M[12][12];
bool div4(unsigned a,int n){
  for(int i=0;i<n;++i)for(int j=0;j<n;++j)M[i][j]=(a>>(i+j))&1;
  for(int k=0;k<n;++k){
    int r=-1,c=-1;
    for(int i=k;i<n&&r<0;++i)for(int j=k;j<n;++j)
      if(M[i][j]&1){r=i;c=j;break;}
    if(r<0)return k+1<n || !M[k][k];
    for(int j=k;j<n;++j)std::swap(M[r][j],M[k][j]);
    for(int i=k;i<n;++i)std::swap(M[i][c],M[i][k]);
    for(int i=k+1;i<n;++i){
      int m=M[i][k]*M[k][k]; // an odd unit is its own inverse mod 4
      for(int j=k+1;j<n;++j)M[i][j]=(M[i][j]-m*M[k][j]+64)%4;
    }
  }
  return false;
}
int main(){
  for(int n=3;n<=10;++n){
    unsigned all=1u<<(2*n-1), count=0;
    for(unsigned a=0;a<all;++a)count+=div4(a,n);
    std::printf("%d %u/%u\n",n,count,all);
  }
}
```

Counts from $n=3$ through 10: 13/32, 50/128, 182/512, 716/2048, 2744/8192, 10728/32768, 42116/131072, 166972/524288. These small cases illustrate the approach to 5/16 but do not enter the proof.

# Exactly when the leading real monomial rank equals the complex coefficient

Let \(M=\prod_{i=1}^k x_i^{a_i}\), with fixed positive integers \(a_1\le\cdots\le a_k\), and let \(z\) be a new variable. Set \(p_i=a_i+1\), \(p=p_1\), and \(N=\prod_{i=2}^k p_i\) (empty product one). By [Carlini–Catalisano–Geramita 2012, Theorem 3.1](https://doi.org/10.1016/j.jalgebra.2012.07.028), the complex rank of \(Mz^B\) is \(N(B+1)\) for all sufficiently large B.

**Theorem.** The leading real rank equals N if and only if the least exponent is 1 or it occurs exactly once. In all other cases
\[
             R_{\mathbb R}(Mz^B)\ \ge\ (N+1)B-O_M(1).
\]
The same dichotomy for equality to \(NB+O_M(1)\) holds for rational signed Waring rank, without asserting existence of a rational leading slope in the strict-gap case. The actual real leading slope in the repeated-minimum cases of three or more fixed variables is not evaluated here.

The unique-least equality is the mixed-radix construction in the [fixed-form apolar-curve theorem](real-waring-growth-apolar-curves.md), valid over the rationals. The least-exponent-one case is exact for finite B by [Carlini–Kummer–Oneto–Ventura, Corollary 3.2](https://arxiv.org/pdf/1602.01151#page=4), and the rational equality follows from [Han–Moon, Theorem 1.1 and Remark 3.22](https://arxiv.org/pdf/2101.02911#page=18). The new part is the strict gap for every repeated least exponent at least two in an arbitrary number of fixed variables. The earlier tied binary case with two fixed variables already has a stronger exact slope. The [2017 exact finite-rank separation, Theorem 3.5](https://arxiv.org/pdf/1602.01151#page=5) applies even to unique least exponent greater than one, but a strictly positive finite-rank gap need not grow linearly in B; our result determines exactly when linear separation occurs. Searches by finite/asymptotic real-versus-complex monomial rank, repeated minimum, and apolar curves found no matching arbitrary-variable sloped statement.

## 1. Equality in the hyperplane-section bound

Use the existing fixed-form theorem: the real rank is \(e_*(M)B+O_M(1)\), where \(e_*(M)\) is the least degree of a reduced pure projective curve C in \(\mathbb P^k_{\mathbb R}\) whose complex irreducible components have Zariski-dense real points and whose homogeneous ideal satisfies
\[
       I_C\subset I_M=(u_1^{p_1},\ldots,u_k^{p_k})
                    \quad\text{in }\mathbb C[u_1,\ldots,u_k,w].
\]
The corresponding apolar scheme is supported at \(O=(0:\cdots:0:1)\). We prove that no such C of degree N exists if \(p\ge3\) and \(p_i=p\) for any \(i\ge2\).

Let \(C'\) be the union of components of C not contained in \(u_1=0\). Since C is reduced, its homogeneous ideal satisfies \(I_{C'}=I_C:(u_1)\): taking the colon through its intersection of prime ideals removes just the primes containing \(u_1\). In particular
\[
 I_{C'}+(u_1)\ \subset\ (I_M:u_1)+(u_1)
         =J:=(u_1,u_2^{p_2},\ldots,u_k^{p_k}).
\]
The ideal J is saturated with respect to the irrelevant ideal (in fact it is \(w\)-saturated). Thus the saturation of the left ideal remains contained in J, so the hyperplane section of \(C'\) contains the Artinian scheme defined by J, of length N, supported at O. Every component of \(C'\) meets the hyperplane properly, and Bézout gives total section length \(\deg C'\). This also shows \(\deg C\ge N\) directly. If \(\deg C=N\), then \(C'=C\) and this entire hyperplane section is exactly the scheme defined by J: a containment of equal-length zero-dimensional schemes is equality. In particular \(u_1\) is nonzero on \(C\setminus\{O\}\), and every irreducible component passes through O.

## 2. Tied coordinates have constant ratio on each component

Work locally at O in the affine chart \(w=1\), with \(u_i\) denoting the resulting affine coordinates. The section equality in §1 gives
\[
             u_i^{p_i}\equiv u_1 h_i \pmod{I_{C,O}},\qquad i\ge2,
\]
where the \(h_i\) belong to the local ambient ring. All these equations may be taken over \(\mathbb R\), since the ideals and the section are real (or take real parts of representations). Since \(I_{C,O}\subset I_{M,O}\), each \(h_i\) lies in the localized colon \((I_{M,O}:u_1)=(u_1^{p-1},u_2^{p_2},\ldots,u_k^{p_k})\). Simultaneously in the local curve ring this gives
\[
 u_i^{p_i}=u_1^{p}A_i(u)+u_1\sum_{j=2}^k B_{ij}(u)u_j^{p_j},\qquad i\ge2.
\]
Here \(A_i,B_{ij}\) are regular near O. The matrix \(I-u_1B(u)\) is invertible at O. Consequently in the local curve ring
\[
                   u_i^{p_i}=u_1^p\,\widetilde A_i(u),\qquad i\ge2, \tag{1}
\]
with all \(\widetilde A_i\) regular near O.

Fix an index i with \(p_i=p\). On the normalization of any complex component, the ratio \(u_i/u_1\) is a rational function whose only possible poles lie over \(O\). At any such point (1) gives nonnegative valuation of its p-th power, so the ratio also has no pole there, regardless of the ramification or singularity of the branch. A global regular function on an integral projective curve is constant. Call the constant on each component \(c_i\). Equation (1), pulled back to the normalization and evaluated over O, gives \(c_i^p=\widetilde A_i(O)\), the **same scalar for every component**.

Componentwise real density makes \(c_i\) real: there is a real point other than O in each component, the denominator is nonzero there, and the ratio at such a point is real. Therefore at most two distinct values occur for \(c_i\), since it solves a fixed equation \(c_i^p=\widetilde A_i(O)\) over \(\mathbb R\). The corresponding product of distinct linear forms \(u_i-c_i u_1\) is nonzero and vanishes on every component. Since C is reduced it belongs to \(I_C\subset I_M\), but its degree is at most two whereas the generating degrees of \(I_M\) are at least \(p\ge3\). This contradiction proves the theorem.

## 3. The complex equality geometry

For context, over the complex numbers the same proof up to (1) shows what equality implies in the tied coordinates, without any real-density premise. If there are r least exponents, use \(i=2,\ldots,r\) for the other tied coordinates. For each such i all \(p\) distinct roots of \(c_i^p=\widetilde A_i(O)\) must occur: otherwise the product of its fewer than p corresponding linear forms is again a nonzero degree-\(<p\) apolar equation. The full Cartesian product of root choices must occur as well. If a tuple \(\tau\) is missing, the polynomial
\[
      Q_\tau=\prod_{i=2}^r\ \prod_{c\ne \tau_i}(u_i-cu_1)
\]
vanishes on every existing component, but has the box monomial \(\prod_{i=2}^r u_i^{p-1}\) with coefficient one and thus is not in \(I_M\).

Moreover the union \(C_\tau\) of components in any one tuple has degree exactly \(\prod_{i>r}p_i\). Indeed \(I_{C_\tau}=I_C:Q_\tau\), since the product vanishes on all other components and restricts nontrivially on each component with tuple \(\tau\). If \(FQ_\tau\in I_M\), reduce mod \(u_1\): multiplication by \(\prod_{i=2}^r u_i^{p-1}\) shows
\[
 F\bmod u_1\ \in\ (u_2,\ldots,u_r,u_{r+1}^{p_{r+1}},\ldots,u_k^{p_k}).
\]
This monomial ideal, together with \(u_1\), is \(w\)-saturated. Thus the \(u_1=0\) hyperplane section of \(C_\tau\) has length at least \(\prod_{i>r}p_i\) by the same saturation-inclusion argument. For the \(p^{r-1}\) tuples these lower bounds sum to N, so all are equalities. No analogous exact degree assertion above the equality threshold is made.

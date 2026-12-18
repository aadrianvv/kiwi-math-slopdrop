# Odd-characteristic symplectic coprime commutators: semisimple elements and one-sign Jordan classes

Research draft, 18 December 2026. Proof checked independently internally; not externally refereed.

Use the convention [X,Y]=XYX^{-1}Y^{-1}. For the original question see [Shumyatsky, Kourovka Notebook Problem 18.117](https://eprints.maths.manchester.ac.uk/2087/1/18tkt.pdf#page=141). Let q be any odd prime power, p its characteristic, and n≥1.

**Theorem.**
1. If an element g of Sp(2n,q) has no odd-sized Jordan block at eigenvalue −1, then for every odd prime ℓ dividing q−1 it is [X,Y] with |X|=ℓ and ℓ∤|Y|. Thus this applies projectively if either lift has no odd-sized block at −1.
2. If q≡1 mod 4, every semisimple element of PSp(2n,q) is [x,y] with x an involution and y of odd order. More generally the same holds if a lift g has no odd-sized block of size >1 at −1, and has at least as many size-one blocks at +1 as at −1. This includes all lift targets without odd −1 blocks, even when q−1 is a power of two. In this part use lifts X,Y with X²=−I and |Y| odd; a semisimple target admits the indicated choice of sign of lift.

These are order-controlled results in arbitrary rank, not all elements in odd characteristic. In particular general simultaneous odd Jordan blocks at both signs are not covered. The classical [Gow 1988 Theorem 1 and Corollary 1](https://doi.org/10.1007/BF01187734), using Wonenburger, prove that in the split-field case the square of the class of projective images of X with X²=−I covers all PSp, but do not require an odd-order conjugating element. The difference matters: in Sp itself even −I is in that class product and cannot be a coprime commutator (a central commutator has order dividing both orders). In rank one the projective coprime conclusion has [Pellegrini–Shumyatsky 2012](https://arxiv.org/abs/1209.6377) priority, and [Ferudun's finite certificate](https://eulersolve.org/papers/kou-18-117/) also covers its stated bounded list of groups. Related [de Seguins Pazzis 2024](https://www.sciencedirect.com/science/article/pii/S0024379524002428) studies products of square-zero unipotents, not a coprime commutator. The Nielsen normal-form input below is prior; the order constraint comes from the residue-trace choice and the mixed-sign block below. A targeted search found no matching all-rank result in this scope.

## 1. Identity corner and a conjugating family

On a Lagrangian splitting, write
\[
 L(C)=\begin{pmatrix}I&0\\ C&I\end{pmatrix},\qquad
 U(B)=\begin{pmatrix}I&B\\ 0&I\end{pmatrix},\qquad
 D(A)=\operatorname{diag}(A,A^{-T}).
\]
Here B,C are symmetric and A is invertible. A symplectic matrix with upper-left corner I equals L(C)U(B).

A target g with no odd-sized Jordan block at −1 is symplectically conjugate to L(C)U(B). Indeed split off the orthogonally indecomposable blocks having odd elementary divisor at +1, using [Nielsen v2, §2.4, following Huppert](https://arxiv.org/pdf/2509.26237v2#page=5); they each have two equal elementary divisors. The remaining portion, if nonzero, has no odd elementary divisors at either sign. By [Nielsen Corollary 2.11](https://arxiv.org/pdf/2509.26237v2#page=7) it has an upper-left-zero form with invertible symmetric upper-right corner B. Conjugation by L(B^{-1}), in the sense L(B^{-1})^{-1}gL(B^{-1}), makes the upper-left corner I. On each removed +1 block, apply [Nielsen Lemma 2.13](https://arxiv.org/pdf/2509.26237v2#page=7) to its negative, which is of type 1 with odd elementary divisor at −1. This gives corner −I for its negative and hence I for the desired block. The direct sum, ordering together the first and then the second Lagrangians, gives the assertion.

Let a be a scalar with a²≠1 and now abbreviate D(aI) to D(a). Let H=BC, and put
\[
 S=\frac{C}{1-a^{-2}},\quad T=-\frac{B}{1-a^2},\quad
 TS=\frac{H}{(a-a^{-1})^2}.
\]
Define
\[
 X=L(C)D(a)=L(S)D(a)L(-S),\qquad
 Z=U(-B)D(a)=U(T)D(a)U(-T).
\]
They have the order of a and XZ^{-1}=g. Let R be any unit in the commutative matrix algebra F_q[H]. Then
\[
 Y=U(T)D(R)L(-S)
\]
satisfies YXY^{-1}=Z, since D(R) commutes with D(a), so [X,Y]=g. Its characteristic polynomial has a useful exact formula:
\[
 \det(tI-Y)=\det\left(t^2 I-t\big(R+R^{-1}(I-TS)\big)+I\right). \tag{1}
\]
For completeness H B=BH^T and C H=H^T C give TR^{-T}=R^{-1}T and R^{-T}S=SR^{-1}. The upper-left block of Y is R−R^{-1}TS. The Schur complement in tI−Y at tI−R^{-T} is
\(tI-R+R^{-1}TS+R^{-2}(tI-R^{-1})^{-1}TS\).
Multiply it by tI−R^{-1} inside the determinant (whose determinant is that of the eliminated block). This gives (1) first over F_q(t), hence as a polynomial.

The local factors of F_q[H] are F_q[z]/(f^j), with residue fields E=F_q[z]/(f). In each E write Q=|E| and κ for the residue of I−TS. Any nonzero choices r∈E lift simultaneously to a unit R by the Chinese remainder theorem. After triangularizing the commuting algebra over an algebraic closure, (1) shows that the eigenvalues of Y are roots of
\[
 t^2-bt+1,\qquad b=r+\kappa/r, \tag{2}
\]
and their field conjugates, for these residue choices. This also accounts for all repeated constituents. The remaining unipotent part of Y has p-power order. Thus it suffices to put the roots of (2) in a prescribed multiplicative group of suitable order in each E or its quadratic extension.

## 2. The two residue choices

**Odd prime ℓ dividing q−1.** Take a of order ℓ. In each residue field Q≡1 mod ℓ. The traces b=λ+λ^{-1} from the norm-one subgroup of E_2^×, of size Q+1 for the quadratic extension E_2/E, have cardinality (Q+3)/2 (two fixed λ under inversion, all others paired). If κ≠0 the map r↦r+κ/r of E^× has fibers of size at most two, so at least (Q−1)/2 values. The two value sets have total cardinality ≥Q+1 and therefore intersect. If κ=0, use r=2 giving b=2 and λ=1. The eigenvalues thus have orders dividing their respective Q+1, all prime to ℓ. Since p≠ℓ, this proves part 1.

**Order four when q≡1 mod 4.** Take a²=−1, so every residue field has Q≡1 mod 4. We show that there is always r≠0 for which (2) has roots in the odd-order subgroup of the norm-one group; then Y has odd order and X²=−I. If κ=0 use r=2, and if κ=1 use r=1. Both give b=2.

For other κ, let χ be the quadratic character of E, with χ(0)=0. Besides b=2, the traces in the odd subgroup are precisely those with
\[
 \chi(b+2)=1,\qquad \chi(b-2)=-1. \tag{3}
\]
Indeed the odd subgroup is the squares in the norm-one group of size Q+1. Writing λ=μ² with norm-one μ, one has b+2=(μ+μ^{-1})² and b−2=(μ−μ^{-1})². Unless λ=1, the first square is nonzero in E, and the second is the square of a nonzero trace-zero element of E_2, so is a nonsquare in E. Conversely, from (3) choose a square root c of b+2 in E. The roots of s²−cs+1 are in E_2\ E by its discriminant b−2, and conjugation interchanges these reciprocal roots, so their squares are in the odd subgroup and have trace b.

It remains to find a trace in (3) for which b²−4κ is a square or zero, since that is exactly the solvability of (2) for r and κ≠0 ensures r≠0. The sum of nonnegative weights
\[
 \sum_{b\in E}(1+\chi(b+2))(1-\chi(b-2))(1+\chi(b^2-4\kappa))
\]
is at least Q−7√Q by the standard [Weil bound for quadratic characters](https://doi.org/10.1073/pnas.34.5.204). Specifically the linear sums vanish and the two pure quadratic sums (of b²−4κ and minus that of b²−4) cancel, each unweighted sum being −1. The remaining polynomials have degrees 3,3,4 and are squarefree because κ≠0,1. Their respective absolute bounds are 2√Q,2√Q,3√Q. The summand at b=−2 is zero and at b=2 is at most four. Thus Q≥61 guarantees a nonexceptional positive summand. The field sizes Q<61 and Q≡1 mod 4 are handled by the explicit short residue check below, actually testing all κ including the two easy cases. This proves the asserted order-four construction for the identity-corner representatives.

## 3. Combine positive and negative scalar pairs

In any odd characteristic with a²=−1, the signed scalar target −I₂⊕I₂ on two symplectic planes has a commutator with X²=−I and Y unipotent. In the ordered coordinates e₁,e₂,f₁,f₂, take X=D(a), W sending e₁ to f₁ and f₁ to −e₁ and fixing e₂,f₂, and Y=WD(R) for
\[
 R=\begin{pmatrix}1&1\\2&3\end{pmatrix}.
\]
Since det R=1, its matrix is
\[
 Y=\begin{pmatrix}
 0&0&-3&2\\
 2&3&0&0\\
 1&1&0&0\\
 0&0&-1&1
 \end{pmatrix}.
\]
Its trace is four and its second elementary symmetric coefficient is six (the two nonzero principal 2-minors over the integers are both three). Since it is symplectic the characteristic polynomial is reciprocal, hence is (t−1)^4 in every characteristic under consideration. It is unipotent, so its order is an odd p-power. Moreover YXY^{-1}=WXW^{-1} equals −X on the first plane and X on the second. This gives the required commutator exactly.

Now split a lift as in part 2 into size-one ±1 planes and its remaining orthogonally indecomposable constituents. The size-one constituents come in symplectic planes by Huppert's decomposition cited above, so equality or dominance of their multiplicities lets us match each negative plane with a positive plane. Use the signed scalar construction on each pair. There are no odd −1 elementary divisors left, so §§1–2 apply to the remaining block. The direct sum has X²=−I and |Y| odd, since all choices of a can be the same and all individual conjugator orders are odd. In the projective quotient the image of X is an involution: it has square one and distinct eigenvalues a and −a before quotienting. For a semisimple lift all Jordan blocks have size one; between g and −g choose the sign with at least as many +1 as −1 eigenvalues. Both lifts have the same projective image.

## 4. Finite residue audit for Q<61

For the three quadratic extensions in this test use E=F_p[u]/(u²−d) with d the least nonsquare in F_p^×. Elements use the encoding a+pb for a+bu, 0≤a,b<p; in prime fields the high digit is zero. Positivity and discriminants are tested by actual square sets. The complete verifier prints ten rows with zero failures (it includes κ=0 using b=2, which has a nonzero solution to r²−2r=0).

~~~javascript
for (const Q of [5,9,13,17,25,29,37,41,49,53]) {
  const p = Number.isInteger(Math.sqrt(Q)) ? Math.sqrt(Q) : Q;
  const mod = x => ((x % p) + p) % p;
  const range = n => Array.from({length:n}, (_, x) => x);
  const primeSq = new Set(range(p).map(x => mod(x*x)));
  const d = range(p).find(x => !primeSq.has(x));
  const lo = a => a%p, hi = a => Math.floor(a/p);
  const add = (a,b) => mod(lo(a)+lo(b)) + p*mod(hi(a)+hi(b));
  const neg = a => mod(-lo(a)) + p*mod(-hi(a));
  const mul = (a,b) => mod(lo(a)*lo(b)+d*hi(a)*hi(b)) +
                     p*mod(lo(a)*hi(b)+hi(a)*lo(b));
  const sq = new Set(range(Q).map(a => mul(a,a)));
  const B = [mod(2), ...range(Q).filter(b => b!==mod(2) && b!==mod(-2) &&
      sq.has(add(b,mod(2))) && !sq.has(add(b,mod(-2))))];
  const failed = range(Q).filter(k => !B.some(b =>
      sq.has(add(mul(b,b),neg(mul(mod(4),k))))));
  if (failed.length) throw new Error(JSON.stringify({Q,failed}));
  console.log(Q, B.length, failed.length);
}
~~~

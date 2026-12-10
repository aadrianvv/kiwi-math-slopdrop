# Odd-order values of the conjectured polynomial

This computes the polynomial side for the remaining odd roots of [Hopkins, Conjecture 5.10](https://arxiv.org/abs/2006.01568). It does not generally count the promotion fixed points.

Let d>1 be an odd divisor of n+2, write n+2=kd, and let z be a primitive dth root.

* If d≥5, F(z)=0 unless d divides m. When m=rd,
  F(z)=binom(2r+2k−1, 2k−1) binom(r+k−1, k−1).
* If d=3, write m=3r+a, with a=0,1,2. For a=0 the same formula holds. For a=1 the formula is
  (2k/(2k−1)) binom(2r+2k−1, 2k−2) binom(r+k,k).
  For a=2 it is binom(2r+2k,2k−1) binom(r+k,k−1).

## Proof

For the first bracket of the product, its denominator covers two k-fold residue cycles modulo d except for the omitted residues −2, −1, 0, 1, with multiplicity. For the second denominator, look at its half-exponents 2,...,kd−1; this covers k full cycles except for omitted residues 0,1. The corresponding numerator ranges shift by 2m and m.

For d≥5 the omitted residues in each range are distinct, so each shift preserves or increases the multiplicity of the zero residue. The zero multiplicity is preserved in the second exactly if m is 0 or −1 mod d. If m=−1 the first then gains a zero, since −2m=2 is not among its omitted residues. Thus the product vanishes unless d divides m. If m=rd, every nonzero residue factor cancels. The ratios of the multiples of d in the first product and of the even multiples of d in the second yield the two displayed binomial coefficients by taking the limit.

For d=3 the combined denominator exponents have multiplicity 3k−2 in each residue. Both numerator exponent lists shift by 2m, so the combined residue counts remain the same. Every nonzero factor therefore cancels, and the derivative factors in residue zero contribute the ratio of the product of those exponents. The denominator exponents in residue zero are 3j for j=1,...,2k−1 and 6j for j=1,...,k−1. For a=0 the numerator exponents are 3j for j=2r+1,...,2r+2k−1 and 6j for j=r+1,...,r+k−1. For a=1 the two ranges are j=2r+2,...,2r+2k−1 and j=r+1,...,r+k. For a=2 they are j=2r+2,...,2r+2k and j=r+2,...,r+k. Simplifying these factorial ratios gives the stated formulas.

## A fixed-point count at odd order 3 when n=1

Here R^3 is the top swap, and R^2 x=x iff R x is that swap applied to x. In coordinates x=(a,b,c) with 0≤a≤min(b,c) and max(b,c)≤m, the rowmotion update is (m−max(b,c), a+m−b, a+m−c). Its equality to (a,c,b) forces max(b,c)=m−a and min(b,c)=2a. Each integer a in [0,floor(m/3)] gives two solutions unless 3a=m, in which case there is one. This yields 2 floor(m/3)+2−[3|m], agreeing with the displayed d=3 formula at k=1. The odd-order general fixed-point problem remains open in these notes.

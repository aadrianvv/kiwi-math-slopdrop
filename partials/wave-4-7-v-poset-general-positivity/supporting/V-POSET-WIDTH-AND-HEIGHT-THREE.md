# The conjecture holds whenever either parameter is at most three

This extends the parameter-one and parameter-two results, but does not settle [Hopkins, Conjecture 5.10](https://arxiv.org/abs/2006.01568) without a width or height restriction.

## Positivity for width or height three

Use V-POSET-FIXED-WIDTH-CERTIFICATE.md with n=3. Here the denominator exponent multiset is [2,3,4,5,6,7,4,6,8], and L=840. The attached check_v_width3.cpp verifies coefficientwise nonnegativity in all 420×512=215,040 mixed quotients. The maximum tested degree is less than 8,000 and all intermediate coefficients have absolute values at most 2^9 × 8,000^9 < 2^127: expand the numerator into at most 2^9 signed terms and bound the choices of exponents of the nine geometric series. Thus the signed 128-bit arithmetic is exact. Mixed quotients are polynomials by the cyclotomic argument in the certificate. The finite positivity certificate proves positivity at n=3 for all m, and symmetry gives the same claim at m=3 for all n.

## Width three, the only nontrivial odd order is five

Let R denote rowmotion at n=3, and let S exchange the two upper rows. By [Adenbaum](https://arxiv.org/abs/2308.08757), R^5=S. Thus R²x=x iff Rx=Sx: in one direction R^5x=Rx, and in the other R²x=RSx=SRx=x since S is a power of R.

Write the three rows as A=(a,p,r), B=(b,x,c), C=(d,y,f). The equations for the B,C first-column updates give b+d=a+x=a+y, so y=x. Exchange B and C to arrange b≤d. The middle-column updates then give
* 2x=max(p,b)+f=max(p,d)+c.
The bottom-row equations give
* 2a=min(p,b), 2p=a+min(r,x), 2r=p+min(c,f).
Indeed, the lower A neighbor is the previous A entry (or zero), and the upper candidates are the next updated A entry and the two updated upper entries (or m beyond the last column). From the middle equality and b≤d we get c≤f. Hence c=2r−p. If x<r then 2x=max(p,d)+c≥p+c=2r, a contradiction. So r=2p−a and c=3p−2a. Also b+d=a+x and c+f=x+m by the first- and last-column updates and x≥r.

Now either p=2a or b=2a. If p=2a, then b≥2a, d≥b, c=4a, and 2x=d+4a, so b=5a−x yields x≤3a. But x≥r=3a, thus x=3a and b=2a. Hence it suffices to treat b=2a and p≥2a. In this case d=x−a≥2p−2a≥p. The middle equality becomes 2x=d+3p−2a, giving x=3(p−a). Write u=p−a. Then the rows have the form
* A=(a,u+a,2u+a);
* B=(2a,3u,3u+a);
* C=(3u−a,3u,5u−a);
and c+f=x+m gives m=5u. Necessarily 0≤a≤u, and every such integer a gives legal rows and satisfies Rx=Sx by substitution. For a=u the two upper rows agree, and for a<u there are two choices of orientation. Thus there are 2u+1 solutions if m=5u and none otherwise. This equals the order-five polynomial value in V-POSET-ODD-EVALUATIONS.md.

## Height three, all odd orders

By the compression theorem d divides 3m=9, so only d=3,9 need consideration. For d=3 compute H_3(j,3) for j=1,2,3 by exact enumeration of admissible full block words and the P-strict Bender–Knuth moves ([Adenbaum, Section 3.1](https://arxiv.org/abs/2308.08757)). The attached replay gives 3, 14 and 12. Thus the count for every k is 3k+14 binom(k,2)+12 binom(k,3)=k²(2k+1), the order-three value at height three. For order nine there is only one possible compressed width j=1, and its coefficient is zero (ordinary promotion squared on the length-nine Kreweras words has no fixed point). This matches the predicted zero. The still smaller heights were already handled.

## Replay

Run python3 check_v_height3_odd.py (uses only the standard library).
For the positivity check, compile with g++ -O3 -std=c++17 check_v_width3.cpp -o check_v_width3 and run the resulting executable.

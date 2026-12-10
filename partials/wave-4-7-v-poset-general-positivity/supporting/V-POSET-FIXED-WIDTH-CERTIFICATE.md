# A finite certificate for positivity at any fixed width

This is a proof method, not just testing a range of heights. It proves positivity for all m when n=2; since n+2=4 gives no nontrivial odd root, the cyclic-sieving result then follows for n=2, all heights. Symmetry of F in n,m also transfers positivity to m=2, and the previous odd and even root proofs transfer the full cyclic-sieving result to m=2, all widths.

Fix n and list the 3n denominator exponents as b_i, retaining repetitions, so the numerator exponents are b_i+2m. Let D(q)=prod_i(1-q^b_i) and L=lcm_i b_i (even). For each 1≤m_0≤L/2, put a_i=b_i+2m_0. For each subset S of the 3n positions, compute the mixed quotient

```math
Q_{m_0,S}(q)=
\frac{\prod_{i\in S}(1-q^L)\prod_{i\notin S}(1-q^{a_i})}
{D(q)}.
```

This is an integer polynomial: F at m_0 already is, and at any cyclotomic factor of D, replacing a numerator exponent by L cannot decrease its valuation.

These finitely many mixed quotients constitute a sufficient certificate. Indeed write m=m_0+tL/2, t≥0. Then

```math
1-q^{a_i+tL}
=(1-q^{a_i})+q^{a_i}(1+q^L+\cdots+q^{(t-1)L})(1-q^L)
```

with the second summand zero for t=0. Expand F term by term. Every summand is one mixed quotient multiplied by the product of nonnegative monomial-geometric factors at replaced positions. Thus if all mixed quotients have nonnegative coefficients, so do all heights, with no bound on m.

For n=2 the multiset is [2,3,4,5,4,6], L=60, and there are 30×64=1,920 mixed quotients. The attached exact replay constructs all coefficients to their degree and tests nonnegativity. Independent denominator reconstruction verifies that each computed coefficient vector gives the required quotient. This is a finite computational proof for the unbounded-height n=2 case; it is not a uniform-in-n certificate.

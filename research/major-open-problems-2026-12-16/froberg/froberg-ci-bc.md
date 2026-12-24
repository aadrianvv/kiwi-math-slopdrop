# Fröberg CI amplification: B and C finite rank certificates

This note records exact binary rank calculations for tests B and C of froberg-ci.md. Larger finite degrees than those sketched there are used to allow compact cyclic grading. The passage to characteristic zero uses nonvanishing of minors modulo 2, not any genericity claim over the finite field.

## B: (d,e,t)=(26,13,69)

Use G_a=x_a^13 for a=1,…,4. Pack a degree-D monomial of S=F₂[x₁,…,x₅] by the nonnegative integer u₁+128u₂+128²u₃+128³u₄; the omitted exponent u₅ is D−u₁−u₂−u₃−u₄. The seven F_i are the sums with coefficient one of exactly the following packed degree-26 lists:

    [[13, 31474944, 33619973, 83592, 83970, 84096, 2228621], [26, 152, 278, 404, 530, 1664, 8405394, 8405520, 27361537, 2230146, 2230272, 14925824], [3328, 27279370, 27279496, 27279622, 2148231, 2148483, 262789, 262915, 263041], [2097174, 2097300, 2097426, 2097552, 2097678, 10502290, 10502416, 27313152, 29458433, 4327042, 212992, 2441474, 2441600], [4196994, 4197120, 6342401, 81936, 82062, 2311426, 2311552, 4456455, 4456707, 12861697, 425984], [8390916, 8391168, 27262976, 2130451, 2130577, 2130829, 2131585, 6505600, 245765, 245891, 8650881, 17055745], [12584581, 12584707, 12584833, 54525952, 6324368, 14729358, 10698887, 10699013, 10699139]]

Every monomial belongs to I=(G_1,…,G_4); each list has a single grade for weights w=(1,2,100,236,0) modulo 521. The seven grades are the reduction of 13·(1,2,4,100,200,236,472). In grade g=0,…,520 assemble rows indexed by monomials of I_69 with weight g, and columns by i and monomials M of I_43 with weight g−grade(F_i). Membership in I means some first-four exponent is at least 13. Each column is the coefficient vector of M F_i. Binary elimination over all 521 blocks gives total rank 923433 out of 1049118 columns. In every block its rank is the column count minus the sum, over i<j, of the number of degree 17 monomials of weight g−grade(F_i)−grade(F_j); indeed 1049118−21·binom(21,4)=923433.

This gives the needed generic injectivity modulo Koszul boundaries. Independently, the scaled monomial cycle test in froberg-ci.md shows generic injectivity of the boundary through total degree 70<6·13. The lower rank just obtained for the restricted multiplication and the generic upper bound from the boundary therefore agree. The same cycle argument also gives the downward persistence required there.

## C: (d,e)=(46,23), source degree 45, target degree 68

Use G_a=x_a^23−x₅^23 for 1≤a≤4. The quotient Q has as basis in degree j the tuples b∈{0,…,22}⁴ with |b|≤j (the missing x₅-exponent is j−|b|). Multiplication adds tuples and reduces each component modulo 23, by the chosen G_a. Use grades in (ℤ/23)² with the five variable weights

    (1,0),(0,1),(11,10),(4,7),(0,0).

Encode (u,v) with residues in {0,…,22} by u+23v, performing group operations componentwise. Assign the seven columns grades c=(391,434,377,272,36,516,394) in this encoding. The entries of B in column j are degree-23 forms with weight c_j. Use seed s=63841. Loop over rows 1 to 4, then columns 1 to 7, then degree-23 monomials in five variables with exponent tuple in ascending lexicographic order. Skip monomials of weight different from c_j without changing s; otherwise replace s by (1664525s+1013904223) mod 2³² and include that monomial if and only if s≥2³¹.

For each of the 529 output grades g, use the degree-68 basis in grade g for each of the four rows and degree-45 basis in grade g−c_j for each input column j. Form the binary multiplication map by the tuple rule above (add coefficients mod 2 where necessary). Binary elimination gives full column rank in every block: total rank 1064532 out of 1064532 columns and 1083944 rows. The smallest row-column difference is 24, attained e.g. at encoded output grades 110,328,398,440. The difference in the total dimensions also agrees with the count from the complete intersection Hilbert series.

## Elimination details

In either calculation take the list of binary row vectors (or columns, equivalently) as nonnegative integers. With an initially empty dictionary of pivots, reduce vectors one at a time: while v≠0, let k be the index of its most significant set bit. If a pivot at k exists, replace v by its bitwise XOR with that pivot. Otherwise set pivot[k]=v and move to the next vector. The number of distinct pivots is the block rank by exact echelon elimination. In B the test used rows, in C columns.

For amplification use e divisible by 13 and 23, D=2e. B then persists to degrees ≤70D/26−1 by exponent residues; 70/26≈2.69230769 exceeds a≈2.69067622. C gives injection up to source degree 46D/46−1=D−1. Both ranges include the necessary bounded-rounding margins for large D.

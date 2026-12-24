> Supporting manuscript: only the explicitly identified sections are used and checked for the equal-degree theorem; any separate broader assertions in this file are not admitted as independently reviewed results.

# A quadratic row deformation for seven generic forms in five variables

This is a partial result toward Fröberg's conjecture. Work in characteristic zero over an infinite field. Write h_d(t) for the quotient dimension in degree t by seven generic degree-d forms in five variables, and T_d for the first nonpositive coefficient of (1−z^d)^7/(1−z)^5.

**Theorem.** If d≥800 and t≥(8/3)d+16, then

    h_d(t) ≤ h_{d−1}(t−3).                                                 (1)

In particular h_d(T_d)=0 provided h_{d−1}(T_d−3)=0. A preceding-degree Fröberg theorem would supply this hypothesis when T_d−T_{d−1}≥3. Neither this hypothesis nor the predicted positive dimension at T_d−1 is proved here. The two-step indices can have a nonzero preceding quotient in degree T_d−3; (1) does not imply the required vanishing there.

## 1. Quadratic row deformation

Let R be a polynomial ring in m≥2 variables. For p rows F_i of seven forms of degrees e_i define M_F(k) on inputs a_i∈R_{k+e_i}^7 by

    y_{ii}=F_i a_i,            y_{ij}=F_i a_j+F_j a_i    (i<j).

The target summands have degrees k+e_i+e_j. Here rows act by ordinary matrix multiplication; this is the degree-k map from seven copies of E to Sym²E for E=⊕ R(e_i). Write h_F(k) for its cokernel dimension. For generic rows it depends only on m,p,e,k. Once surjective at k−1, it stays surjective at k whenever target components have positive degrees, by multiplication by linear forms.

Raise e₁ by one. Let ℓ be a coordinate, put bars for reduction modulo ℓ and choose a new row V of degree e₁+1. Then at generic rows

    h_new(k) ≤ h_F(k−1)+h_{(F̄,V̄)}(k).                                   (2)

Each term uses the appropriate ring, R or R/(ℓ). The rows giving the two right-hand dimensions can be chosen simultaneously since restriction is onto and the conditions are nonempty Zariski opens.

To prove (2) specialize the new matrix to rows ℓF₁+τV,F₂,…,F_p with parameter τ. The subspace of the new target with y₁₁ divisible by ℓ² and y₁j divisible by ℓ is called the core. At τ=0 the input a₁=ℓb₁, a_j=b_j for j>1 gives the core copy of M_F(k)b. Thus the deficit in the core is at most h_F(k).

Modulo the core the cross residues are y₁j mod ℓ for j>1 and the coefficient of ℓ in y₁₁; the final residue is y₁₁ mod ℓ, using the ordinary polynomial expansion in ℓ. In the restricted enlarged matrix M_{(F̄,V̄)}(k), restrict the old inputs b̄ to ker M_{F̄}(k), and denote the added input by c̄. The remaining outputs are

    F̄_i c̄+V̄ b̄_i    (1≤i≤p),       V̄ c̄.

These index exactly the cross and final residue spaces. Their attainable subspace has codimension h_{(F̄,V̄)}(k)−h_{F̄}(k): the old block of the enlarged map depends only on b̄ and is M_{F̄}(k).

Restrict further to those b̄ lifting to exact old syzygies M_F(k)b=0. This costs at most

    h_F(k−1)−h_F(k)+h_{F̄}(k)

dimensions. Indeed the obstruction is the class of M_F(k)b/ℓ in coker M_F(k−1), for any lift b, lying in the kernel of multiplication by ℓ. It vanishes precisely when a syzygy lift exists, and that kernel has the displayed dimension by reduction modulo ℓ.

For any such lift and arbitrary lift c, take a₁=ℓb₁+τc, a_j=b_j for j>1. The constant output vanishes. The first coefficient has y₁₁=ℓ(F₁c+Vb₁), y₁j=F_j c+V b_j, others zero. The second coefficient has only y₁₁=Vc. Thus first coefficients realize the projection of the attainable subspace onto the cross residues. For any attainable vector with zero cross residues, the first coefficient lies in the core. If it is in the core image, cancel it by subtracting τ times a core input (whose first component is divisible by ℓ), and the second coefficient then has the required final residue. If the first coefficient is not in the core image, the dimension count must include that extra first-order gain as follows.

Choose linearly lifted representatives for the attainable vectors with zero cross residues. Send them by their first coefficient into the quotient of the core by its constant image. This contributes the rank of this map at first order. On its kernel one can perform the stated cancellation, contributing the full dimension of the kernel at second order by the distinct final residues. Thus there is no loss to a core obstruction. Together with the projection to cross residues, the attainable subspace contributes its full dimension beyond the constant core image. Equivalently divide the constructed output columns by the appropriate powers of τ and take their independent leading coefficients, a rank certificate over the rational-function field. Summing the three deficit bounds proves (2).

## 2. Three terminal surjectivity tests

For m=2,p=4 and nonnegative row degrees, M_F(k) is onto for k≥−1. On the projective line seven general sections generate E=⊕O(e_i) everywhere: at a point the locus of rank deficiency has codimension 7−4+1=4 in the space of choices, so taking the union over the line leaves a proper closed subset. For kernel K of O⁷→E use the exact complex

    0 → ∧²K → ∧²O⁷ → O⁷⊗E → Sym²E → 0.

Exactness is checked by local splitting. After twisting by k, H¹(O(k))=0 and H²(∧²K(k))=0, so splitting at the middle image gives the required surjection on sections.

For m=3,p=3 with equal row degrees 2, the target degree 3 (k=−1) map has row rank 60 over F₁₀₀₉. For m=4,p=2 with equal row degrees 15, the target degree 37 (k=7) map has row rank 29640 over F₁₀₀₉. The following exact finite certificates are independently reproducible. The modular nonzero minors imply the claimed generic ranks in characteristic zero.

For each test, start s=63841. Enumerate rows i first, then columns a in order 1,…,7, then all degree-e monomials in ascending lexicographic exponent order (first exponent first). In the three-variable test keep all monomials. In the four-variable test set variable weights w=(0,1,14,15), row weights r=(0,15), and column weights c=(0,15,30,210,225,240,20) modulo 50. Keep exactly the monomials x^u with w·u=c_a−r_i mod 50 in entry (i,a). Only for each kept monomial advance s=(1664525 s+1013904223) mod 2³², and use coefficient s mod 1009. Unkept coefficients are zero.

Assemble M as defined above. In input summand j, column a, a monomial x^b contributes the coefficient of x^u of F_{ia} to output monomial x^{u+b} of unordered summand {i,j}, once for each i,u. In four variables split into 50 blocks: input grade w·b+r_j+c_a, output grade w·(u+b)+r_i+r_j. Perform ordinary modular elimination independently in each block. All blocks have full row rank; the first five ranks (grades 0,…,4) are 595,592,590,591,594, the sum 29640 out of 32200 columns. In three variables the ungraded matrix has 60 rows, 63 columns, rank 60.

## 3. Amplification

For equal degree e and target total degree t₀ suppose a given map over m variables is onto. Substitute x_i↦x_i^q throughout. Each target degree t′ decomposes by monomial residue vectors a with 0≤a_i<q and |a|≡t′ mod q. After division by x^a the block is the original map in degree (t′−|a|)/q. Since surjectivity persists to higher degrees, all blocks are onto once

    t′ ≥ q(t₀−1)+m(q−1)+1.

Indeed t′−|a| is then a multiple of q greater than q(t₀−1). Hence the equal two-row four-variable map with row degrees 15q is onto at twists k≥10q−3. The equal three-row three-variable map with row degrees 2s is onto at twists k≥s−2.

Take q=⌊(d−1)/15⌋≥53. The four-variable map with rows d−1,d is reached from 15q,15q by D=2d−1−30q individual row increases. By (2) it is onto at k=t−2d provided

    k−D≥10q−3,    i.e. t≥4d−20q−4,

and all required restricted three-row maps are onto. The right-hand threshold is at most (8/3)d+16 since 15q≥d−15. Each three-row map arising has degrees in [15q,d] and twist at least 10q−3. Starting from equal degree 2s=2⌊15q/2⌋ requires at most 48 row increases. Since 10q−3−48≥s−2 for q≥53, the amplified three-variable test and the two-variable result establish every necessary surjectivity.

Finally apply (2) with one row over five variables of old degree d−1, new degree d, and k=t−2d. The old term is ordinary multiplication in degree t−3, and the restricted two-row term just proved vanishes. This proves (1).

To see that T_d is in range, coefficients for t<d are positive, and for d≤t<2d the binomial ratio binom(t+4,4)/binom(t−d+4,4) exceeds 7 for the stated d. For 2d≤t≤2.69d−2.5 put z=(t+2.5)/d. The signed coefficient times 24 is

    d⁴P(z)−(5/2)d²Q(z)+135/16,
    P(z)=z⁴−7(z−1)⁴+21(z−2)⁴,   Q(z)=z²−7(z−1)²+21(z−2)².

Here Q is convex and negative at both endpoints of [2,2.69]. P is positive there: P′(2+y)/4=15y³−15y²−9y+1 is strictly decreasing for 0≤y≤0.69, so the minimum of P is at an endpoint, and both endpoint values are positive. Consequently T_d>2.69d−2.5≥(8/3)d+16 for d≥800, as required.

The dimension bound (2) also tracks the loss of nonlifting old syzygies. It does not treat the lower critical rank nor prove equality at two-step indices.

# Full sparse reconstruction with a rate-one Glauber gap tending to one

Proposed proof, not externally refereed.

[Galicza–Pete, Question 8.11](https://arxiv.org/pdf/2406.09232#page=71) asks whether uniform positivity of the rate-one single-site Glauber gap is equivalent to no random sparse reconstruction, for general spin laws on finite transitive graphs. The [other direction fails by separated noisy spin centers](galicza-pete-no-sparse-reconstruction-exponentially-small-glauber-gap.md). Here the implication **positive gap \(\Rightarrow\) no RSR** also fails: a nonlocal, dihedrally invariant binary spin law on a sequence of cycles has full nondegenerate (even deterministic) sparse reconstruction and its heat-bath spectral gap tends to \(1\), the optimal rate-one single-spin bound. Its conditional probabilities of a spin given all the others tend uniformly to \(1/2\). The construction is an elementary parity-fibre lift. As in the other implication, it does not claim a counterexample for finite-range Gibbs specifications or ferromagnetic Ising.

## 1. Parity lift and sparse information

Let \(M\to\infty\), \(\theta=M^{-1/8}\), \(p=(1-\theta)/2\), and \(\nu=\nu_M\) be the following law on \(M\) signs \(y_j\): choose a fair sign \(B\), and, given \(B\), take the \(y_j\) independently with mean \(\theta B\). Take
\[
           L=\left\lceil\left(\frac{1+\theta}{1-\theta}\right)^{M}\right\rceil.
\]
Partition the \(ML\) sites of \(C_{ML}\) into the \(M\) residue classes modulo \(M\), each of size \(L\). Conditional on \(y\sim\nu\), put independent uniform spin arrays in the \(M\) blocks, subject only to each block \(j\) having spin product \(y_j\). Write \(\mu\) for the resulting law; equivalently
\(\mu(x)=2^{-M(L-1)}\nu(y(x))\) for every \(x\in\{\pm1\}^{ML}\). A dihedral symmetry of the cycle permutes the blocks and the positions inside them, and \(\nu\) is exchangeable, so \(\mu\) is invariant under it. A site update can either keep or reverse its block parity with conditional probabilities in \([p,1-p]\): given all other sites, the two options have relative weights \(\nu(y)\) and \(\nu(y^{(j)})\), where \(y^{(j)}\) reverses sign \(j\). This verifies both full support and the claimed uniform conditional probabilities.

Reveal all spins in \(k=\lfloor M^{1/2}\rfloor\) blocks, either a fixed set of blocks or one chosen uniformly and independently of the spins. The fraction revealed is \(k/M\), and the random revealment is \(k/M\). The observed parities and the final function \(F(x)=\operatorname{maj}(y(x))\) are both estimators of \(B\): conditional on \(B\) the full or the selected parity signs are independent with the stated bias. With any fixed tie convention their error probabilities are at most \(e^{-cM\theta^2}\) and \(e^{-ck\theta^2}\) respectively by Hoeffding, hence both go to zero. Consequently \(F\) is nondegenerate and has clue tending to one for both designs. It is invariant under the original cycle translations and reflections. No graph-local interaction is assumed.

## 2. Uniform (in fact asymptotically maximal) single-spin gap

The heat-bath clock at each original site has rate one. To flip a spin in block \(j\), regardless of the position in that block, the transition probability at its clock ring is
\[
                 c_j(y)=\frac{\nu(y^{(j)})}{\nu(y)+\nu(y^{(j)})}\in[p,1-p].
\]
Also \(\nu(y)c_j(y)=\nu(y^{(j)})c_j(y^{(j)})\).

Decompose \(L^2(\mu)\) into characters of the symmetry group of sign changes with even parity in each block. A sector is indexed by a subset \(S_j\) of each block, taken modulo replacing \(S_j\) with its complement. Choose representatives with \(a_j=|S_j|\le L/2\), and write \(\chi_S(x)=\prod_j\prod_{i\in S_j}x_{j,i}\). Its sector consists of functions \(f(x)=\chi_S(x)g(y(x))\): dividing by this representative character leaves a function constant on each parity fibre, since the sign-change group acts transitively on that fibre. Different sectors are orthogonal by conditional uniformity of each fibre. The generator commutes with the fibre sign changes, so these sectors are invariant and there are no cross terms in the energy. The trivial sector consists of functions of \(y\); every nontrivial sector has mean zero and \(\|f\|_{L^2(\mu)}^2=\mathbb E_\nu g^2\).

For a sector \(S\) the Dirichlet form is exactly
\[
 \mathcal E_\mu(f,f)=\frac12\sum_j \mathbb E_\nu\,c_j(y)
     \left[(L-a_j)\{g(y^{(j)})-g(y)\}^2
                 +a_j\{g(y^{(j)})+g(y)\}^2\right].
\]
Indeed the \(a_j\) site flips in \(S_j\) reverse the sign of \(\chi_S\) and the other flips do not. In any nontrivial sector take a \(j\) with \(1\le a_j\le L/2\). Keeping only that term and replacing \(L-a_j\) by \(a_j\) bounds the energy below by \(a_j\,\mathbb E_\nu[c_j(y)(g(y^{(j)})^2+g(y)^2)]\). By the displayed reversibility identity this equals \(2a_j\mathbb E_\nu[c_j(y)g(y)^2]\ge (1-\theta)\|f\|_2^2\).

On the trivial sector the energy is \(L\) times the energy of the rate-one single-latent-site heat bath. With \(u\) the product of \(M\) fair signs, one has
\((1-\theta)^M\le d\nu/du\le(1+\theta)^M\). Also \(c_j\ge p\), while the product heat bath flips with probability \(1/2\). Consequently
\(\mathcal E_\nu(g,g)\ge 2p(1-\theta)^M\mathcal E_u(g,g)\) and \(\operatorname{Var}_\nu g\le(1+\theta)^M\operatorname{Var}_u g\) (center at the \(u\)-mean in the latter). The product heat-bath gap is \(1\), so the gap of this sector in the original dynamics is at least \(L(1-\theta)[(1-\theta)/(1+\theta)]^M\ge1-\theta\). Combining sectors proves the lower gap bound \(1-\theta\). The gap is at most \(1\) for any such full-support spin law, by testing a nonconstant single spin: only its own clock affects its test function and its Dirichlet form is the expected conditional variance, at most its variance. Thus the original gaps tend to \(1\), completing the opposite implication's counterexample.

# Exact rank series of the Prüfer-flag differential lattices

This is a short companion to the [construction of \(P(q,m)\)](stanley-irreducible-differential-lattices-prufer-flags.md): finite decreasing flags \(U_0\supseteq U_1\supseteq\cdots\) of \(T\)-stable subspaces in a direct sum of \(m\) \(t\)-Prüfer modules over \(\mathbb F_q\), ranked by \(\sum_i\dim U_i\). It does not assert an extremum among all differential lattices.

**Proposition.** The rank generating function of \(P(q,m)\) is
\[
  \sum_{n\ge0}|P(q,m)_n|z^n
     =\prod_{i\ge1}\prod_{j=0}^{m-1}(1-q^j z^i)^{-1}.
\]
In particular, for \(m\ge2\) the rank sizes are asymptotic to \(C_{q,m}q^{(m-1)n}\), where \(C_{q,m}\) is the same product at \(z=q^{-(m-1)}\) with the single factor \((i,j)=(1,m-1)\) omitted. For the smallest example \(q=m=2\), the first four ranks are \(1,3,10,27\), versus \(1,3,10,33\) for \(Z(3)\).

**Proof.** Write \(M_m\) for the \(m\)-summand ambient module. If \(U\) is any finite-dimensional invariant subspace, \(M_m/U\cong M_m\). In fact its induced \(T\) is still surjective and locally nilpotent, with kernel dimension \(m\) by the same \(T^{-1}U/U\) calculation used in the main proof. Choose a basis of that kernel and successively lift each vector through \(T\). The vectors so obtained are independent by applying the highest relevant power of \(T\) to any putative relation, and they span by induction on the least power killing an arbitrary vector.

Let \(A_m(x)\) count single finite-dimensional invariant subspaces in \(M_m\) by dimension. Project such a subspace \(W\) to the last Prüfer copy, where its image \(B\) is the unique invariant subspace of its dimension \(u\). Put \(K=W\cap M_{m-1}\), with \(\dim K=v\). In \((M_{m-1}/K)\oplus B\), the image of \(W\) is uniquely the graph of a module homomorphism \(B\to M_{m-1}/K\), and every such homomorphism works. Since \(B\cong\mathbb F_q[t]/(t^u)\), the image of its cyclic generator can be chosen arbitrarily in the \(u\)-th kernel of \(T\), giving \(q^{(m-1)u}\) possibilities. Thus
\[
  A_m(x)=A_{m-1}(x)(1-q^{m-1}x)^{-1},\qquad A_0(x)=1.
\]
Now hold the successive dimension gaps \(d_i=\dim U_{i-1}-\dim U_i\) (\(i\ge1\)) fixed and choose the flag from its final zero terms backwards. With \(U_i\) already selected, \(U_{i-1}/U_i\) is an arbitrary dimension-\(d_i\) submodule of \(M_m/U_i\cong M_m\). Since the total rank is \(\sum_{i\ge1}i d_i\), summing over the gap sequence gives \(\prod_i A_m(z^i)\).

The stated asymptotic follows by removing the factor \((1-q^{m-1}z)^{-1}\): all remaining factors define an analytic function on a disk of radius strictly greater than \(q^{-(m-1)}\), since the least modulus of any other pole is strictly larger and the infinite product converges locally normally there. Subtract the simple pole with constant numerator \(C_{q,m}\) and use Cauchy's estimate on an intermediate radius. The \(Z(3)\) rank values used for comparison follow from [Stanley (1988), printed p. 953, equation (64)](https://math.mit.edu/~rstan/pubs/pubfiles/77.pdf#page=35).
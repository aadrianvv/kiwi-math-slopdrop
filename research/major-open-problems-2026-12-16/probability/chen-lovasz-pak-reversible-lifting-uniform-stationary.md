# The sharp reversible lifting loss with both stationary laws uniform

The full logarithmic lower bound in the [staggered-path construction](chen-lovasz-pak-reversible-lifting-sharp-logarithmic-loss.md) also occurs when both \(P^\circ\) and its stationary-flow quotient \(\bar P^\circ\) have **uniform** stationary laws, and all quotient fibers have the same size. Both chains may be lazy. The quotient has \(N\) states and the lift has \(e^{\Theta(\log N)}\) states, so the loss is simultaneously \(\Theta(\log N)\) and of logarithmic order in the lift's cardinality. The assertion concerns symmetric transition matrices, not necessarily simple unweighted graph walks.

The literal constant-factor question was already answered negatively by [Chen–Lovász–Pak, STOC 1999, Example 3.5](https://www.math.ucla.edu/~pak/papers/stoc2.pdf#page=5); their illustration has highly nonuniform measure and loss \(\log(1/\pi_{\min})/\log\log(1/\pi_{\min})\). Their Corollary 3.4 still gives the general logarithmic upper bound used here. The following uniformization preserves the full-order example above; it is not an independent open-problem claim.

## 1. Integer data with controlled sizes

Take \(k\ge2,\ L=6k,\ B=4,\ r=2,\ s=8\) in the preceding fan of paths, retaining the edge conductances. The vertex at level \(j\) in an earlier path \(i<j\) has mass \(3\cdot 2^{j+i}\). Modify the new path's initial mass at level \(j<k\) to
\[
             (L-3)4^j+3\cdot 2^j.
\]
The total level mass is now exactly \(W_j=L4^j\), since the earlier paths contribute \(3(4^j-2^j)\). All individual masses there are divisible by \(2^j\). Choose \(W_k=w_z=8\sum_{j<k}W_j\) at the terminal root. Let \(W=\sum_{j\le k}W_j=3L(4^k-1)\) be the total mass. The modified initial masses lie between \((L-3)4^j\) and \(L4^j\), so the holding probabilities are still at least \(1/2\). The path-prefix computation gives \(\max_x E_xT_z=O(k)\) in the lift, as before. In the quotient by levels, each mean passage is at least \(W_j/(2\cdot 4^j)=L/2\). Consequently its root hitting time from zero is \(\Omega(k^2)\), and its root stationary mass is \(8/9\).

## 2. Equal-size fibers and preservation of the loss

Put \(S=L2^k\). Replace each original vertex \(x\) by \(m_x=S w_x\) clones. From a clone of \(x\), choose the next macro vertex \(y\) with probability \(P(x,y)\) and a uniformly random clone of \(y\); this includes the case \(y=x\). The resulting kernel \(P^*\) is symmetric by \(w_xP(x,y)=w_yP(y,x)\). Its stationary law is uniform on the \(SW\) clones.

For each level \(j\), create \(W_j\) quotient labels. Send the clones of each vertex \(x\) at that level evenly onto those labels. This is possible: for \(j<k\), \(m_x/W_j=2^k w_x/4^j\) is integer by the divisibility above, and at \(j=k\) this ratio is \(S\). Every quotient label has exactly \(S\) preimages, so the quotient's stationary law is uniform on \(W\) labels. Write \(\bar P\) for the original quotient by levels. For labels \(a,b\) at levels \(j,\ell\), respectively, the new quotient has transition probability
\[
  \frac1S\sum_{x:\,\operatorname{lev}(x)=j}
       \frac{m_x}{W_j}
       \sum_{y:\,\operatorname{lev}(y)=\ell}\frac{m_y}{W_\ell}\,
                        \frac{P(x,y)}{m_y}
       =\frac{\bar P(j,\ell)}{W_\ell}.
\]
Thus it is itself a clone expansion, of the original level process.

Let \(H\) denote worst-start optimal stationary stopping time as before. In the lift \(P^*\), use an optimal macro stopping rule and then run one extra transition. The macro law remains stationary; given the final macro vertex its clone is fresh uniform, so this is a uniform stationary stop and \(H(P^*)\le H(P)+1=O(k)\). In the new quotient, let \(h\) on labels be the old mean hitting time of the root level from their level. It is maximal on level zero. Its drift satisfies \((I-\bar P^*)h=1-\mathbf1_{\{\text{level }k\}}/(8/9)\) by the displayed transition formula and the old hitting Poisson equation. For every finite-mean stationary stop started in level zero, optional summation therefore gives
\[
           E T\ge h(0)-E_{\mathrm{unif}}h\ge (8/9)h(0)=\Omega(k^2).
\]
Replacing \(P^*\) by \(P^\circ=(I+P^*)/2\) lazifies both chains, commutes with the stationary-flow quotient, and multiplies both stopping quantities by two (either by the hitting identities or by the inverse of \(I-P\) on centered functions). Finally \(W=3L(4^k-1)\) and \(SW=3L^2 2^k(4^k-1)\), so each logarithm is of order \(k\). The prior universal logarithmic bound supplies the other side of the ratio.

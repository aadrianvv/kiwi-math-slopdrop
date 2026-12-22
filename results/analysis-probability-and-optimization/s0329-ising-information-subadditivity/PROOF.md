# Shannon information subadditivity for ferromagnetic Ising graphs

**Research draft, 19 December 2026.** The exact Ising question was printed in [Peres, *Probability on Trees: An Introductory Climb* (1999), §16, “Remarks and unsolved problems,” item 3](https://math.bme.hu/~gabor/climb.pdf#page=64), from the 1997 Saint-Flour lectures, and in [Evans–Kenyon–Peres–Schulman (2000), §9, “An information inequality,” printed p. 431](https://projecteuclid.org/journals/annals-of-applied-probability/volume-10/issue-2/Broadcasting-on-trees-and-the-Ising-model/10.1214/aoap/1019487349.pdf#page=22). We prove their literal inequality on every finite ferromagnetic Ising graph, with a strengthened conditional block bound. The proof combines [Ding–Song–Sun (2023), Corollary 1.3](https://arxiv.org/pdf/2107.09243#page=2) with the fixed-odds binary information fact of [Hasenclever–Scholz, Proposition 8(a), supplement](https://arxiv.org/pdf/1302.6161#page=16) (published in 2016, DOI 10.2174/1876527001607010020); both ingredients are credited, and the short binary calculation is reproduced. [Abbe–Boix (2020), equation (8)](https://arxiv.org/pdf/1806.03227#page=4) is a related extension of EKPS for chi-squared information in the synchronization model: its right side sums path contributions, not the Shannon single-site terms of the Ising Gibbs measure. No claim concerns arbitrary positively associated random variables.

Let \(G=(V,E)\) be finite, with arbitrary finite \(J_e\ge0\), and let \(I_{G,h}\) denote mutual information under the Gibbs probability proportional to
\(\exp(\sum_{uv\in E}J_{uv}\sigma_u\sigma_v+\sum_{v\in V}h_v\sigma_v)\), where the \(h_v\)'s may have either sign. Write \(G\setminus P\) for the induced graph after deleting \(P\), and write \(I_{G,0}\) for zero field, with no pinned spins. The stronger pointwise pair comparison is, for any feasible spin assignment \(q\) on \(P\) and distinct \(u,v\notin P\),
\[
 I_{G,h}(\sigma_u;\sigma_v\mid\sigma_P=q)
 \ \le\ I_{G\setminus P,0}(\sigma_u;\sigma_v). \tag{1}
\]
In particular, at zero field the original claim is
\[
 I_{G,0}(\sigma_v;\sigma_W)\le\sum_{w\in W}I_{G,0}(\sigma_v;\sigma_w). \tag{2}
\]
For disjoint ordered blocks \(A=(a_1,\ldots,a_m)\), \(B=(b_1,\ldots,b_n)\), and a disjoint pinned set \(C\), the stronger bound is
\[
 I_{G,h}(\sigma_A;\sigma_B\mid\sigma_C=c)
 \ \le\ \sum_{i,j}
 I_{G\setminus(C\cup A_{<i}\cup B_{<j}),\,0}(\sigma_{a_i};\sigma_{b_j}), \tag{3}
\]
for each assignment \(c\) of positive probability. All edges on the right have their original weights. This bound also holds after averaging over \(c\).

## 1. Two-spin channel at a fixed odds ratio

For any positive binary joint table with entries \(a,b,c,d\) in row order, fix \(\Omega=ad/(bc)>1\). Its Shannon information \(I\) is uniquely maximized at \(a=d,\ b=c\) on this fixed-odds surface. For completeness, let \(\iota_z\) be the log of cell \(z\)'s probability divided by its product of margins. In this notation
\[
 \iota_a=-\log(1-(1-\Omega^{-1})d),\quad
 \iota_d=-\log(1-(1-\Omega^{-1})a),\qquad
 \iota_b=-\log(1+(\Omega-1)c),\quad
 \iota_c=-\log(1+(\Omega-1)b).
\]
For example \((a+b)(a+c)=a(1-d)+bc\), giving the first formula, and \((a+b)(b+d)=b(1-c)+ad\), giving the third.

Multiply \(a,d\) by \(e^t,e^{-t}\), respectively, and renormalize all four cells by their total, preserving \(\Omega\). The derivative of \(I\) at zero is \(a\iota_a-d\iota_d+(d-a)I\). This follows by differentiating \(I=\sum p_{ij}\log p_{ij}-\sum p_{i\cdot}\log p_{i\cdot}-\sum p_{\cdot j}\log p_{\cdot j}\); constants in its gradient disappear because the total mass stays one. If \(a<d\), the derivative is strictly positive: its first two terms are
\[
 ad\,[f(a)-f(d)],\qquad f(x)=\log(1-(1-\Omega^{-1})x)/x,
\]
and \(f\) strictly decreases by strict concavity of its logarithm as a function of \(x\), vanishing at zero before division. Interchanging \(a,d\) changes the derivative's sign. Thus moving towards equality increases \(I\). Exactly the same calculation with \(b,c\) and \(f(x)=\log(1+(\Omega-1)x)/x\) shows strict increase towards \(b=c\). The second normalization preserves the already equal first pair, proving the claim. At \(\Omega=1\) every table is independent. For a table proportional to \(e^{Jxy+hx+ky}\), \(x,y\in\{\pm1\}\), its odds ratio is \(e^{4J}\); the balanced table's correlation is \(\tanh J\), and its information is
\[
 \Phi(\tanh J),\qquad
 \Phi(s)=\tfrac12[(1+s)\log(1+s)+(1-s)\log(1-s)].
\]
The function \(\Phi\) is nondecreasing on \([0,1]\).

## 2. Balancing the pair before the zero-field comparison

After conditioning on \(P=q\), the remaining law is precisely Ising on \(H=G\setminus P\) with the unchanged couplings and fields \(h'_x=h_x+\sum_{y\in P:xy\in E}J_{xy}q_y\). Marginalize everything except \(u,v\). Its positive two-spin table has an effective representation proportional to \(e^{Jxy+\alpha x+\beta y}\), where \(J=(\log\Omega)/4\ge0\) by the ferromagnetic FKG inequality (nonnegative covariance of the two spins is equivalent to \(ad\ge bc\)). By §1, the actual pair information is at most \(\Phi(\tanh J)\).

Now add external fields \(-\alpha,-\beta\) at \(u,v\), **in the same graph \(H\)**. This multiplies the pair marginal by \(e^{-\alpha x-\beta y}\) and normalizes; the effective \(J\) remains exactly unchanged, but both marginal means become zero. Its truncated correlation therefore equals \(\tanh J\). Ding–Song–Sun Corollary 1.3 applies to these retuned, arbitrary-sign fields and gives
\[
 \tanh J\le\langle \sigma_u\sigma_v\rangle_{H,0}.
\]
Thus \(\Phi(\tanh J)\le I_{H,0}(\sigma_u;\sigma_v)\), as a zero-field pair has two uniform margins. This proves (1). The balancing step is important: an upper bound merely on the actual biased table's covariance would not give the needed comparison.

## 3. The chain rule and deleted graphs

Inside the conditional law given \(\sigma_C=c\), first expand the first argument of \(I(\sigma_A;\sigma_B)\) in the order of \(A\), and within each summand expand its second argument in the order of \(B\). This gives
\[
 I_{G,h}(\sigma_A;\sigma_B\mid\sigma_C=c)
   =\sum_{i,j}\mathbb E_{G,h}\!\left[
      I_{G,h}\!\left(\sigma_{a_i};\sigma_{b_j}\mid
      \sigma_C=c,\ \sigma_{A_{<i}},\ \sigma_{B_{<j}}\right)
        \,\middle|\, \sigma_C=c\right],
\]
where the inner conditional information is the value for each given realization of those prefix spins. Apply (1) with \(P=C\cup A_{<i}\cup B_{<j}\) for every possible realization. The resulting upper bound is deterministic and is exactly (3). At zero field, Griffiths monotonicity of the two-point correlation in the couplings shows that removing vertices from the zero-field graph can only lower each pair information: equivalently, first zero all incident couplings, then discard the resulting isolated spins. Taking \(A=\{v\}, B=W, C=\varnothing\) proves (2). If \(v\in W\), the \(w=v\) term alone is the entropy of \(\sigma_v\), so (2) also holds in that case.

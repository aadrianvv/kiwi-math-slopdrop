# Any single interior minimum forces full Perazzo

**Same-package companion, 19 December 2026**, to [all-socle second-entry rigidity](ilardi-full-perazzo-minimum-all-socle-rigidity.md). Let \(k\) have characteristic zero or prime characteristic strictly greater than \(d\), where \(d\ge4\), and let \(m\ge3\). Write \(D=d-1\), \(C_l(a)=\binom{a+l-1}{l}\), and fix \(r=m+C_D(m)\). For a standard graded Artinian Gorenstein \(k\)-algebra of socle degree \(d\) and embedding dimension \(r\), equality of **any one** interior Hilbert entry with its full-Perazzo minimum,
\[
   h_j=C_j(m)+C_{d-j}(m),\qquad 2\le j\le\lfloor d/2\rfloor ,
\]
forces the full Perazzo algebra, up to \(k\)-linear coordinates. Symmetry gives the same conclusion for \(d-j\). No equality of the other entries is assumed. The numerical minima are already on main; this is a geometric strengthening of [R401](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/571eec0e8145a80d891a1ed5501ad810d8a87c27/results/algebra-and-coding/r401-gorenstein-hilbert-projections/PROOF.md), not a new numerical minimum.

## 1. The unique extremizing colex prefix

In R401 specialize \(i=1,\ t=j-1\) and write \(\rho=d-j+1\) for the bottom of the high-weight interval (called \(m\) in that proof). Set \(M_*=C_D(m)\). It is the largest feasible prefix of degree-\(D\) colex since its degree-one shadow has size \(m\) and \(M+b_1(M)\) increases strictly in \(M\). This prefix consists of all degree-\(D\) monomials in \(y,u_1,\ldots,u_{m-1}\), with \(y\) the lowest variable as in R401.

For this fixed \(j\), a term of non-\(y\) weight \(l\) changes the drop by \(+1\) for \(l\in[\rho,D]\), by \(-1\) for \(l\in[2,j]\), and by zero otherwise. In a block with fixed tail on \(u_2,u_3,\ldots\), the weights run from the degree \(a\) of the tail through \(D\) consecutively. Thus the drop along a block takes its maximum at one of its endpoints, counting the preceding position: first the increments are nonpositive and then they are nonnegative. Every complete block has nonnegative gain, since the low and high weight intervals have the same size, the high one is strictly above the low one, and their intersections are taken with \([a,D]\). Because \(m\ge3\), the last block of the full prefix is a **single** term: the pure \(D\)-th power of \(u_{m-1}\), with all \(D\) factors in its fixed tail. Its increment is \(+1\) for every \(j\) in the theorem. Therefore every earlier prefix, including one ending inside an earlier block, has strictly smaller drop. The full prefix is the unique maximizer for this individual entry.

## 2. Saturation of the full pencil

Use the necessity construction of R401 §§2–5 for an algebra with the stated equality, with notation \(V=A_1\) and a general \(P\in V\). In detail, \(U_a=\ker(P^a:V\to A_{a+1})\), \(R_a=P^{a-1}U_a\), and \(q=\dim U_t=\sum_{l=\rho}^D x_l\). The profile \(x_l\) from equation (5) obeys Macaulay growth and
\[
  \sum_{l=0}^D x_l+x_0+x_1\le r,\qquad
  \sum_{l=\rho}^Dx_l-\sum_{l=2}^j x_l\ge r-h_j .
\]
This construction applies to a positive drop here: the full-prefix high and low intervals are reflected by \(l\mapsto d+1-l\), and \(C_{d+1-l}(m-1)>C_l(m-1)\) for \(2\le l\le j\). The compression in R401 §5 preserves the total \(q\) on the high interval, weakly reduces each entry below that interval, and does not decrease the drop. By §1 and equality the compressed prefix must be \(M_*\), so the compressed profile is \(x'_l=C_l(m-1)\) at every \(l\). Its cost is exactly
\[
   \sum_{l=0}^D C_l(m-1)+C_0(m-1)+C_1(m-1)=r.
\]
The unchanged high sum and \(x'_l\le x_l\) below \(\rho\) force \(x_l=x'_l\) for every \(l<\rho\). Macaulay growth then bounds \(x_l\le x'_l\) for all \(l\ge\rho\), since the complete binomial profiles have equality in each growth step. The unchanged sum on that interval forces equality there too.

Let \(R=R_t\) in its degree-\(\rho\) inverse-system model, and \(c_l=\dim R A_{\rho-l}\) be its combined derivative dimensions. The proof of R401 (6) and (8) gives the uncompressed inequality
\[
 r\ge q+\sum_{l=2}^{\rho-1}c_l+2(x_0+x_1),
 \qquad c_l\ge x_l .
\]
Indeed the lower bound on \(\dim U_{d-2}\) in (6) comes from the successive subspaces \(R_tA_{a-t}\subset R_a\), before replacing the combined ranks by the single-direction ranks; the pencil image in (8) has dimension at least \(x_0+x_1\). Since the fully saturated \(x_l\)'s already spend all \(r\), every \(c_l=x_l\) for \(2\le l<\rho\), and \(c_\rho=\dim R=x_\rho\) as well. In particular we know the combined degree-two and degree-three dimensions (\(\rho\ge3\)), not just their contractions along a pencil.

## 3. Recovering the first kernel and applying rigidity

The argument of §2 of the linked second-entry proof, applied to this coefficient system \(R\) rather than the first kernel, now gives \(R=\operatorname{Sym}^{\rho} U_P\) for an \((m-1)\)-plane \(U_P\): the exact combined \(c_2,c_3\) are the polynomial-ring pair on \(m-1\) variables, Gotzmann gives a saturated linear plane after taking the quadratic ideal, and the absence of essential linear annihilators gives precisely those variables. Its top dimension is the full \(C_\rho(m-1)\).

In R401 (4), \(R_a V\subset R_{a+1}\) on the generic rank locus. Consequently, writing \(W_P=R_1=\ker(P:V\to A_2)\), every \((t-1)\)-fold derivative of \(\partial_{W_P}F\) lies in \(R=\operatorname{Sym}^\rho U_P\). For any differentiator \(v\in U_P^\perp\), all order-\((t-1)\) derivatives of \(\partial_v\partial_w F\), \(w\in W_P\), thus vanish. This forces \(\partial_v\partial_w F=0\): the order is at most the degree \(D-1\), and in characteristic zero or \(>d\) a nonzero homogeneous form has some nonzero derivative of every order up to its degree. Hence \(\partial_{W_P}F\subseteq\operatorname{Sym}^D U_P\). Now \(\dim W_P=\dim R_1=x_D=C_D(m-1)\), so equality holds. Also \(P W_P=0\) gives \(U_P\subset P^\perp\).

This is exactly the first-kernel geometry (3) of the linked note, on a nonempty generic open. The common-base recovery, compatibility of mixed derivatives, and original-field descent there now give the actual full Perazzo algebra. Conversely that algebra attains every minimum by its standard bidegree count. The argument does not assert rigidity away from the full codimension or in a smaller characteristic.

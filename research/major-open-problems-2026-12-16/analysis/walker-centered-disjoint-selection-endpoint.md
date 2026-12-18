# Attainment at Walker's sharp line constant

This completes the endpoint in Walker's Problem 7.53(a), Hayman–Lingham pp. 203–204, left open by the supremal statement in the companion on centered disjoint selection. Let
\[
                   C_*=\frac{11+\sqrt{61}}{12}.
\]
For every compact \(E\subset\mathbb R\) and arbitrary assigned open intervals \(I_x=(x-r_x,x+r_x)\), \(r_x>0\), a finite disjoint subcollection of the **original** intervals has total length at least \(|E|/C_*\). If \(E\ne\varnothing\) it can be taken strictly longer than \(|E|/C_*\). No larger universal coefficient works, by the sharpness direction in the companion via Melas's centered maximal inequality. Thus the endpoint as well as the sharp supremum is resolved.

**Proof.** Let \(S\) be the supremum of finite disjoint total lengths; if \(S=\infty\) or \(E=\varnothing\) there is nothing to prove. As in the companion, \(P(t)\), the supremum with all selected right endpoints \(\le t\), satisfies \(P(x+r_x)\ge P(x-r_x)+2r_x\) by appending \(I_x\). The positive Stieltjes measure \(\mu\) of \(P(t+)\) has mass \(S\) and satisfies
\[
                  \mu([x-r_x,x+r_x])\ge2r_x\quad(x\in E).
\tag{1}
\]
Reflect about \(R+r/2\), where \(R=\max E\), \(r=r_R>0\). More explicitly put \(\sigma(x)=2R+r-x\), \(E'=\sigma(E)\), and \(\nu=\mu+\sigma_*\mu\). The sets \(E\) and \(E'\) are disjoint and have the open gap \((R,R+r)\) between them. Equation (1) and reflection show \(M\nu\ge1\) on \(E\cup E'\).

For every \(x\) in the gap, the radius
\[
                  b_x=r+\max\{x-R,\ R+r-x\}<2r
\]
gives a closed interval centered at \(x\) containing both \([R-r,R+r]\) and its reflection \([R,R+2r]\). The two measure summands in \(\nu\) contribute at least \(2r\) each there. Hence \(M\nu(x)\ge 4r/(2b_x)>1\). The closed-interval maximal operator agrees with the usual open-interval supremum by an arbitrarily small enlargement, which also preserves this strict gap inequality if needed.

Apply Melas's [Annals paper](https://annals.math.princeton.edu/2003/157-2/p08), Theorem 2 (general finite Borel measures) to \(\nu\), with thresholds increasing to \(1\). It gives
\[
                         2|E|+r\le C_*\nu(\mathbb R)=2C_* S .
\]
In particular \(S>|E|/C_*\), and a finite selection exceeds \(|E|/C_*\) by the definition of \(S\). This use of reflection is related to the reflection–translation step in Melas's appendix, but relies specifically on the positive-radius witness at the greatest **prescribed center** \(R\). It does not imply or assume a general nonattainment theorem for the centered Hardy–Littlewood maximal inequality.
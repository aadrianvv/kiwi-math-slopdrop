# Quadratic cyclotomic reciprocity for group near-factorizations

A near-factorization of a finite group \(G\) is a pair of subsets \(A,B\) such that each nonidentity element is a unique product \(ab\), and identity never a product. Equivalently the two \(0,1\) Cayley matrices factor \(J-I\). Write \(N=|G|\), \(r=|A|\), \(s=|B|\), so \(rs=N-1\); nontrivial means \(r,s>1\).

**Theorems.**
1. Every finite abelian group of exponent dividing one of \(8,10,12\) with a nontrivial near-factorization is cyclic. In fact the only possible nontrivial groups in this range are \(C_5\) and \(C_{10}\), both of which have the known cyclic examples.
2. If any finite group \(G\) has an abelian quotient \(H\) of order \(q\) and exponent dividing one of \(8,10,12\), then any near-factorization satisfies
   \[
       r^4\equiv s^4\equiv1\pmod q,
       \qquad
       r^4\equiv s^4\equiv1\pmod {2q}\quad\text{if }N\text{ is even}.
   \]
   If \(q\) is a power of two with \(q\ge4\), a nontrivial factor therefore has \(\min(r,s)\ge q/2-1\). In particular an exponent-at-most-eight abelian 2-group quotient so large that \(N<(q/2-1)^2+1\) rules out every nontrivial factor. For example this excludes \((C_{16})^d\) for \(d\ge2\), and \((C_{32})^d\) for \(d\ge3\), of unbounded order. This condition is about quotient size, not a bound on \(N\) or the exponent of \(G\).

The problem and initial arithmetic obstructions come from [de Caen, Gregory, Hughes and Kreher (1990), *Near-factors of finite groups*](https://combinatorialpress.com/ars-articles/volume-029-ars-articles/near-factors-of-finite-groups/), with earlier near-factor work by de Bruijn. [Kreher–Martin–Stinson (2026), §4](https://link.springer.com/article/10.1007/s10801-026-01542-7) reviews that all abelian groups of exponent \(2,3,4,6\) were already covered and proves the noncyclic abelian order-\(<200\) exclusion. Their Theorems 4.2 and 4.4 give the strong near-flat bound for old exponents and prime-power congruences for **elementary** abelian quotients; these are not the reciprocal pairing on all characters of quotient exponent eight. For example their exponent-four quotient criterion applied to \((C_{16})^d\) permits \(r=4^d-1,s=4^d+1\); the new exponent-eight criterion rules it out for \(d\ge2\). Their order-50 case below is prior as a nonexistence result; we give an independent short structural proof. No exact new-scope overlap was found in focused primary and Cinna repo searches. The unrestricted noncyclic abelian index-one problem remains unanswered.

## 1. Reciprocity on every character orbit of the quotient

Project the group-ring equation to the abelian quotient \(H\). Write \(a_h=|A\cap \pi^{-1}(h)|\), \(b_h=|B\cap \pi^{-1}(h)|\), and use additive notation on \(H\). Then
\[
         a*b=(N/q)\mathbf 1_H-\delta_0 .
\]
Hence \(\widehat a(\chi)\widehat b(\chi)=-1\) at every nontrivial character \(\chi\), with the Fourier convention \(\widehat a(\chi)=\sum_h a_h\chi(h)\). If \(\chi\) has order \(e\), then \(u=\widehat a(\chi)\) is a unit of the cyclotomic integer ring: the algebraic integer \(-\widehat b(\chi)\) is its inverse. The element \(w=u\overline u\) is a totally positive unit of the maximal real cyclotomic subfield. The root-order possibilities here have real degree at most two. In degree one \(w=1\); in degree two its conjugate is \(w^{-1}\), since the norm is a positive rational-integer unit. That conjugation is induced by a power \(\chi\mapsto\chi^k\) with \(\gcd(k,e)=1\). Choose one such power for each exact order \(e\), and use identity in degree one. This permutes the nontrivial characters and gives
\[
        |\widehat b(\chi)|^2=|\widehat a(\chi^k)|^2 .
\]
Parseval and the trivial-character contributions \(r^2,s^2\) now give the *exact* identity
\[
        r^2-s^2=q\left(\sum_h a_h^2-\sum_h b_h^2\right).         \tag{1}
\]
The difference of the sums of squares has parity \(r-s\). Thus \(r^2\equiv s^2\pmod q\), and if \(N\) is even then \(r,s\) are odd and the same congruence holds modulo \(2q\). Since \(rs=N-1\), we have \((rs)^2\equiv1\pmod q\); if \(N\) is even then \(2q\mid N(N-2)=(rs)^2-1\) as well. Multiplying the square-size congruence by \(r^2\) gives the fourth-power congruences, and similarly for \(s\).

For \(q=2^a\) and odd \(r\), \(v_2(r^2+1)=1\) and, unless \(r=1\), one of \(v_2(r-1),v_2(r+1)\) is exactly one. Thus \(r^4\equiv1\pmod{2q}\) implies \(r\equiv\pm1\pmod{q/2}\). The lower bound follows for both nontrivial factors and \(rs=N-1\) gives the size criterion. If \(G=(C_{16})^d\) or \((C_{32})^d\), take \(q=8^d\): the displayed examples follow directly since \((2^{3d-1}-1)^2>2^{4d}-1\) for \(d\ge2\), and \(>2^{5d}-1\) for \(d\ge3\). (These follow from \(3d-1\ge 2d+1\) or \(3d-1 >5d/2\), checking \(d=3\) directly in the second case.)

## 2. The complete low-exponent scope

Take \(H=G\). Now the arrays are indicators, so (1) says \((r-s)(r+s-N)=0\). The second case together with \(rs=N-1\) is trivial. Hence a nontrivial factor requires \(r=s\) and \(N-1=r^2\).

If \(4\mid N\), this is impossible modulo 4. Thus the exponent-eight case has no nontrivial example. For exponent dividing 12 with \(4\nmid N\), the exponent already divides 6. In that case every nontrivial character has real degree one and every squared modulus is 1, so Parseval gives \(Nr-r^2=N-1\), forcing triviality. This also handles any of the lower degrees already known.

For exponent dividing 10, the remaining orders are \(N=5^d\) or \(N=2\cdot5^d\). The equation \(r^2+1=5^d\) has no solution for \(d>1\) by [Lebesgue 1850](https://www.numdam.org/item/NAM_1850_1_9__178_0/), or by the consecutive-powers theorem. For \(r^2+1=2\cdot5^d\), the classical Størmer/Ljunggren result (stated and derived as Lemma 2.6 of [Zhu–Le–Togbé, 2012](https://doi.org/10.1017/S000497271200010X)) leaves only \(d\le2\): for integer power \(d>2\) the only nontrivial solution of \(x^2+1=2y^d\) has \(y=13\), not 5. Orders \(5,10\) are cyclic. The remaining order-50 group with exponent dividing 10 is \(C_2\times C_5^2\).

## 3. The six-direction order-50 check

Suppose \(G=C_2\times H\) with \(H=\mathbb F_5^2\), let \(t=(1,0)\) be its unique nonzero involution, and suppose \(r=s=7\). By the [de Caen et al. inversion multiplier, recapitulated as Lemma 1.2 in Kreher–Martin–Stinson](https://link.springer.com/article/10.1007/s10801-026-01542-7), we can take both factors symmetric under negation.

Use the single global multiplier \(k=7\) modulo ten, acting as 2 on \(H\) and fixing \(t\). It induces the other real embedding on the characters of order 5 or 10. Thus \(|\widehat B|^2=|\widehat{kA}|^2\) including at the trivial character, because \(r=s\). Fourier inversion identifies their integer autocorrelations:
\[
              \mathbf1_B*\mathbf1_{-B}
                      =\mathbf1_{kA}*\mathbf1_{-kA}.
\]
Unique sums imply \(A-A\) and \(B-B\) intersect only in 0 (otherwise the shared difference gives two sum representations). Therefore \(A+kA\) also has 49 distinct sums. If its missing point is \(g\), it is fixed by negation since \(A=-A\); hence \(g=0\) or \(g=t\). Evaluating its sum indicator at the order-two character gives \(\widehat A(\chi)^2=-\chi(g)\), so \(g=t\). Equivalently \(A+kA=G\setminus\{t\}\) uniquely. One also obtains \(B=kA-t\) by uniqueness of the mate, though that is not needed below.

Since \(kt=t\), the common autocorrelation value for \(B-B\) and \(A-A\) at \(t\) must be zero. Thus \(A\) projects injectively onto a symmetric 7-set \(C\subset H\). It contains 0 and three antipodal pairs. At each nontrivial character of \(H\), the real number \(\widehat C\) has quadratic norm \(-1\): the identity for \(A+kA\) gives \(\widehat C(\chi)\widehat C(\chi^2)=-1\) since \(t\) projects to 0. For a nonzero linear functional on \(H\), write the five fiber counts of \(C\) as \((n_0,n_1,n_2,n_2,n_1)\); here \(n_0+2n_1+2n_2=7\) and \(n_0\) is positive odd. If \(\rho=\zeta_5+\zeta_5^{-1}\), then \(\rho^2+\rho-1=0\) and \(\widehat C=(n_0-n_2)+(n_1-n_2)\rho\). Its norm, for \(u=n_0-n_2,v=n_1-n_2\), is \(u^2-uv-v^2=-1\). Checking \(n_0=1,3,5,7\) gives exactly
\[
          (n_0,n_1,n_2)=(1,1,2),(1,2,1),(3,0,2),(3,2,0).
\]
Hence each kernel line contains at most one antipodal pair of \(C\), and if it contains one, the other two pairs project to the same unordered nonzero fiber pair. Write the three pairs as \(\{\pm u\},\{\pm v\},\{\pm w\}\) with \(u,v\) independent. The kernel lines through \(u\) and through \(v\) show that both coordinates of \(w\) in this basis are \(\pm1\). By choosing signs of representatives set \(w=u+v\).

Each element of \(C\) lifts to exactly one point of \(A\); write \(e_x\in\mathbb F_2\) for the lift's \(t\)-coordinate, so \(e_{-x}=e_x\). The projected sum \(x+2y\) of a pair in \(A+kA\) has \(t\)-coordinate \(e_x+e_y\). For \(x=u\), the distinct ordered pairs \((u,u),(0,-u)\) give the same projection \(-2u\); uniqueness therefore requires \(e_u\ne e_0\). The same holds for \(v,w\), so \(e_u=e_v=e_w\). But \((u,v)\) and \((-u,w)\) have equal projection \(u+2v=-u+2w\) and equal \(t\)-coordinate, contradiction. This finishes the order-50 case and Theorem 1.

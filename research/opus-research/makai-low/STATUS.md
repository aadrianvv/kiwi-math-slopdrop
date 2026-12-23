# makai-low — STATUS (work in progress)

AI-generated research draft, not peer reviewed. Follow-up to ../makai (non-strict disproof for k>=2, d>=k+4). N = non-strict max, N_s = strict max,
W = sum 2^-codim of a mixed family.

## (C) strict version — DISPROOF FOUND (to be written up in PROOF.md)
2103.13182 has no separate conjecture for strict families; the bound 2^(d-k) for antipodal ones applies to them. Claim: N_s(k,t) > 2^t for k>=21, t>=49.
1. Curve trick: base family strict, codim>=2. In the open cone of functionals pick g_i (kills V_i, >0 on p_l-p_i) outside cone{f_ij}, so there is w_i with
   f_ij(w_i)>0 for all j, g_i(w_i)=0. Put p_i(t)=p_i+t v_i+(t^2/2)w_i, direction v_i+t w_i. Exact identity p(t')-p(t)=(t'-t)(v+t w)+(t'-t)^2/2 w, so
   any two members (i,t),(j,s), i!=j, are strictly exposed against all other members incl. (i,t').
2. One extra dimension with hierarchical scales (Gerencser-Harangi's trick for acute sets, arXiv:1709.03411): p_l -> p_l+a_l(c-p_l), height sqrt(a_l),
   a_1>>a_2>>...; needs for i<j (i earlier) a functional constant on A_i and A_j that exposes A_j among the ties of f_ij at A_j.
3. Words I in {0..6}^r with dim a(I)<=k times faces of [0,1]^k with k-a(I) free coordinates; order by decreasing a(I). Count sum_{j<=k}[x^j](1+8x+8x^2)^r
   in codim 4r+1; r=12,k=21 gives ratio 1.025 over 2^49.
## (D) growth: words of fixed total codim: sup_k N(k,t) >= L^{t(1+o(1))}, L^4=2L^2+4L+1, L=2.04747...; works strictly too. In general sum L^{-codim_i}=1.
## (A) mixed families in R^3: W<=1 PROVED on paper (planar member -> hyperplane reduction; else p+2s<=8 by Theorem 4.1 of 2103.13182 for s=4 and by
   Theorems 5, 6 of Schuermann-Swanepoel math/0506240 (6- and 7-point antipodal sets) for (s,p)=(3,3),(2,5); (1,7) by equality in Danzer-Grunbaum).
   This does NOT give N(k,3)<=8 (families of codim 3 need not live in R^3: strict 8-member families spanning R^4, R^5 exist numerically).
## (B) nothing proved. Search with real-size members (weak.cpp in scratch): segments in R^4: 8 found often, 9 never, 8+point never (eps 0.1).
## New (floating point): strict family with codims 3^8,4 (W=17/16) in R^5 (8 two-dim sets + 1 segment), found by "squeezing" a 3^8,5 solution with
margin 5e-5 (found_3x8_4.txt: tensor factors as in ../makai/explore_ranks.cpp). Small margins matter: 2e-4 failed, 5e-5 worked. Next: squeeze 4->3 (A), ambient 5->4 (B).

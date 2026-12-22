# Strong approximation of the three-dimensional Wiener-sausage surface process

This is a same-package strengthening of the proved d=3 surface CLT, not another open-problem count. In the notation of the accompanying area–volume coupling theorem (standard Brownian motion in R³, closed unit sausage), on an extension carrying a one-dimensional standard Brownian motion β, for every δ>0,
    S_t = 2πt + 4√2 π β(t log t)
                 + o(t^(1/2)(log t)^(1/4+δ))       a.s. as t→∞.              (1)
In particular the surface process has the usual and Chung iterated-logarithm laws
    limsup (S_t−2πt)/√(2t log t log log t)=4√2π,   liminf=−4√2π;
    liminf √[log log t/(t log t)] sup_{0≤s≤t}|S_s−2πs|=2π².
All these statements involve the actual topological surface simultaneously at real times. No path continuity of the area statistic is presupposed. The strong approximation for the **volume** used here is exactly [Csáki–Hu, *Strong approximations of three-dimensional Wiener sausages*, Theorem 1.1 and Corollary 1.2](https://users.renyi.hu/~csaki/pdf/saus.pdf#page=2).

## 1. All-order norms of the centered residual

Write Y_t=(S_t−ES_t)−2(V_t−EV_t). The companion proof gives for the uncentered merge defect Δ of area minus twice volume an L² bound C T^(15/32), uniformly for two independent paths of lengths ≤T (hence for adjacent intervals after reversal and translation). The deterministic local surface bound there also gives |Δ|≤C N where N is the number of common fixed-enlargement cubes. The following moment bound holds uniformly for independent paths of lengths at most L≤T, T, including arbitrary initial displacement:
    ||N||_p ≤ C_p [(1+L)(1+T)]^(1/4),          1≤p<∞.                       (2)
For integer p, expand N^p and bound each p-hit probability by the sum over p! possible orders of its fixed-cube first hits. Each order has the product envelope g_L(z_1−b)∏_{i=2}^p g_L(z_i−z_{i−1}) after relabeling, with g_L as in the main proof and b the start. Repeated sites or overlapping balls cause no problem since bounded-separation envelopes are at least one. Its squared sum over all p-tuples factors into p squared sums of g_L, each O(√(1+L)), uniformly in b. Use Cauchy–Schwarz between the two independent paths' envelopes and take the p-th root. The ceiling integer gives the other p.

Interpolate the L² defect bound with the L^(2p) bound C_p√T from (2). For p≥2 this gives ||Δ−EΔ||_p≤C_p T^(1/2−1/[32(p−1)]). At each dyadic scale in the unit-block grouping, the centered defects on disjoint groups are independent. The usual L^p bound C_p√m max_i||X_i||_p for the sum of m independent centered variables then gives a summable scale contribution. Exactly the same grouping as in the companion now yields ||Y_t||_p≤ C_p√t for t≥1. It also gives, via just one split and (2),
    ||Y_{s+h}−Y_s||_p ≤ C_p(√h+[(1+s)(1+h)]^(1/4))      (s≥0,h≥1).           (3)

## 2. Maximal bound at every real time

Let T be a dyadic integer and p>4. For dyadic grids of integer mesh h=T2^(−j)≥1 in [0,T], (3) bounds the maximum of the at most 2^j adjacent mesh increments in L^p by C_p√T·2^(−j(1/4−1/p)). Summing over levels gives || max_{0≤k≤T,k integer} |Y_k| ||_p≤C_p√T: write each integer prefix by its successive dyadic approximations, using the whole interval at the endpoint.

For the real-time extension there is a pathwise short-tail bound. On i≤t≤i+1, the volume change is bounded by the volume of the short-tail sausage, while the absolute area change is bounded by its area plus the old/short-tail merge loss. The deterministic unit-cube local bound and the merge inequality bound both uniformly by C(1+sup_{i≤u≤i+1}|B_u−B_i|)^3. In particular this is a bound for all t in the interval, not a continuity or modulus claim. Taking the maximum over i≤T costs at most C_p T^(1/p) in L^p; centering adds only a uniform constant. Joint measurability in the compact path and radius/chronological interval gives universal measurability of the real-time supremum, or the same conclusions follow with the explicit measurable upper bound just given. Therefore
    ||sup_{0≤t≤T}|Y_t|||_p≤C_p√T.
With T=2^j, Markov and Borel–Cantelli give Y_t=O(√t(log t)^ε) a.s. for every ε>0, by taking pε>1 and then a countable intersection. The dyadic bounds cover all large real t.

## 3. Transfer of the exact clock

In Csáki–Hu Theorem 1.1 the Brownian volume coefficient is C(K)²/(π√2) for the normalization whose mean is C(K)t+O(√t). For the unit ball this capacity is 2π, so twice the volume fluctuation coefficient is 4√2π. Both deterministic mean errors, ES_t−2πt and EV_t−2πt, are O(√t) by the exact three-dimensional means. The just-proved residual estimate and their strong approximation now give (1). The displayed iterated-logarithm constants follow from the corresponding laws for β under t↦t log t (or from their volume Corollary 1.2 and the same residual bound). For Chung’s law, choose 0<ε<1/2, so the residual supremum is o(√[t log t/log log t]); the same is true of the strong-approximation error by choosing δ<1/4 and applying its eventual bound uniformly to all times up to t. No new claim is made for different surface radii jointly or for lower intrinsic volumes.
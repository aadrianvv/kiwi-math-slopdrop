# The first missing Brownian span has no atoms

Independently checked companion to [the all-level longest-excursion result](evans-pitman-tang-longest-excursion-all-levels.md). It answers the \(T_1\)-diffuseness clause of [Evans–Pitman–Tang, *The spans in Brownian motion*, Open Problem 3.6(1)](https://arxiv.org/pdf/1506.02021#page=11). The [span invariance note](../s0352-evans-pitman-tang-brownian-span-invariance/PROOF.md) already uses the fixed-lag Gaussian-extrema observation to prove that the span-set boundary is Lebesgue-null; we use the same observation to control the distribution of its first point. It does not assert absolute continuity of \(T_1\) or either clause for the span volume \(S_1\).

Let \(B\) be standard Brownian motion on \([0,1]\), and set
\[
 \operatorname{Span}(B)=\{t-s:0\le s\le t\le1,\ B_t=B_s\},\qquad
 T_1=\inf\{h>0:h\notin\operatorname{Span}(B)\}.
\]
Write \(B_s=b_s+sZ\), where \(b\) is a standard Brownian bridge independent of \(Z=B_1\), a standard normal. For every fixed continuous bridge define the functions
\[
 L_b(h)=-\frac{1}{h}\max_{0\le s\le1-h}(b_{s+h}-b_s),\qquad
 U_b(h)=-\frac{1}{h}\min_{0\le s\le1-h}(b_{s+h}-b_s).
\]
They are continuous on \((0,1]\). For example substitute \(s=(1-h)v,\ v\in[0,1]\), and take extrema of a jointly continuous function on the fixed compact parameter interval. At \(h=1\) both equal zero. By the intermediate value theorem as \(s\) varies,
\[
               h\in\operatorname{Span}(B)\quad\Longleftrightarrow\quad
               Z\in[L_b(h),U_b(h)] .
\]

Fix a deterministic \(0<h_0<1\). If \(T_1=h_0\), continuity and admission of every \(0<h<h_0\) show \(Z\in[L_b(h_0),U_b(h_0)]\). Moreover \(Z\) cannot be in its strict interior: that would admit a whole neighborhood of \(h_0\), contradicting that missing spans have infimum \(h_0\). Thus \(Z\) must equal one of the two bridge-determined endpoints. Conditional on \(b\), each equality has probability zero. For \(h_0=1\) admission of every smaller span similarly forces \(Z=0\). The endpoint \(0\) is not an atom by the original result, or directly because Brownian motion has a genuine complete excursion of some positive length in its interior almost surely. For the direct argument, its maximum over a fixed nontrivial interval is strictly above both endpoint values by one-sided oscillation. An intermediate level gives an excursion with equal endpoints and strictly larger interior; for every smaller lag, increments of that lag measured from the left and right ends have opposite signs, so the intermediate value theorem gives an equal-position pair. This puts a nontrivial interval of spans at zero. We conclude that \(T_1\) is diffuse.

The same argument gives a conditional survival formula. For \(0<t\le1\), let
\[
 A_b(t)=\sup_{0<h\le t}L_b(h),\qquad D_b(t)=\inf_{0<h\le t}U_b(h).
\]
Then \(\mathbb P(T_1\ge t\mid b)=(\Phi(D_b(t))-\Phi(A_b(t)))_+\), with the usual conventions at infinite endpoints. Indeed \(T_1\ge t\) is admission of every smaller lag, which by continuity also admits \(t\), and this is exactly membership in the intersection of the displayed intervals. This formula alone does not exclude singular continuous components after averaging over bridges.

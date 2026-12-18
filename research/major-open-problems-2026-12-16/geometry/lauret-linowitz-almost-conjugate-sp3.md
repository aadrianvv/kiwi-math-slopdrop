# Almost conjugate subgroups of \(\operatorname{Sp}(3)\) with different fundamental groups

Research draft, 18 December 2026. Independently checked internally; not externally peer reviewed.

In the \(\operatorname{Sp}(3)\) case, [Lauret–Linowitz, Question 7.5, NYJM 30 (2024), p. 714](https://nyjm.albany.edu/j/2024/30-31v.pdf#page=33) has a positive answer: two subgroups of order 16 are almost conjugate but not even isomorphic. In particular \(\operatorname{Sp}(3)\) with any fixed bi-invariant metric covers two Laplace-isospectral compact manifolds that are not homeomorphic.

The \(\operatorname{Sp}(3)\) question also appears in [Lauret's December 2022 original MathOverflow formulation](https://mathoverflow.net/questions/437030/almost-conjugate-subgroups-of-compact-simple-lie-groups). There is an ambiguity in the printed survey: the exception list in its introductory Theorem 1.16 omits \(\operatorname{Sp}(3)\), but its stated symplectic construction in §7 only gives \(\operatorname{Sp}(n)\) for \(n\ge4\), and the very next question explicitly includes \(\operatorname{Sp}(3)\). We provide a direct low-rank construction, not a new claim for the higher ranks. The published eight-element orthogonal pair in (30) and its spin lifts used there are not the following subgroups. Targeted searches for this \(\operatorname{Sp}(3)\) question and for almost-conjugate quaternionic group pairs did not find this specific construction.

## 1. Two groups and their class table

Use the diagonal embedding of \(\operatorname{Sp}(1)^3\) in \(\operatorname{Sp}(3)\), and quaternion units \(i,j\) with \(i^2=j^2=-1\), \(ij=-ji\). Put
\[
 Z=\{(\epsilon_1,\epsilon_2,\epsilon_3):\epsilon_k\in\{1,-1\},\ 
                 \epsilon_1\epsilon_2\epsilon_3=1\}.
\]
Define the two finite subgroups of \(\operatorname{Sp}(3)\) by
\[
 \begin{split}
 H_{\rm na}&=\langle Z,x=(i,j,1),y=(j,i,1)\rangle,\\
 H_{\rm ab}&=\langle Z,a=(i,1,i),b=(1,i,i)\rangle.
 \end{split}                                                     \tag{1}
\]
The group \(Z\) is central in the diagonal subgroup containing them. In the first group \(x^2=y^2=[x,y]=(-1,-1,1)\in Z\), so its elements are the four distinct cosets \(Z,xZ,yZ,xyZ\); the latter three all have pure imaginary unit entries in the first two coordinates. This group is nonabelian (in fact \(\langle x,y\rangle\simeq Q_8\) and \(H_{\rm na}\simeq Q_8\times C_2\)). In the second group \(a,b\) commute and their squares generate \(Z\). The cosets \(Z,aZ,bZ,abZ\) are distinct since the sets of imaginary coordinates in the three noncentral cosets are respectively \(\{1,3\},\{2,3\},\{1,2\}\); \(ab=(i,i,-1)\). This group is abelian of order 16, necessarily \(C_4\times C_4\) since \(a,b\) generate it and each has order 4.

The conjugacy class of a diagonal matrix in \(\operatorname{Sp}(3)\) is determined by the unordered list of three quaternionic eigenangles in \([0,\pi]\): each diagonal unit quaternion is conjugate within its own \(\operatorname{Sp}(1)\) to \(\cos\theta+i\sin\theta\), and coordinate permutations are symplectic. Conversely the associated complex six-dimensional eigenvalue multiset consists of the three pairs \(e^{\pm i\theta}\) and distinguishes the unordered lists. The four elements of \(Z\) give the identity and three elements with two minus signs. In each of the three other cosets in each group, two entries are pure imaginary and the third is a real sign, which is positive or negative twice each as \(Z\) varies. The complete table in either group is therefore
\[
 \begin{array}{c|r}
 \text{unordered angles} & \#\\\hline
 (0,0,0)&1\\
 (0,\pi,\pi)&3\\
 (0,\pi/2,\pi/2)&6\\
 (\pi/2,\pi/2,\pi)&6.
 \end{array}
\]
This is equality of intersections with every ambient conjugacy class, proving almost conjugacy. The groups cannot be conjugate because one is abelian and the other is not.

## 2. The quotient manifolds

Right multiplication by either finite group is free and isometric. For completeness, the eigenspaces of the Laplacian on the compact group with any bi-invariant metric are finite-dimensional and invariant under right translations; on the quotient, the eigenspace is the subspace of right invariants by the relevant finite group. Its dimension is the average of the right-translation character over that group. These character averages coincide by the class table, proving isospectrality exactly as in the group-type Sunada argument. The universal covering space is \(\operatorname{Sp}(3)\) itself since it is simply connected. The respective fundamental groups are therefore \(Q_8\times C_2\) and \(C_4\times C_4\), so the quotients are not homeomorphic, and in particular not isometric. No assertion is made here for the three other groups in Question 7.5.

The [December 2026 Left to Solve result](https://lefttosolve.com/p/mo-437030) formalizes and refutes a distinct preliminary assertion about the displayed SO(6) pair. It does not answer the Sp(3) case.

"""Floating-point sanity check (not part of the proof) for PROOF.md.
Freely independent copies are modelled by diagonal matrices conjugated by independent Haar unitaries in M_d.
 A) peak x = 1_A/|A|^{1/p} at the root: ||Q^i x||_p should grow like 2^{i/p}, the smallest eigenvalue stay bounded.
 B) several nodes a, various x >= 0 in M_d (E_a = diagonal part in the a-th basis): smallest eigenvalue of
    Q^i P_1 x divided by ||x||_p should stay bounded, whatever x is.
"""
import numpy as np
rng=np.random.default_rng(1)
def haar(d,r):
    q,R=np.linalg.qr(rng.normal(size=(d,r))+1j*rng.normal(size=(d,r))); return q*(np.diag(R)/abs(np.diag(R)))
def nrm(e,p): return np.mean(abs(e)**p)**(1/p)
p=1.4
print("A) p =",p," 2^{1/p} = %.3f"%2**(1/p))
for d in (600,1200):
    for r in (1,8,60,d//4):
        eps=r/d; row=[]
        for i in (0,1,2,3):
            y=np.zeros((d,d),complex); c=0
            for K in range(2**i):
                w=2**(-K/p)*eps**(-1/p)
                for j in range(2**K):
                    v=haar(d,r); y+=w*(v@v.conj().T); c+=w*eps
            e=np.linalg.eigvalsh(y)-c
            row.append("i=%d: norm %.2f min %.2f"%(i,nrm(e,p),e[0]))
        print("d=%d |A|=%.4f  "%(d,eps)," | ".join(row),flush=True)
print("B)")
d=300; nodes=12
U=[haar(d,d) for _ in range(nodes)]
def test(x,name):
    e=np.linalg.eigvalsh(x); x=x/nrm(e,p); m=np.trace(x).real/d; out=[]
    F=[np.einsum('ij,ij->j',u.conj(),x@u).real for u in U]
    for i in (0,1,2):
        y=np.zeros((d,d),complex)
        for f in F:
            for K in range(2**i):
                for j in range(2**K):
                    V=haar(d,d); y+=2**(-K/p)*((V*(f-m))@V.conj().T)
        out.append("i=%d min %.2f"%(i,np.linalg.eigvalsh(y)[0]))
    print("%-34s"%name," | ".join(out),flush=True)
v=haar(d,1); test(v@v.conj().T,"rank one, generic")
v=U[0][:,:1]; test(v@v.conj().T,"rank one, in the first algebra")
S=sum(u[:,:d//nodes]@u[:,:d//nodes].conj().T for u in U); w,W=np.linalg.eigh(S)
for r in (3,30,150):
    test(W[:,:r]@W[:,:r].conj().T,"avoids one arc per node, rank %d"%r); test(W[:,-r:]@W[:,-r:].conj().T,"loves one arc per node, rank %d"%r)
g=haar(d,d); test((g*np.exp(6*rng.random(d)))@g.conj().T,"wide spectrum")

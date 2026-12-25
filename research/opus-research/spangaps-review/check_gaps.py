# Referee's own count of gaps of the span set of a Gaussian walk (exploration only).
# For the linearly interpolated path and an integer lag h, f_h is piecewise linear with
# nodes at the integers, so "h is a span" is decided exactly by the sign of f_h at nodes.
import numpy as np, sys
rng=np.random.default_rng(2026)
def spans(B):
    n=len(B)-1; s=np.zeros(n+1,bool); s[0]=True
    for h in range(1,n+1):
        d=B[h:]-B[:n+1-h]
        s[h]= d.min()<=0<=d.max()
    return s
for n,reps in ((1000,60),(3000,60),(9000,40),(27000,12)):
    tot=[];near=[];long=[];shell_hit=0;shell_all=0
    for _ in range(reps):
        B=np.concatenate([[0.],np.cumsum(rng.standard_normal(n))]).astype(np.float32)
        s=spans(B); H=np.flatnonzero(s)[-1]
        sb=s[:H+1]
        # maximal runs of non-span lags below H
        e=np.diff(np.concatenate([[1],sb.astype(int),[1]]))
        st=np.flatnonzero(e==-1); en=np.flatnonzero(e==1); ln=en-st
        tot.append(len(st)); near.append(np.sum(st>H-n//10)); long.append(np.sum(ln>=n/1000))
        m=8
        while 2*m<=n//10 and 2*m<H:      # shells H-2m < h <= H-m
            shell_all+=1; shell_hit+= (~s[H-2*m+1:H-m+1]).any(); m*=2
    print(f"N={n} reps={reps} gaps below H: mean {np.mean(tot):.1f} median {np.median(tot):.0f}; "
          f"within 0.1 of H {np.mean(near):.1f}; of length>=0.001 {np.mean(long):.2f}; "
          f"dyadic shells below H containing a gap {shell_hit}/{shell_all}={shell_hit/shell_all:.2f}",flush=True)

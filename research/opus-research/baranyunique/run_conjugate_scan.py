import numpy as np; np.seterr(all='ignore')
from conjugate_scan import scan
for v in ((6,3),(8,4),(16,8),(40,20),(10,2),(10,8),(30,3),(30,27)):
  for l,m in ((0,0),(1,1),(1,0),(0,1),(2,0),(0,2),(2,2)):
    F,par,fy,fr,left=scan(*v,l,m,N=4000,steps=2500)
    i=np.where(F>0)[0]; print(v,l,m,len(i),left,[(par[:,j].round(3),fy[j].round(3),fr[j].round(4)) for j in i[:2]],flush=True)

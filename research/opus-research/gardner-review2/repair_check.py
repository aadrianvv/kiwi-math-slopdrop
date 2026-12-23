from linN import *; from scipy.optimize import bisect
z=np.linspace(0,11.99,2000)
for th in(1,-1):
    A,B=Prof(12,0),Prof(12,th)
    print('Seg consistency: sigma=0 vs K0',[ '%.1e'%np.abs(u-v).max() for u,v in zip(Seg(12,th,0).r(z),A.r(z))],' sigma=1 vs K_th',['%.1e'%np.abs(u-v).max() for u,v in zip(Seg(12,th,1).r(z),B.r(z))])
    for s in(.25,.5,.75): r,r1,r2=Seg(12,th,s).r(z); print('  th',th,'sigma',s,'min(-a^2 r_zz)=%.3f'%(-144*r2).min(),'max |x| below the poles', '%.6f'%np.sqrt(r[:-20]**2+z[:-20]**2).max(),'<12')
if 'cross' in sys.argv:
  print('crossing theta*(a), N=30 and 38:')
  for n in(4,5):
      for a in(12,16,24,32):
          o=[]
          for N in(30,38):
              ref=full(n,Prof(1.0000001,0),4,N,a)[0]; o.append(bisect(lambda t:sgn(n,Prof(a,t),4,N,a,ref),-1,1,xtol=1e-5))
          print(' n',n,'a',a,'theta*=%.4f %.4f'%tuple(o),'theta* a^2 = %.1f'%(o[-1]*a*a),flush=True)
print('signs along the repaired path, n=4, a=16; modes 2,4,6 (segment sigma: 0=ellipsoid,1=K_theta)')
a=16; ref={m:full(4,Prof(1.0000001,0),m,26,a)[0] for m in(2,4,6)}
for th in(-1,1): print(' th',th,[(s,[sgn(4,Seg(a,th,s),m,26,a,ref[m]) for m in(2,4,6)]) for s in(0,.25,.5,.8,.9,1)],flush=True)

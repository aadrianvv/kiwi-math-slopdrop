from n3s import *
rng=np.random.default_rng(0)
for k in (2,3,4,5,40):
    V=np.array([[np.cos(t),np.sin(t)] for t in np.arange(k)*np.pi/k]); m,w,P,S,T=mom(V); print(2*k,"gon P",P,"det M",T/2,"Kd",(P+T/2)/3)
print("random max", max((lambda q:(q[2]+q[4]/2)/3)(mom(rng.normal(size=(rng.integers(3,9),2)))) for _ in range(5000)))

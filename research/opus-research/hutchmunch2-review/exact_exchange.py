"""Exact integer check of (3.1), k=1..4, W = balls about vertex 0, irregular graphs allowed.
J^t = N_t / q^t with q = 4*lcm(deg)."""
import numpy as np, networkx as nx
from math import lcm
def run(name,G,T):
    G=nx.convert_node_labels_to_integers(G);n=len(G);A=nx.to_numpy_array(G,weight=None).astype(int);pi=A.sum(1);L=lcm(*map(int,pi));q=4*L
    d=np.zeros((n,n),int)
    for x,l in nx.all_pairs_shortest_path_length(G):
        for y,v in l.items():d[x,y]=v
    st=(3*L*np.eye(n,dtype=int)+A*(L//pi)[:,None]).astype(object);M=np.eye(n,dtype=int).astype(object)
    e=np.argwhere(A>0);z,zz=e[:,0],e[:,1];eq=[];sl=0.
    for t in range(T):
        M1=M.dot(st)
        p=M*(L//pi)[None,:]                       # = L q^t p_t(y,z)
        dif=np.abs(p[:,z]-p[:,zz])*pi[:,None]
        for k in (1,2,3,4):
            u=(d**k).astype(object);ph=(dif*((d[:,z]+1)**(k-1)).astype(object)).sum(0);Phi=np.zeros(n,object)
            for i,v in zip(z,ph):Phi[i]+=v        # L q^t Phi
            inc=((M1*u).sum(1)-q*(M*u).sum(1))*pi  # q^{t+1} * increment
            for r in range(0,d[0].max()+1):
                W=d[0]<=r;Wp=d[W].min(0)<=t+1
                l=8*L*inc[W].sum();R=k*q*Phi[Wp].sum();assert l<=R,(name,t,k,r)
                if l==R:eq.append((t,k,r))
                elif R:sl=max(sl,float(l/R))
        M=M1
    print(name,'exact (3.1) holds, t<',T,' equality at (t,k,r)=',eq,' largest strict ratio %.6f'%sl,flush=True)
if __name__=='__main__':
    run('cube6',nx.hypercube_graph(6),10);run('Z40{1,2,5}',nx.circulant_graph(40,[1,2,5]),10)
    run('strip20',nx.power(nx.path_graph(20),2),12);run('grid7x5',nx.grid_2d_graph(7,5),12)
    run('seven',nx.Graph([(0,1),(0,2),(0,3),(0,5),(1,5),(1,6),(2,4),(3,4)]),25)

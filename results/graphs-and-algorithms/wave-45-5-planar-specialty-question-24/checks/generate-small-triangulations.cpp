#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <map>
#include <string>
#include <utility>
#include <vector>
using namespace std;

using Face=array<int,3>;
struct Map {
    int n;
    vector<Face> fs;
    vector<vector<int>> next,prev;
    vector<vector<int>> rot;
    vector<vector<int>> sector;
    Map(int nv,vector<Face> faces):n(nv),fs(move(faces)),
        next(n,vector<int>(n,-1)),prev(next),rot(n),sector(next) {
        for(int i=0;i<(int)fs.size();i++) {
            for(int j=0;j<3;j++) {
                int v=fs[i][j],a=fs[i][(j+1)%3],b=fs[i][(j+2)%3];
                assert(next[v][a]==-1&&prev[v][b]==-1);
                next[v][a]=b;prev[v][b]=a;sector[v][a]=i;
            }
        }
        for(int v=0;v<n;v++) {
            int a=0,d=0;
            while(a<n&&next[v][a]<0)++a;
            assert(a<n);
            for(int b:next[v])d+=b>=0;
            int b=a;do{rot[v].push_back(b);b=next[v][b];assert(b>=0);}while(b!=a);
            assert(rot[v].size()==d);
        }
    }
    string key() const {
        string best;
        for(int u=0;u<n;u++)for(int w:rot[u])for(int dir:{-1,1}) {
            const auto& R=(dir==1?next:prev);
            int id[12],which[12],par[12],end=1;
            fill(id,id+n,-1);id[u]=0;which[0]=u;par[0]=w;
            string s;
            for(int i=0;i<end;i++) {
               int x=which[i],root=par[i],y=root;
               do {
                   if(id[y]<0) {id[y]=end;which[end]=y;par[end]=x;++end;}
                   s.push_back(char('A'+id[y]));y=R[x][y];
               }while(y!=root);
               s.push_back('-');
            }
            if(best.empty()||s<best)best=s;
        }
        return best;
    }
    Map split(int v,int i,int j)const {
        auto newf=fs;int a=rot[v][i],b=rot[v][j];
        for(int k=i;k<j;k++){
            auto& f=newf[sector[v][rot[v][k]]];
            *find(f.begin(),f.end(),v)=n;
        }
        newf.push_back({v,a,n});newf.push_back({v,n,b});
        return Map(n+1,move(newf));
    }
    string graph6() const {
        string s(1,char(63+n));int x=0,k=0;
        for(int j=1;j<n;j++)for(int i=0;i<j;i++){
            x=2*x+(next[i][j]>=0);
            if(++k==6){s.push_back(char(63+x));x=k=0;}
        }
        if(k)s.push_back(char(63+(x<<(6-k))));return s;
    }
};
int main(){
    vector<Map> layer;
    layer.emplace_back(4,vector<Face>{{0,1,2},{0,3,1},{0,2,3},{1,3,2}});
    const int size[]={0,0,0,0,1,1,2,5,14,50,233,1249,7595};
    for(int n=5;n<=12;n++){
        map<string,Map> unique;
        for(const auto& g:layer)
            for(int v=0;v<g.n;v++)
                for(int i=0;i<(int)g.rot[v].size();i++)
                    for(int j=i+1;j<(int)g.rot[v].size();j++){
                        auto h=g.split(v,i,j);
                        auto s=h.key();
                        unique.try_emplace(move(s),move(h));
                    }
        assert(unique.size()==size[n]);
        cerr<<n<<": "<<unique.size()<<" triangulations\n";
        layer.clear();
        for(auto& [key,H]:unique){cout<<H.graph6()<<"\n";layer.push_back(move(H));}
    }
}

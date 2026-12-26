// vf.cpp - verificador de verif-b para certificados del juego f(k,7)<=t. No usa codigo de busca-b.
// Diferencias de estructura: (1) respuestas ilegales via las uniones W(S) de las 2-transversales
// de cada S de <=6 aristas (E ilegal <=> E no corta algun W(S)); (2) forma canonica sin truncar:
// maximo lexicografico, sobre ordenes de aristas, del refinamiento de celdas de puntos;
// (3) cada respuesta legal debe ser isomorfa a un nodo de indice ESTRICTAMENTE menor.
// uso: vf cert k t [lo hi]
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <string>
#include <algorithm>
#include <unordered_map>
#include <unordered_set>
using namespace std; typedef uint64_t u64; typedef __uint128_t u128;
struct Node{ vector<u64> E; u64 T; };
static void die(const char*m,long i){ printf("FALLO nodo %ld: %s\n",i,m); exit(1); }

// ---- forma canonica ----
struct St{ u64 used; vector<u64> cells; };
static string canon(const vector<u64>&E){
  int m=E.size(); u64 U=0; for(u64 e:E)U|=e;
  string code; code.push_back((char)m); code.push_back((char)__builtin_popcountll(U));
  vector<St> cur={{0,{U}}}, nxt; string best,sig;
  for(int lev=0;lev<m;lev++){
    nxt.clear(); best.clear(); bool any=false; unordered_set<string> seen;
    for(const St&s:cur) for(int i=0;i<m;i++){ if(s.used>>i&1) continue;
      sig.clear(); for(u64 c:s.cells) sig.push_back((char)__builtin_popcountll(c&E[i]));
      if(any && sig<best) continue;
      if(!any || sig>best){ best=sig; any=true; nxt.clear(); seen.clear(); }
      St t; t.used=s.used|(1ULL<<i); t.cells.reserve(s.cells.size()*2);
      for(u64 c:s.cells){ if(c&E[i]) t.cells.push_back(c&E[i]); if(c&~E[i]) t.cells.push_back(c&~E[i]); }
      string key((const char*)&t.used,8); key.append((const char*)t.cells.data(),t.cells.size()*8);
      if(seen.insert(key).second) nxt.push_back(move(t));
    }
    code+=best; code.push_back('|'); cur.swap(nxt);
  }
  return code;
}
// ---- conjuntos W(S) minimales ----
struct WS{
  const vector<u64>*E; vector<u64> pairs; vector<vector<u64>> alive; vector<u64> mins; bool selfbad;
  void add(u64 w){ for(u64 x:mins) if((x&w)==x) return; size_t q=0; for(u64 x:mins) if((x&w)!=w) mins[q++]=x; mins.resize(q); mins.push_back(w); }
  void rec(int start,int depth){
    for(int i=start;i<(int)E->size() && !selfbad;i++){
      u64 e=(*E)[i]; vector<u64>&a=alive[depth+1]; a.clear(); u64 w=0; bool common=false;
      for(u64 p:alive[depth]) if(p&e){ a.push_back(p); w|=p; if(!(p&(p-1))) common=true; }
      if(a.empty()){ selfbad=true; return; }
      if(!common) add(w);
      if(depth+1<6) rec(i+1,depth+1);
    }
  }
  void run(const vector<u64>&F){
    E=&F; mins.clear(); selfbad=false; u64 U=0; for(u64 e:F)U|=e;
    pairs.clear(); for(u64 x=U;x;x&=x-1){ u64 p=x&-x; pairs.push_back(p); for(u64 y=x&(x-1);y;y&=y-1) pairs.push_back(p|(y&-y)); }
    alive.assign(8,{}); alive[0]=pairs; rec(0,0);
  }
};
int main(int argc,char**argv){
  if(argc<4) return 2;
  FILE*f=fopen(argv[1],"r"); if(!f) die("no abre",-1);
  int k=atoi(argv[2]),t=atoi(argv[3]);
  vector<Node> N; while(true){ char c; int n,m; int r=fscanf(f," %c %d %d",&c,&n,&m); if(r==EOF) break; if(r!=3||c!='N'||m<1||m>60) die("formato",N.size());
    Node nd; nd.E.resize(m); for(auto&e:nd.E){ unsigned long long x; if(fscanf(f,"%llu",&x)!=1) die("formato",N.size()); e=x; }
    unsigned long long T; if(fscanf(f,"%llu",&T)!=1) die("formato",N.size()); nd.T=T; N.push_back(nd); }
  long lo=argc>4?atol(argv[4]):0, hi=argc>5?atol(argv[5]):(long)N.size(); if(hi>(long)N.size()) hi=N.size();
  unordered_map<string,long> idx; idx.reserve(N.size()*2); long root=-1; int mmax=0;
  for(long i=0;i<(long)N.size();i++){
    const Node&nd=N[i]; u64 U=0; int m=nd.E.size(); mmax=max(mmax,m);
    for(u64 e:nd.E){ if(__builtin_popcountll(e)!=k) die("arista no k-uniforme",i); if(!(e&nd.T)) die("T no toca una arista",i); U|=e; }
    for(int a=0;a<m;a++) for(int b=0;b<a;b++) if(nd.E[a]==nd.E[b]) die("arista repetida",i);
    if(__builtin_popcountll(nd.T)>t) die("|T|>t",i);
    if(U>>(63-k)) die("puntos fuera de rango",i);
    idx.emplace(canon(nd.E),i); if(m==1 && root<0) root=i;
  }
  if(root<0) die("falta la raiz (nodo de una arista)",-1);
  printf("leidos %zu nodos, raiz en %ld, m max %d, formas canonicas distintas %zu\n",N.size(),root,mmax,idx.size()); fflush(stdout);
  WS ws; long replies=0,illegal=0,covered=0,done=0;
  for(long i=lo;i<hi;i++){
    const Node&nd=N[i]; u64 U=0; for(u64 e:nd.E)U|=e; int top=64-__builtin_clzll(U); int m=nd.E.size();
    ws.run(nd.E); done++;
    // clases de puntos gemelos fuera de T
    vector<u64> sig; vector<vector<int>> cl;
    for(u64 x=U&~nd.T;x;x&=x-1){ int p=__builtin_ctzll(x); u64 s=0; for(int j=0;j<m;j++) s|=((nd.E[j]>>p)&1ULL)<<j;
      size_t q=0; while(q<sig.size()&&sig[q]!=s) q++; if(q==sig.size()){ sig.push_back(s); cl.push_back({}); } cl[q].push_back(p); }
    vector<u64> G=nd.E; G.push_back(0);
    // recorrido recursivo por numero de puntos tomados en cada clase
    auto rec=[&](auto&&self,size_t c,u64 A,int left)->void{
      if(c==cl.size()){
        u64 E=A; for(int j=0;j<left;j++) E|=1ULL<<(top+j);
        if(__builtin_popcountll(E)!=k || (E&nd.T)) die("respuesta mal formada",i);
        replies++;
        bool bad=ws.selfbad; if(!bad) for(u64 w:ws.mins) if(!(E&w)){ bad=true; break; }
        if(bad){ illegal++; return; }
        G.back()=E; auto it=idx.find(canon(G)); if(it==idx.end()||it->second>=i) die("respuesta legal sin nodo anterior",i);
        covered++; return; }
      u64 B=A; self(self,c+1,B,left);
      for(size_t h=0;h<cl[c].size() && (int)h<left;h++){ B|=1ULL<<cl[c][h]; self(self,c+1,B,left-(int)h-1); }
    };
    rec(rec,0,0,k);
  }
  printf("VERIFICADO [%ld,%ld) de %zu: comprobados=%ld respuestas=%ld ilegales=%ld cubiertas=%ld%s\n",lo,hi,N.size(),done,replies,illegal,covered,(lo==0&&hi==(long)N.size())?" => certificado COMPLETO":"");
}

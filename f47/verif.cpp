// verif.cpp - verificador independiente (no comparte codigo con juego*.cpp).
// Uso: verif certificado k t. Lineas "N n m aristas... T". Comprueba, para cada nodo i:
//  (1) aristas de k puntos, |T|<=t; (2) para TODA traza A de V\T con |A|<=k, E=A+puntos nuevos:
//      F+E tiene <=7 aristas sin transversal de 2 puntos, o F+E es isomorfa a un nodo anterior j<i.
//  (3) el nodo de una sola arista esta en la lista. => ninguna familia k-uniforme con P7 tiene tau>t.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <string>
#include <unordered_set>
#include <vector>
using namespace std; typedef uint64_t u64;
static void die(const char*m,long i){ fprintf(stderr,"FALLO nodo %ld: %s\n",i,m); exit(1); }
// forma canonica: minimo, sobre los ordenes de aristas compatibles con un invariante, de la lista ordenada de columnas
static string canonica(const vector<u64>&E){
  int m=E.size(); vector<u64> pts; u64 U=0; for(u64 e:E)U|=e;
  vector<vector<u64>> inv(m);
  for(int i=0;i<m;i++){ vector<u64> v; for(int j=0;j<m;j++) v.push_back(__builtin_popcountll(E[i]&E[j])); sort(v.begin(),v.end()); inv[i]=v; }
  // refinamiento
  vector<int> col(m,0);
  auto rank=[&](vector<vector<u64>>&s){ vector<vector<u64>> u=s; sort(u.begin(),u.end()); u.erase(unique(u.begin(),u.end()),u.end()); vector<int> c(m); for(int i=0;i<m;i++) c[i]=lower_bound(u.begin(),u.end(),s[i])-u.begin(); return c; };
  col=rank(inv);
  while(true){ vector<vector<u64>> s(m); for(int i=0;i<m;i++){ vector<u64> v; for(int j=0;j<m;j++) v.push_back((u64)col[j]*100+__builtin_popcountll(E[i]&E[j])); sort(v.begin(),v.end()); for(u64 x=E[i];x;x&=x-1){int p=__builtin_ctzll(x); vector<u64> w; for(int j=0;j<m;j++) if(E[j]>>p&1) w.push_back(col[j]); sort(w.begin(),w.end()); u64 h=1; for(u64 y:w) h=h*1000003+y+1; v.push_back(1000000+(h>>8));} sort(v.begin()+m,v.end()); v.insert(v.begin(),col[i]); s[i]=v; }
    vector<int> c=rank(s); int a=*max_element(col.begin(),col.end()), b=*max_element(c.begin(),c.end()); col=c; if(a==b) break; }
  vector<int> ord(m); for(int i=0;i<m;i++) ord[i]=i; stable_sort(ord.begin(),ord.end(),[&](int a,int b){return col[a]<col[b];});
  vector<pair<int,int>> blk; for(int i=0;i<m;){int j=i; while(j<m&&col[ord[j]]==col[ord[i]]) j++; blk.push_back({i,j}); i=j;}
  vector<int> P; for(u64 x=U;x;x&=x-1) P.push_back(__builtin_ctzll(x));
  vector<u64> best,cur(P.size()); long cnt=0;
  for(auto&[a,b]:blk) sort(ord.begin()+a,ord.begin()+b);
  while(true){
    for(size_t p=0;p<P.size();p++){ u64 c=0; for(int i=0;i<m;i++) c|=((E[ord[i]]>>P[p])&1)<<i; cur[p]=c; }
    sort(cur.begin(),cur.end()); if(best.empty()||cur<best) best=cur;
    if(++cnt>50000) break; // truncar es seguro: solo puede producir "no encontrado", nunca un falso isomorfismo
    int q=blk.size()-1; for(;q>=0;q--) if(next_permutation(ord.begin()+blk[q].first,ord.begin()+blk[q].second)) break; if(q<0) break; }
  string s(1,(char)m); s.append((const char*)best.data(),best.size()*8); return s;
}
// Busqueda de sub mala: si el elegido G tiene una 2-transversal p, toda sub mala que contenga G
// incluye alguna arista de F disjunta de p; se ramifica sobre ellas (distinto del golpeo de juego*.cpp).
static bool dfs(const vector<u64>&F,const vector<u64>&pr,u64*G,int ng,u64 excl){
  u64 best=0; int bc=99;
  for(u64 p:pr){ bool t=true; for(int i=0;i<ng;i++) if(!(G[i]&p)){t=false;break;} if(!t) continue;
    u64 av=0; for(size_t j=0;j<F.size();j++) if(!(F[j]&p)) av|=1ULL<<j; av&=~excl; int c=__builtin_popcountll(av); if(c<bc){bc=c;best=av; if(!c) return false;} }
  if(bc==99) return true;            // ningun par cubre G: sub mala
  if(ng>=7) return false;
  for(u64 a=best;a;a&=a-1){ int j=__builtin_ctzll(a); G[ng]=F[j]; if(dfs(F,pr,G,ng+1,excl)) return true; excl|=1ULL<<j; }
  return false; }
static bool mala(const vector<u64>&F,u64 E){
  u64 U=E; for(u64 e:F)U|=e; vector<u64> pr; for(u64 x=U;x;x&=x-1) for(u64 y=x;y;y&=y-1) pr.push_back((x&-x)|(y&-y));
  u64 G[8]; G[0]=E; return dfs(F,pr,G,1,0); }
int main(int argc,char**argv){
  FILE*f=fopen(argv[1],"r"); int k=atoi(argv[2]),t=atoi(argv[3]); size_t N=0; size_t lo=argc>4?atol(argv[4]):0, hi=argc>5?atol(argv[5]):SIZE_MAX; size_t comprobados=0;
  unordered_set<string> done; bool base=false; long replies=0, bad=0;
  for(size_t i=0;;i++){ char c; int n,m; int rr=fscanf(f," %c %d %d",&c,&n,&m); if(rr==EOF) break; if(rr!=3||c!='N') die("formato",i); N++; vector<u64> F(m); u64 U=0; for(auto&e:F){ unsigned long long x; if(fscanf(f,"%llu",&x)!=1) die("formato",i); e=x; if(__builtin_popcountll(e)!=k) die("arista",i); U|=e; }
    for(int a=0;a<m;a++) for(int b=0;b<a;b++) if(F[a]==F[b]) die("arista repetida",i);
    unsigned long long T; if(fscanf(f,"%llu",&T)!=1) die("formato",i); if(__builtin_popcountll(T)>t) die("|T|>t",i);
    if(n+k>64) die("demasiados puntos",i);
    for(u64 e:F) if(!(e&T)) die("T no toca una arista",i);
    if(i<lo||i>=hi){ done.insert(canonica(F)); if(m==1) base=true; continue; }
    comprobados++;
    u64 V=U&~T; vector<int> P; for(u64 x=V;x;x&=x-1) P.push_back(__builtin_ctzll(x));
    u64 top=0; while(top<64 && (U>>top)) top++;
    // trazas A, modulo puntos gemelos (misma incidencia y ambos fuera de T): basta tomar prefijos de cada clase
    vector<vector<int>> cl; vector<u64> sig; for(int p:P){ u64 s=0; for(int j=0;j<m;j++) s|=((F[j]>>p)&1)<<j; size_t q=0; while(q<sig.size()&&sig[q]!=s) q++; if(q==sig.size()){sig.push_back(s); cl.push_back({});} cl[q].push_back(p); }
    vector<u64> As={0}; for(auto&c:cl){ size_t z=As.size(); for(size_t j=0;j<z;j++){ u64 A=As[j]; for(int p:c){ if(__builtin_popcountll(A)>=k) break; A|=1ULL<<p; As.push_back(A);} } }
    for(u64 A:As){ u64 E=A; int nb=k-__builtin_popcountll(A); for(int j=0;j<nb;j++) E|=1ULL<<(top+j); if(E&T) die("respuesta toca T",i);
      replies++; if(mala(F,E)){bad++;continue;} vector<u64> G=F; G.push_back(E); if(!done.count(canonica(G))) die("respuesta sin cubrir",i); }
    done.insert(canonica(F)); if(m==1) base=true;
  }
  if(!base&&lo==0) die("falta la raiz",-1);
  printf("VERIFICADO tramo [%zu,%zu): k=%d t=%d nodos_totales=%zu comprobados=%zu respuestas=%ld malas=%ld%s\n",lo,hi<N?hi:N,k,t,N,comprobados,replies,bad,(lo==0&&hi>=N)?" => certificado completo":"");
}

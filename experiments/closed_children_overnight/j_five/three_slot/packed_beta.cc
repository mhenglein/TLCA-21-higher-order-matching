// Generic Krivine machine on variables, abstractions and applications.
// The two substitutions y and spare are fixed. The rigid ground ends are b and pin.
// This program never sees a decoded block, schedule, label, selector, or hit source.
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <algorithm>
#include <string>
#include <vector>
#include <cassert>
using I=uint32_t;
struct Node { I op, a, b, keep; };
struct Clos { I t,e; };
struct Frame { I id; Clos arg; I up; };
static_assert(sizeof(Node)==16 && sizeof(Frame)==16);
constexpr I cap=2'000'000;
static Frame env[cap];
static I mapenv[cap],top;
static I collect(I cur,std::vector<Clos> &stack){
    std::fill_n(mapenv,top,0);
    mapenv[cur]=1;
    for(auto x:stack) mapenv[x.e]=1;
    for(I i=top-1;i>0;--i) if(mapenv[i]){
        mapenv[env[i].up]=1;
        mapenv[env[i].arg.e]=1;
    }
    I next=1;
    mapenv[0]=0;
    for(I i=1;i<top;++i)if(mapenv[i]){
        Frame q=env[i];
        q.up=mapenv[q.up];
        q.arg.e=mapenv[q.arg.e];
        env[next]=q;
        mapenv[i]=next++;
    }
    top=next;
    assert(top<cap-4096);
    for(auto &x:stack)x.e=mapenv[x.e];
    return mapenv[cur];
}
static I get(){
    I result;
    if(fread(&result,4,1,stdin)!=1) abort();
    return result;
}
static I load(std::vector<Node>&prog){
    I count=get(),base=prog.size();
    assert(count>0 && count<8'000'000);
    prog.resize(base+count);
    if(fread(&prog[base],sizeof(Node),count,stdin)!=count)abort();
    for(I i=base;i<base+count;i++){
        Node &x=prog[i];
        if(x.op==1 || x.op==2){x.b+=base;assert(x.b<i);}
        if(x.op==2){x.a+=base;assert(x.a<i);}
    }
    return base+count-1;
}
static bool run(const std::vector<Node>&code,I start,I y,I spare,I u){
    std::vector<Clos> stack;
    top=1;
    bool seen=false;
    I t=start,e=0,live=0;
    uint64_t step=0;
    bool outcome=false;
    for(;;){
        if(++step>5'000'000'000ULL)abort();
        const auto &n=code[t];
        if(n.op==2){
            I captured=e;
            // Keep the entire environment, or drop an irrelevant prefix for a
            // subterm with no free variables or one free source variable.
            if(n.keep==0)captured=0;
            else if(n.keep!=UINT32_MAX){
                while(captured && env[captured].id!=n.keep)captured=env[captured].up;
                assert(captured);
            }
            stack.push_back({n.b,captured});
            t=n.a;
        }else if(n.op==1){
            if(top==cap){ e=collect(e,stack);live=std::max(live,top); }
            assert(!stack.empty());
            env[top]={n.a,stack.back(),e};
            stack.pop_back();
            e=top++;t=n.b;
        }else if(n.op==0 && n.a==y){
            t=u;e=0;
        }else if(n.op==4){
            if(seen)break;
            assert(stack.size()==1);
            seen=true;
            auto x=stack.back();
            stack.back()={0,0};
            t=x.t;e=x.e;
        }else if(n.op==3 || (n.op==0 && n.a==spare) || n.op==5){
            assert(stack.empty());
            outcome=seen && n.op==5;
            break;
        }else{
            assert(n.op==0);
            I q=e;
            while(q && env[q].id!=n.a)q=env[q].up;
            assert(q);
            t=env[q].arg.t;e=env[q].arg.e;
        }
    }
    printf(" result %d steps %llu max live at collection %u\n",outcome,(unsigned long long)step,live);
    fflush(stdout);
    return outcome;
}
int main(){
    std::vector<Node> code;
    code.push_back({5,0,0,0});
    I y=get(),spare=get();
    I start=load(code);
    printf("lambda body instructions %u\n",start);
    int total=0;
    while(I n=get()){
        I expected=get();
        std::string name(n,'?');
        if(fread(&name[0],1,n,stdin)!=n)abort();
        code.resize(start+1);
        I u=load(code);
        printf("%s",name.c_str());fflush(stdout);
        bool result=run(code,start,y,spare,u);
        if(result!=expected)return 1;
        ++total;
    }
    printf("checked %d\n",total);
    return 0;
}

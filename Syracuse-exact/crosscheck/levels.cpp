// Independent enclosure of the unit-Haar Syracuse density moment E[r_m^(8/5)].
// Compile with g++ -O3 -std=c++17 levels.cpp -o bounds.exe
#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
using u64 = uint64_t;
using u128 = __uint128_t;
constexpr u64 D = 1ULL << 36;
struct I { u64 lo,hi; };
std::string digits(u128 n) {
    if (!n) return "0";
    std::string s;
    while(n){s+=char('0'+n%10);n/=10;}
    return std::string(s.rbegin(),s.rend());
}
// Store units 1,2,4,5,... in increasing order.
u64 idx(u64 u){return u-u/3-1;}
void enclose(int m,const std::vector<I>& a){
    u128 lower=0,upper=0,slo=0,shi=0;
    u64 gap=0,mx=0;
    for (auto it:a){
        u64 l=it.lo,h=it.hi;
        assert(l<=h && h<(1ULL<<55));
        gap=std::max(gap,h-l); mx=std::max(mx,h);slo+=l;shi+=h;
        // Any k in [1,32767] gives valid bounds. pow only selects a test point.
        u128 k=std::clamp<long>(std::lround(4096*std::pow(double(l)/D,0.2)),1,32767);
        u128 k2=k*k,k3=k2*k,k4=k2*k2;
        // v=k/4096. Tangent bound 5*x^(8/5) >= 8*x*v^3-3*v^8.
        // The opposite bound 5*x^(8/5) <= 2*x*v^3+3*x^2/v^2 follows by AM-GM.
        u128 left=(8*k3*l)<<24, sub=3*k4*k4;
        lower+=left>sub ? (left-sub)>>52 : 0;
        u128 high=((2*k3*h)>>28)+1+((3*u128(h)*h/k2)>>4)+1;
        assert(high<(u128(1)<<100));
        upper+=high;
    }
    assert(slo<=u128(a.size())*D && shi>=u128(a.size())*D);
    u128 den=(5*u128(a.size()))<<44;
    std::cout<<m<<" "<<digits(lower)<<" "<<digits(upper)<<" "<<digits(den)
             <<" max_gap_units="<<gap<<" max_r="<<double(mx)/D<<std::endl;
}
int main(){
    // At level one, probabilities are 1/3 and 2/3 on two equiprobable units.
    std::vector<I> old={{2*D/3,(2*D+2)/3},{4*D/3,(4*D+2)/3}};
    u64 mod=3,cap=2*D;
    for(int m=2;m<=17;m++){
        mod*=3; cap*=3; // sup r_m <= 3 sup r_(m-1)
        u64 n=2*mod/3;
        std::vector<I> a(n);
        // For w=2u mod 3^m, 2*r_m(u) = r_m(w) + 3*r_(m-1)((w-1)/3)
        // where the last term vanishes unless w=1 mod 3 and (w-1)/3 is a unit.
        // 2 generates the units mod 3^m. Propagate from [0,cap/D] around
        // full circuits for at least 100 updates, then save the next circuit.
        u64 w=1,L=0,H=cap;
        const u64 warm=((100+n-1)/n)*n;
        for (u64 t=0;t<warm+n;t++){
            u64 u=(w+(w%2)*mod)/2;
            I src={0,0};
            if(w%3==1 && (w/3)%3) src=old[idx(w/3)];
            assert(src.hi<=cap/3 && H<=cap && L<=H);
            L=(L+3*src.lo)/2;
            H=(H+3*src.hi+1)/2;
            if(t>=warm)a[idx(u)]={L,H};
            w=u;
            assert((w==1)==((t+1)%n==0));
        }
        enclose(m,a);
        old.swap(a);
    }
}


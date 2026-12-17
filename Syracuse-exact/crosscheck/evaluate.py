"""Pipe bounds.exe into python evaluate.py. Requires only the Python standard library."""
from fractions import Fraction as F
import sys

def log_bounds(a):
    z = F(a - 1, a + 1)
    # ln(a) = 2 atanh(z). Bound the unsummed terms by a geometric series.
    s = sum(2 * z**j / j for j in range(1, 81, 2))
    return s, s + 2 * z**81 / (81 * (1-z*z))

def root_bounds(a, k, scale=10**22):
    # Enclose a**(1/k) by exact integer comparisons.
    a = F(a)
    l, h = 0, scale
    target = a.numerator * scale**k
    while h**k * a.denominator <= target:
        h *= 2
    while h - l > 1:
        mid = (h + l)//2
        if mid**k * a.denominator <= target:
            l = mid
        else:
            h = mid
    return F(l,scale), F(h,scale)

l2,h2 = log_bounds(2)
l3,h3 = log_bounds(3)
mulo,muhi = l3-F(4,3)*h2, h3-F(4,3)*l2
al,ah = root_bounds(2**8,5)
bl,bh = root_bounds(3**3,5)
tl = (1-(1+bh)/al)/(ah-2)
th = (1-(1+bl)/ah)/(al-2)
assert 0 < mulo < muhi and 0 < tl < th

def coefficient(moment, t, mu, endpoint):
    return F(4,3)/mu * root_bounds(3*(t*moment)**5,4)[endpoint]

def emit(lo, hi):
    n = 10**9
    def fixed(j):
        return f"{j//n}.{j%n:09d}"
    print(f"[{fixed((lo*n)//1)}, {fixed(-((-hi*n)//1))}]")

def check_level_two(low, high):
    # Direct probabilities from Z=(1+3Z')/2^e modulo 9.
    # e has period six here. Evaluate the geometric series exactly.
    prob = {i:F(0) for i in (1,2,4,5,7,8)}
    for e in range(1,7):
        for z, weight in ((1,F(1,3)),(2,F(2,3))):
            prob[((1+3*z)*pow(2,-e,9))%9] += weight*F(2**(6-e),63)
    assert sum(prob.values()) == 1
    intervals = [root_bounds((6*v)**8,5) for v in prob.values()]
    assert low <= sum(x for x,_ in intervals)/6
    assert sum(y for _,y in intervals)/6 <= high
    print("Direct level-2 probability check passed.")

for row in sys.stdin:
    if not row.strip(): continue
    m,L,H,d=map(int,row.split()[:4])
    assert 0 < L <= H
    low,high = F(L,d), F(H,d)
    a,b = coefficient(low,tl,muhi,0),coefficient(high,th,mulo,1)
    if m == 2:
        check_level_two(low,high)
    if m == 16:
        assert a > F("0.35730") and b < F("0.35731")
    if m == 17:
        assert a > F("0.36506") and b < F("0.36507")
    print("level",m,"moment",end=" ")
    emit(low, high)
    print("unit-Haar lower-bound expression",end=" ")
    emit(a, b)
    print("full-Haar lower-bound expression",end=" ")
    emit(a*F(3,2), b*F(3,2))

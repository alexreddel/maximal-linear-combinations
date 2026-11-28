"""Generate the theorems `line_x`, `line_y`, ... in MaximalLinearCombinations/Cubic/CharTwo.lean.

Usage: python3 gen_f2_lean.py > lines.lean

The output is the block of `line_*` theorems in that file; the rest of the file is written by hand.
Requires sympy.  Lean checks every identity in the generated proofs.
"""
from sympy import *
x,y,z,al = symbols('x y z TT')
A = symbols('A0 A1 A2 A3')
F = [x**2*y + x**2*z + y**2*z, x**3 + y*z**2, x*y**2 + y**3 + x*y*z + x*z**2, x**2*y + x*y**2 + x*z**2 + z**3]
Fa = sum(ai*Fi for ai,Fi in zip(A,F))

def lean(e, amap):
    e = expand(e)
    if e == 0: return "0"
    s = str(e).replace('**','^')
    for i in range(4):
        s = s.replace('A%d'%i, amap[i])
    s = s.replace('TT','α')
    return s
AE = ['algebraMap k E (a %d)'%i for i in range(4)]
Ak = ['a %d'%i for i in range(4)]
lines = [('x',(0,1,al),'![0, 1, α]'),('y',(1,0,al),'![1, 0, α]'),('z',(1,al,0),'![1, α, 0]'),('xy',(1,1,al),'![1, 1, α]'),('xz',(1,al,1),'![1, α, 1]'),('yz',(al,1,1),'![α, 1, 1]'),('xyz',(1,1+al,al),'![1, 1 + α, α]')]
out=[]
for name,par,ptstr in lines:
    e = expand(Fa.subs({x:par[0],y:par[1],z:par[2]}, simultaneous=True))
    P = Poly(e, al)
    cs = [expand(P.coeff_monomial(al**j)) for j in range(4)]
    red=[sum((int(Poly(c,*A).coeff_monomial(Ai))%2)*Ai for Ai in A) for c in cs]
    nf = sum(red[j]*al**j for j in range(4))
    e_cert = expand((nf - e)/2)
    M = Matrix([[int(Poly(red[j],*A).coeff_monomial(Ai)) for Ai in A] for j in range(4)])
    Minv = M.inv_mod(2)
    redE = ["(" + lean(r, AE) + ")" for r in red]
    redk = [lean(r, Ak) for r in red]
    s  = f"theorem line_{name} (a : Fin 4 → k) (h : aeval (![{ptstr[2:-1]}] : Fin 3 → E) (member a) = 0) :\n    a = 0 := by\n"
    s += f"  have h' : {redE[0]} +\n      {redE[1]} * α +\n      {redE[2]} * α ^ 2 +\n      {redE[3]} * α ^ 3 = 0 := by\n"
    s += f"    simp [member, F₀, F₁, F₂, F₃] at h\n"
    s += f"    linear_combination h +\n      ({lean(e_cert, AE)}) * h2E\n"
    s += f"  obtain ⟨c0, c1, c2, c3⟩ := coeffs_zero hα (c₀ := {redk[0]}) (c₁ := {redk[1]})\n    (c₂ := {redk[2]}) (c₃ := {redk[3]}) (by simpa only [map_add] using h')\n"
    for i in range(4):
        comb = sum(int(Minv[i,j])*red[j] for j in range(4))
        ek = expand((A[i]-comb)/2)
        terms = " + ".join(f"c{j}" for j in range(4) if int(Minv[i,j])==1)
        if ek != 0: terms += f" + ({lean(ek, Ak)}) * h2k"
        s += f"  have e{i} : a {i} = 0 := by linear_combination {terms}\n"
    s += "  funext i\n  fin_cases i <;> simp [e0, e1, e2, e3]\n"
    out.append(s)
print("\n".join(out))

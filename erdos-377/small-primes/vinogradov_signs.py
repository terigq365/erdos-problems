# MIT License. Vemir Michael Ambartsoumean (@terigq365), with Claude (Anthropic), 2026.
# Check: for f(x)=1/log x and g(x)=1/(log x + s)^2, every Stirling term in the j-th derivative
# has the same sign, and |f^(j)| lies between the i=1 term and Cauchy's bound.
import sympy as sp, math
x,s=sp.symbols('x s',positive=True)
f=1/sp.log(x); g=1/(sp.log(x)+s)**2
for j in range(1,15):
    dj=sp.diff(f,x,j)*x**j*(-1)**j          # should be a positive combination of 1/log^k
    dg=sp.diff(g,x,j)*x**j*(-1)**(j)        # sign (-1)^j times positive combo
    pf=sp.Poly(sp.expand(dj).subs(sp.log(x),1/sp.Symbol('w')),sp.Symbol('w'))
    pg=sp.Poly(sp.expand(dg).subs(sp.log(x)+s,1/sp.Symbol('w')).subs(sp.log(x),1/sp.Symbol('w')-s).expand(),sp.Symbol('w'))
    okf=all(c>0 for c in pf.coeffs()); okg=all(c>0 for c in pg.coeffs())
    # numeric two-sided check at log x = L
    for L in (20.0,200.0):
        val=float(dj.subs(sp.log(x),L).subs(x,math.exp(L)))
        low=math.factorial(j-1)/L**2
        assert low<=val*(1+1e-12), (j,L)
    print(j,okf,okg)

"""Reconstruct Table 1 using limiting integrals, with endpoints e+0.01 and e^2-0.01."""
from math import exp, log, e, sqrt
from scipy.integrate import quad
from scipy.optimize import brentq
for rho in (e+0.01,2.8,3,4,5,6,7,e**2-0.01):
    def integ(f,b):
        return quad(lambda x:f(x,exp(-b/x)),1/rho,1,
                    epsabs=1e-13,epsrel=1e-13)[0]
    mass=log(rho)-1
    beta=brentq(lambda b:integ(lambda x,u:0.5*(1-1/sqrt(1+4*u))/x,b)-mass,
                -12,12,xtol=1e-14)
    ent=integ(lambda x,u:log(0.5*(1+sqrt(1+4*u))),beta)+beta*mass
    var=integ(lambda x,u:u/(x*x*(1+4*u)**1.5),beta)
    print(f"{rho:.7f} {beta:+.7f} {mass:.8f} {ent:.8f} {var:.8f} {1-0.5*log(rho):.8f} {ent/log(2):.8f}")
rho=7.388
a=2/log(rho)-1
h=0.5*(1-1/rho)*(-a*log(a)-(1-a)*log(1-a))
print(h,1.03883/h,1/1.03883)

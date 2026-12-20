"""PC-3473, n=1. Coefficients and residues from the boundary transfer problem.

Requires Python 3 and SymPy. No files, network, random points, inequality
solvers or assumptions about nonzero spin are needed. The reference for
the transfer convention is Lucietti and Tomlinson, arXiv:2008.12761v2,
sections 3.3-3.4. See physical-bridge.md for the scope of this check.
"""
from sympy import Matrix, diag, expand, eye, symbols, __version__

a, b, u, v, p, q, d, r = symbols("a b u v p q d r")
l0, l1, t0, t1 = symbols("l0 l1 t0 t1")
h = 1 - u*a - v*b
H = h + d
S = diag(-1, 1, -1)
# Each row of a frame expresses an adapted generator in the standard frame.
L = eye(3)
J = Matrix([[0, 1, 0], [0, 0, 1], [1, u, v]])
V = Matrix([[1, 0, 0], [0, 1, 0], [0, 1, 1]])
W = Matrix([[1, 0, 0], [0, 0, 1], [0, 1, 0]])
passed = 0


def check(name, lhs, rhs):
    global passed
    diff = lhs - rhs
    terms = list(diff) if isinstance(diff, Matrix) else [diff]
    for term in terms:
        if expand(term) != 0:
            raise ArithmeticError(f"FAILED {name}: {expand(term)}")
    print("OK", name)
    passed += 1


def endpoint(frame, phi0, phi1, tau):
    B = Matrix([[-1, 0, phi0], [0, -1, phi1], [0, 0, tau]])
    return frame.inv()*B*frame


def boundary(lx, ly, tx, ty):
    # Poles r_j = 0,h,H. At each corner, the left and right X matrices
    # have the same determinant r-r_j. Use adjugates throughout.
    corners = [
        (endpoint(L, lx, ly, r), endpoint(J, 0, 0, r), r),
        (endpoint(J, a, b, r-h), endpoint(V, 0, 0, r-h), r-h),
        (endpoint(V, p, q, r-H), endpoint(W, tx, ty, r-H), r-H),
    ]
    first, back = [], []
    for i, (x, y, tau) in enumerate(corners, 1):
        check(f"corner {i} left determinant", x.det(), tau)
        check(f"corner {i} right determinant", y.det(), tau)
        first.append(x.adjugate() * y)
        back.append(y.adjugate() * x)
    A1, A2, A3 = first
    B1, B2, B3 = back
    # Polynomial matrices Y_A. The common denominator is r(r-h)(r-H).
    YL = -S*(A1*A2*A3).T
    YD = -V*B2*B1*S*A3.T*V.T
    YR = -W*B3*B2*B1*S*W.T
    return YL, YD, YR


def coeff(z, degree):
    return expand(z).coeff(r, degree)


def main():
    print("SymPy", __version__)
    YL, YD, YR = boundary(l0, l1, t0, t1)
    # The two outer-axis gauges at infinity determine four constants.
    # Reconstruct using YL^T and YR. No symmetry substitutions are made.
    for name, M, leading in (
            ("L", YL.T, (v-p-l0, -a*v-q-l1, -1)),
            ("R", YR, (u-p+t0, -u*b+d+q+t1, 1))):
        for i in range(3):
            poly = expand(M[i, 2])
            check(f"{name} degree at most 2, row {i}",
                  poly - sum(poly.coeff(r, k)*r**k for k in range(3)), 0)
            check(f"{name} leading coefficient, row {i}",
                  poly.coeff(r, 2), leading[i])
    ends = {l0: v-p, l1: -a*v-q, t0: -u+p, t1: u*b-d-q}
    YL, YD, YR = (M.xreplace(ends) for M in (YL, YD, YR))

    A = a+b
    B = 1+b*(u-v)
    T = u-p
    D = (1-u*a)*(1-a*(u-v)) - A*p + (2*d-u*b)*B
    NR = d*(1-v*b+d) + q*(B+d)
    left = -b*h*v-b*p-b*q*u+b*q*v-h**2+h*q
    E1 = a-u+u*b*(v-p)-(d+q)*T
    E2 = b+p-(1-u*a)*(v-p)+q*T
    E3 = p*D-d*(A-B*T)
    E4 = q*D+B*d**2
    C = (1-u*a)*(1-a*(u-v)+2*d) - A*p + (-q-u*b)*B + (-q-v*b+d)*d

    # Symmetry is imposed only after these identities are established.
    check("L 02 linear coefficient", coeff(YL[0, 2], 1), b)
    check("L 20 linear coefficient", coeff(YL[2, 0], 1), b-E2)
    check("R 02 linear coefficient", coeff(YR[0, 2], 1), E1-a)
    check("R 20 linear coefficient", coeff(YR[2, 0], 1), -a)
    check("D lower row", YD[2, :].subs(r, h), Matrix([[-E3, -E4, -D]]))
    check("D lower column", YD[:, 2].subs(r, h), Matrix([0, 0, -D]))

    # Four exact identities used by the official proof. The only input
    # matrix for the symmetry equations is the left numerator.
    skew = YL - YL.T
    def val(i, j, k):
        return skew[i, j].subs(r, k)
    def step(i, j):
        return val(i, j, 1) - val(i, j, 0)
    check("L finite samples for 2 E1", 2*E1,
          2*val(0,1,0) - val(0,1,1) - val(0,1,-1))
    check("L finite samples for E2", E2, step(0,2))
    check("L finite samples for E3", E3, (-a*u+b*u-2*b*v)*E1
          + (1-2*a*u-b*v-q)*E2 + val(0,2,0) + (p-u)*step(1,2) - step(0,1))
    check("L finite samples for E4", E4, -b*E1 + a*E2
          + (2-a*u-b*v)*step(1,2) + val(1,2,0))
    check("L 02 skew at arbitrary k", skew[0,2],
          -b*(h+d) - (v-p)*left + r*E2)

    check("L 01 interpolation", skew[0,1],
          val(0,1,0) + r*step(0,1) + r*(1-r)*E1)
    check("L 12 interpolation", skew[1,2],
          val(1,2,0) + r*step(1,2))

    # Residues with respect to xi=r/2 use 2 times the polynomial derivative.
    den = r*(r-h)*(r-H)
    for location, expected in ((0, 2*h*H), (h, -2*h*d), (H, 2*d*H)):
        check(f"denominator derivative at {location}",
              2*den.diff(r).subs(r, location), expected)
    check("L upper diagonal", YL[2, 2].subs(r, 0), left)
    check("R lower diagonal", YR[2, 2].subs(r, H), NR)
    check("D upper diagonal", YD[2, 2].subs(r, H), -C-NR)
    print(passed, "polynomial identities passed. The PDE reduction and sign "
          "inferences are outside this computation.")


if __name__ == "__main__":
    main()

# From the five-dimensional vacuum boundary problem to the real polynomial system

### Scope of the implication

Consider a regular asymptotically flat stationary five-dimensional vacuum spacetime with positive ADM mass and two commuting axial generators of period $2\pi$ that commute with the complete stationary generator. Assume a globally hyperbolic domain of outer communications, a spacelike hypersurface with an asymptotically flat end meeting the horizon in a compact cross-section, and one connected nondegenerate horizon. We use the Weyl half-plane and the boundary reconstruction of Lucietti and Tomlinson. The references below use equation numbers in the **v2 PDFs**, which differ from those in the HTML renderings.

* [P] J. Lucietti and F. Tomlinson, [*Moduli space of stationary vacuum black holes from integrability*](https://arxiv.org/pdf/2008.12761v2), §§2.1, 3.3–3.4 and 5.1–5.2, particularly Proposition 1 and Theorem 4.
* [B] J. Lucietti and F. Tomlinson, [*On the nonexistence of a vacuum black lens*](https://arxiv.org/pdf/2012.00381v2), §§2.1–2.2.
* [I] IRSI, [*Source bridge for the necessary algebraic system*](https://irsi.ai/notes/physics-black-lens/source.html), 26 October 2026. This note identifies a convention issue and audits the family of equations used in its [obstruction for $n\ge2$](https://irsi.ai/notes/physics-black-lens/proof.html).

Take the ordered rods

$$
 L=(0,1),\qquad \mathcal H,\qquad D=(1,1),\qquad R=(1,0).
$$

At the only axis–axis corner the determinant of the two rod vectors is $-1$. The horizon neighbours also have determinant $-1$. Thus $\mathcal H$ has spatial topology $L(1,1)\simeq S^3$, and $D$ lifts on a spatial slice to a disc with boundary on the horizon. The extra finite rod distinguishes this configuration from the usual Myers–Perry rod diagram [P, §2.1, B, §2]. We derive necessary conditions for this diagram only. We never reconstruct a spacetime from scalar solutions, so the conjectured sufficiency of the reduced moduli equations in [B, §2.1] is immaterial.

## 1. Units, frames and transfer convention

Use the gauge in [P, (95)–(96), (100)]. The two axis potentials vanish at infinity on the respective outer rods and at the lower end of the finite rod. The horizon twist potentials are measured from its lower end. In the units of [B, (23)–(25)] set $M=3\pi/8$ by a positive length rescaling and translate the first turning point to zero. Write

$$
 (a,b)=(j_1,j_2)=\chi(z_2),\quad (u,v)=(\omega_1,\omega_2)=(\Omega_1,\Omega_2),
 \quad(p,q)=b^D(z_3).
$$

Indeed $J_i=\pi\chi_i(z_2)/4$ and $M=(3\pi/4)(\ell_H+\Omega_i\chi_i(z_2)/2)$ by [P, (210)–(211), (216)–(219)], with the index $i$ summed in the mass formula. Thus

$$
 h=2\ell_H=1-ua-vb>0,\qquad d=2\ell_D>0,\qquad H=h+d,
 \qquad (2z_1,2z_2,2z_3)=(0,h,H).
$$

The transformed angular momenta have unrestricted signs. Use the standard Killing basis $(K,m_1,m_2)$ and let $U_A$ have the adapted generators as its rows. These matrices are the **inverses** of the corresponding $L_A$ in [B, (4)].

$$
 U_L=I,\quad
 U_{\mathcal H}=\begin{pmatrix}0&1&0\\0&0&1\\1&u&v\end{pmatrix},\quad
 U_D=\begin{pmatrix}1&0&0\\0&1&0\\0&1&1\end{pmatrix},\quad
 U_R=\begin{pmatrix}1&0&0\\0&0&1\\0&1&0\end{pmatrix}.
$$

Let $\xi$ be the spectral variable and write $r=2\xi$. At a junction $z_j$ put $\tau_j=r-2z_j$ and use

$$
 X_A(\phi_0,\phi_1;\tau_j)=U_A^{-1}
 \begin{pmatrix}-1&0&\phi_0\\0&-1&\phi_1\\0&0&\tau_j\end{pmatrix}U_A,
 \qquad P_j=X_{\rm left}^{-1}X_{\rm right}.
$$

The endpoint arguments before imposing the outer gauge are as follows.

| Junction | Left rod, potential pair | Right rod, potential pair |
|---|---|---|
| $z_1$ | $L,\ (l_0,l_1)$ | $\mathcal H,\ (0,0)$ |
| $z_2$ | $\mathcal H,\ (a,b)$ | $D,\ (0,0)$ |
| $z_3$ | $D,\ (p,q)$ | $R,\ (t_0,t_1)$ |

**Convention check.** [B, (7)–(8), (12)] prints fixed endpoint factors and the other inverse order. As noted in [I], these expressions differ from the construction in [P]. We fix the order from [P, (97)–(106)] directly. The local spectral solution is $X_A M_A$. Continuity gives $X_{\rm left} M_{\rm left}=X_{\rm right}M_{\rm right}$, so $M_{\rm left}=P_j M_{\rm right}$ with the order above. Both matrices at a junction use the same $2(\xi-z_j)$. This choice also reproduces the scalar formulas printed in [B]. No author-issued correction is assumed.

With $S=\operatorname{diag}(-1,1,-1)$ and $Q=P_1P_2P_3$, [P, Proposition 1, (119), (202)] gives

$$
 F_L=-S Q^T,\quad F_{\mathcal H}=-P_1^{-1}S(P_2P_3)^T,\quad
 F_D=-(P_1P_2)^{-1}S P_3^T,\qquad
 F_R=-Q^{-1} S.
$$

For a physical solution these matrices are symmetric as functions of the spectral parameter. Define

$$
 \widetilde F_A=U_A F_A U_A^T,\qquad
 \Delta(r)=r(r-h)(r-H),\qquad Y_A(r)=\Delta(r)\,\widetilde F_A(r/2).
$$

In [Physics Commons PC-003473](https://huggingface.co/datasets/OpenPhysics-Bench/physics-commons-tasks/tree/main/tasks/PC-003473), $k=r$ and the matrices $N_A$ are expressed in the standard frame. Consequently $Y_A=U_A N_A U_A^T$. In the horizon frame the final row denotes the horizon generator. The official hypothesis imposes symmetry only on $N_L$. Away from the three junctions put $Q_i=P_1\cdots P_i$ and $Q_0=I$. Then $F_A=Q_i^{-1}F_L Q_i^{-T}$ for successive rods indexed by $i=0,1,2,3$. This propagates symmetry by congruence. Symmetry of the polynomial numerators extends to the junctions as well. The [Lean proof](submission/Solution.lean) avoids this continuation argument by extracting all four scalar equations from $N_L$ directly, as detailed in the [algebraic argument](proof.md).

All $Y_A$ are polynomial matrices. To compute $\tau_j P_j$ use $\operatorname{adj}(X_{\rm left})X_{\rm right}$, since $\det X_{\rm left}=\det X_{\rm right}=\tau_j$. Interchange left and right to compute $\tau_j P_j^{-1}$. This prescription handles the poles without inverting a singular matrix.

## 2. Four equations by symmetry

Use indices $0,1,2$. On an axis rod [P, Theorem 4, (124)–(127)] gives $b_\mu^A(z)=\widetilde F_{A,\mu 2}(z)/\widetilde F_{A,22}(z)$. Take the transpose on the left rod, allowed by symmetry. From the products above, the last columns of $Y_L^T$ and $Y_R$ have degree at most two. Their $r^2$ coefficients are

$$
 [r^2]Y_L^T e_2=
 \begin{pmatrix}v-p-l_0\\-av-q-l_1\\-1\end{pmatrix},
 \qquad
 [r^2]Y_R e_2=
 \begin{pmatrix}u-p+t_0\\-ub+d+q+t_1\\1\end{pmatrix},
 \qquad e_2=(0,0,1)^T.
$$

Here $[r^j]$ extracts a polynomial coefficient. The two potentials tend to zero at the corresponding infinity, hence $(l_0,l_1)=(v-p,-av-q)$ and $(t_0,t_1)=(-u+p,ub-d-q)$. The denominators have constant leading coefficients $-1$ and $1$. This recovers [B, (25)] without any division by a spin.

Define $A=a+b$, $B=1+b(u-v)$, $T=u-p$, and

$$
\begin{aligned}
 D&=(1-ua)(1-a(u-v))-Ap+(2d-ub)B,\\
 E_1&=a-u+ub(v-p)-(d+q)T,\\
 E_2&=b+p-(1-ua)(v-p)+qT,\\
 E_3&=pD-d(A-BT),\qquad E_4=qD+Bd^2 .
\end{aligned}
$$

Here the scalar $D$ is the denominator in [B, (28)]. With the endpoint constants just found, direct coefficient extraction yields

$$
\begin{array}{c|rr}
 & [r](Y_A)_{02} & [r](Y_A)_{20}\\ \hline
 L & b & b-E_2\\
 R & E_1-a & -a
\end{array}
\quad\text{and}\quad
 Y_D(h)e_2=\begin{pmatrix}0\\0\\-D\end{pmatrix},
 \qquad e_2^T Y_D(h)=(-E_3,-E_4,-D).
$$

Polynomial symmetry holds at $r=h$ by continuity even though $F_D$ has a pole there. Symmetry forces $E_1=E_2=E_3=E_4=0$. These agree with [B, (26)–(28)]. Equivalently, the linear coefficients of the transposed left and ordinary right potential numerators give $b_0^L=-(b-E_2)/r+O(r^{-2})$ and $b_0^R=(E_1-a)/r+O(r^{-2})$ for $r=2z$. The required coefficients at infinity are $-b$ and $-a$ by [P, (203)–(204)].

## 3. Residue signs and corner balance

Let $r_A^-$ and $r_A^+$ denote the residues of $\widetilde F_{A,22}$ with respect to $\xi$ at the lower and upper endpoints of an axis rod, respectively, wherever such an endpoint is finite. At $r_j=2z_j$ a residue is $(Y_A(r_j))_{22}/(2\Delta'(r_j))$. The factor of two comes from $r=2\xi$. The official statement instead quotes residues in $k=r$, hence $\widehat r_A^\pm=2r_A^\pm$. The positivity tests and the zero sum at the corner are unchanged. In particular the bound in the official convention is $\widehat r_L^+>d/(3h)$ on the relaxed system. Define

$$
\begin{aligned}
 L&=-bhv-bp-bqu+bqv-h^2+hq,\\
 N_R&=d(1-vb+d)+q(B+d),\\
 C&=(1-ua)(1-a(u-v)+2d)-Ap+(-q-ub)B+(-q-vb+d)d.
\end{aligned}
$$

The symbol $L$ on the right below denotes the scalar numerator. Substitution in the polynomial matrices gives

| Endpoint | $(Y_A)_{22}$ | $2\Delta'$ | Residue |
|---|---:|---:|---|
| $L$ at $0$ | $L$ | $2hH$ | $r_L^+$ |
| $D$ at $h$ | $-D$ | $-2hd$ | $r_D^-$ |
| $D$ at $H$ | $-C-N_R$ | $2dH$ | $r_D^+$ |
| $R$ at $H$ | $N_R$ | $2dH$ | $r_R^-$ |

In particular the left numerator can also be checked with three small contractions. Evaluating the nonsingular factors at $\xi=0$ gives

$$
\begin{aligned}
 e_2^T\operatorname{Res}_{\xi=0}P_1&=-e_2^T/2,\\
 h e_2^TP_2(0)&=(b,bu-(h+bv)(1-h),h(h+bv)),\\
 H P_3(0)e_2&=(p,q,1-q)^T.
\end{aligned}
$$

Thus $2hH r_L^+=-bp-(bu-h-bv)q-h(h+bv)=L$.

For the two-dimensional nondegenerate Killing block on an open axis rod put $s_A(z)=\det h^A_{\mu\nu}(z)$. From [P, (126)–(127)] it satisfies $s_A=-1/\widetilde F_{A,22}<0$. At each finite endpoint $s_A$ vanishes. Since $h,d>0$, the polynomial denominator has only simple roots. The resulting pole must be genuine, and the sign inside the rod fixes $r_A^->0$ at a lower endpoint and $r_A^+<0$ at an upper endpoint [B, (13), (17), (19)]. In particular

$$
 L<0,\qquad D>0,\qquad N_R>0 .
$$

Finally, balance on the two axes incident at $z_3$ together with smoothness of the corner implies $s_D'(z_3)=-s_R'(z_3)$ by [B, (31)–(35)]. Indeed both squared derivatives equal $-4g_{00}(z_3)$, and their signs are opposite since both determinants are negative in the respective interiors. The derivatives equal $-1/r_D^+$ and $-1/r_R^-$, respectively. Consequently $r_D^++r_R^-=0$, so $C=-2dH(r_D^++r_R^-)=0$ [B, (36)–(37)]. Only this necessary direction is used.

## 4. Conclusion and reproduction

Every spacetime in the stated class would supply real parameters satisfying

$$
 h,d,D,N_R>0,\qquad L<0,\qquad
 E_1=E_2=E_3=E_4=C=0 .
$$

An algebraic contradiction for this system excludes the specified rod diagram under the assumptions above. The implication uses the published boundary theorem. It does not classify diagrams with additional rods, extremal horizons or solutions with matter.

The companion script `check_bridge.py` evaluates 37 exact polynomial checks from the adapted frames and adjugates, starting with the four undetermined outer endpoint constants. Run `python3 check_bridge.py` in a Python environment with SymPy 1.14. The script needs no data files. It verifies the coefficient and endpoint algebra. The geometry, the boundary theorem, and the inference of signs and smoothness conditions are the mathematical inputs described above.

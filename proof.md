# Two residue signs suffice for the four-rod matrix system

Fix the ordered rods $(0,1),\mathcal H,(1,1),(1,0)$ and the polynomial boundary numerators of [PC-3473](https://openrsi.foundation/openrsi-physics/commons/p/PC-003473/). Write $a,b,u,v,p,q,d$ for the entries of `Moduli` in order. Then $h=1-ua-vb$ and $d$ are the two lengths. Use the official spectral coordinate $k$ throughout.

**Claim.** Assume $h,d>0$, symmetry of the left numerator $N_L(k)$, the corner balance equation and the two lower-end residue conditions $r_D^->0,\ r_R^->0$. No real tuple satisfies these hypotheses. The supplement [Strengthening.lean](audit/Strengthening.lean) proves this as `Cert.no_balance_two`. The question of how many signs are necessary remains separate.

## 1. From symmetry to four equations

Use `PC3473.Boundary` in [Solution.lean](submission/Solution.lean). Its first four inequalities are $h,d,D,N_R>0$, with $D=$ `den` and $N_R=$ `rightNum`. Denote its five polynomial left sides by $E_1,E_2,E_3,E_4,C$, in order. Set

$$
 S_{ij}(k)=(N_L(k))_{ij}-(N_L(k))_{ji},\qquad
 \Delta_{ij}=S_{ij}(1)-S_{ij}(0).
$$

The identities `Cert.momentum₁`, `Cert.momentum₂`, `Cert.potential₀` and `Cert.potential₁` hold for arbitrary real inputs, with indices starting at zero.

$$
\begin{aligned}
 2E_1 &= 2 S_{01}(0)-S_{01}(1)-S_{01}(-1),\\
 E_2 &= \Delta_{02},\\
 E_3 &= (-au+bu-2bv)E_1+(1-2au-bv-q)E_2\\
     &\quad +S_{02}(0)+(p-u)\Delta_{12}-\Delta_{01},\\
 E_4 &= -bE_1+aE_2+(2-au-bv)\Delta_{12}+S_{12}(0).
\end{aligned}
$$

Thus the seven zero values at $k=-1,0,1$ for $01$ and $k=0,1$ for $02,12$ imply all four scalar equations. The numerators are polynomial even at the junctions. No division by an angular velocity enters these identities.

At the start of the disc the adapted last diagonal entry equals $-D$. At the other end it equals $-C-N_R$, and on the right rod at that corner it equals $N_R$. Consequently the two signs yield $D,N_R>0$, and the corner sum forces $C=0$. This gives `Boundary`. From now on we first work with this weaker scalar system alone.

## 2. The obstruction in a single matrix entry

The Lean proof of `PC3473.normalForm` applies `reduce` and `forced`. The reduction uses $e=D/d$, $g=(1+b(u-v))/e$ and $R=N_R/d$. Elimination and the sign constraints force $g=1$. The remaining equations give

$$
\begin{gathered}
 e>0,\quad R=1+2(h+d)-e>0,\quad u\ne0,\quad u^2=1-h/e,\\
 ua=1+h+2d,\quad ub=-R,\quad vb=-2(h+d),\quad up=-h/e,\quad q=-d,\\
 e\bigl(R^2-(h+2d)^2+dR\bigr)+h(R-h-2d)=0 .
\end{gathered}
$$

Two exact identities finish the argument. First, `Cert.slope` gives $S_{02}(k)-S_{02}(0)=k E_2=0$. Next, substitution of the normal form in `Cert.left_constant` gives

$$
 e(e-h)\bigl[uS_{02}(0)-d^2\bigr]=2deh+h^2(h+1).
$$

Since $e-h=eu^2>0$ and the right side is positive, we have **$uS_{02}(k)>d^2$ for every real $k$**. Symmetry requires $S_{02}(0)=0$, a contradiction. This proof uses no hypothesis about the sign on the left rod. See `Cert.left_gap` and `Cert.exclude_two`.

## 3. Relation to the checker

The main file follows a second route. `Cert.exclude` retains the additional sign $L<0$ for the left numerator. `PC3473.noBalance` rules it out on the scalar system. This proves the exact checker target `no_balanced_capped_moduli` from the supplied six signs, symmetry, lengths and corner balance. Only [Solution.lean](submission/Solution.lean) goes to the task checker.

On the weaker scalar system `Cert.officialGap` also bounds the residue in $k$ by $L/[h(h+d)]>d/(3h)$. The residue in the coordinate $\xi=k/2$ of the [physical reduction](physical-bridge.md) is half this size. Both signs coincide.

The implication from a regular spacetime to the boundary data relies on the literature. Lean verifies the algebraic implications. The proof here concerns only this rod list. For earlier results and their relation to these claims see the [comparison](README.md#prior-work).

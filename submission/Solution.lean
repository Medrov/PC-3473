import Mathlib

namespace PC003473

noncomputable section

/-- Mass-normalized angular momenta, horizon angular velocities, finite-axis
Ernst potentials at its right endpoint, and finite-axis rod length. -/
structure Moduli where
  j₁ : ℝ
  j₂ : ℝ
  ω₁ : ℝ
  ω₂ : ℝ
  f₀ : ℝ
  f₁ : ℝ
  axisLength : ℝ

/-- The normalized horizon rod length from the mass equation. -/
def Moduli.horizonLength (m : Moduli) : ℝ :=
  1 - m.ω₁ * m.j₁ - m.ω₂ * m.j₂

abbrev RodMatrix := Matrix (Fin 3) (Fin 3) ℝ

structure RodBasis where
  toStandard : RodMatrix
  fromStandard : RodMatrix

def leftBasis : RodBasis := ⟨1, 1⟩

def horizonBasis (m : Moduli) : RodBasis :=
  ⟨!![-m.ω₁, -m.ω₂, 1; 1, 0, 0; 0, 1, 0],
   !![0, 1, 0; 0, 0, 1; 1, m.ω₁, m.ω₂]⟩

/-- The finite axis generator is m₁ + m₂, with m₁ as its axial complement. -/
def discBasis : RodBasis :=
  ⟨!![1, 0, 0; 0, 1, 0; 0, -1, 1], !![1, 0, 0; 0, 1, 0; 0, 1, 1]⟩

def rightBasis : RodBasis :=
  ⟨!![1, 0, 0; 0, 0, 1; 0, 1, 0], !![1, 0, 0; 0, 0, 1; 0, 1, 0]⟩

def asymptoticMatrix : RodMatrix := !![-1, 0, 0; 0, 1, 0; 0, 0, -1]

/-- The numerators of the transfer matrix and its inverse. Their common
denominator is `s`, the doubled spectral coordinate minus the doubled junction position. -/
def transferNumerators (s : ℝ) (left right : RodBasis)
    (b c : ℝ × ℝ) : RodMatrix × RodMatrix :=
  let x (p : ℝ × ℝ) : RodMatrix := !![-1, 0, p.1; 0, -1, p.2; 0, 0, s]
  let inverseNumerator (p : ℝ × ℝ) : RodMatrix := !![-s, 0, p.1; 0, -s, p.2; 0, 0, 1]
  (left.toStandard * inverseNumerator b * left.fromStandard *
    right.toStandard * x c * right.fromStandard,
   right.toStandard * inverseNumerator c * right.fromStandard *
    left.toStandard * x b * left.fromStandard)

structure BoundaryNumerators where
  left : RodMatrix
  horizon : RodMatrix
  disc : RodMatrix
  right : RodMatrix

/-- The four boundary matrices F of the integrable reduction multiplied by
the common denominator k(k-h)(k-h-d), with h and d the normalized lengths. -/
def boundaryNumerators (m : Moduli) (k : ℝ) : BoundaryNumerators :=
  let h := m.horizonLength
  let d := m.axisLength
  let horizon := horizonBasis m
  let bLeft := (m.ω₂ - m.f₀, -m.ω₂ * m.j₁ - m.f₁)
  let bRight := (-m.ω₁ + m.f₀, m.ω₁ * m.j₂ - d - m.f₁)
  let (p₁, q₁) := transferNumerators k leftBasis horizon bLeft (0, 0)
  let (p₂, q₂) := transferNumerators (k - h) horizon discBasis (m.j₁, m.j₂) (0, 0)
  let (p₃, q₃) := transferNumerators (k - (h + d)) discBasis rightBasis (m.f₀, m.f₁) bRight
  { left := -(asymptoticMatrix * (p₁ * p₂ * p₃).transpose)
    horizon := -(q₁ * asymptoticMatrix * (p₂ * p₃).transpose)
    disc := -(q₂ * q₁ * asymptoticMatrix * p₃.transpose)
    right := -(q₃ * q₂ * q₁ * asymptoticMatrix) }

def SymmetricBoundaryMatrix (m : Moduli) : Prop :=
  ∀ k : ℝ, (boundaryNumerators m k).left.transpose = (boundaryNumerators m k).left

/-- Component along the degenerating basis vector, which is last on every rod. -/
def adaptedLastEntry (basis : RodBasis) (a : RodMatrix) : ℝ :=
  (basis.fromStandard * a * basis.fromStandard.transpose) 2 2

/-- Necessary residue signs and balance at the axis-axis corner.
The common denominator has derivatives of signs +, -, + at 0, h, h+d. -/
def BalancedResidues (m : Moduli) : Prop :=
  let first := boundaryNumerators m 0
  let second := boundaryNumerators m m.horizonLength
  let third := boundaryNumerators m (m.horizonLength + m.axisLength)
  let discUpper := adaptedLastEntry discBasis third.disc
  let rightLower := adaptedLastEntry rightBasis third.right
  adaptedLastEntry leftBasis first.left < 0 ∧
    adaptedLastEntry (horizonBasis m) first.horizon < 0 ∧
    adaptedLastEntry (horizonBasis m) second.horizon < 0 ∧
    adaptedLastEntry discBasis second.disc < 0 ∧
    discUpper < 0 ∧ 0 < rightLower ∧ discUpper + rightLower = 0

end

end PC003473

open PC003473

/-!
# PC-3473: normalized four-rod equations, n = 1
Physics Commons PC-003473, OpenPhysics-Bench. Lean 4.35.0 and Mathlib.
Task definitions and goal from the official Challenge.lean (CC BY 4.0).
https://huggingface.co/datasets/OpenPhysics-Bench/physics-commons-tasks
Based on the boundary equations of Lucietti and Tomlinson
(arXiv:2008.12761v2 and 2012.00381v2). See the accompanying
note for geometric hypotheses and related work by IRSI and J. Brofos.
The starting assumptions are explicit algebraic conditions. No spacetime
existence or geometric classification theorem is postulated here.
-/

/- Common -/
namespace PC3473

def ang (x y m w z d g : ℝ) : ℝ :=
  m^2 + m*z*(2-x) - (1-x)*w*y - d*g*m*(w-z)

def res (x y m w z d g e : ℝ) : ℝ :=
  w*(m*(1-x)^2 + x*y*(1-x) + e*m*((2*g-1)*d-g*m)) - m*(m+x)*z

def pol (h H e g R : ℝ) : ℝ :=
  h*(R^2-R*H+H^2) - e*H*((1-g^2)*R+(2*g-1)*H)

end PC3473

/- System -/
/- The scalar necessary conditions for the four-rod n = 1 problem.
   Variables a,b are the dimensionless angular momenta, u,v the angular
   velocities, p,q the finite-rod potentials and d its scaled length.
   The extra condition on the left endpoint is kept separate on purpose. -/
namespace PC3473

def horizon (a b u v : ℝ) : ℝ := 1-u*a-v*b

def den (a b u v p d : ℝ) : ℝ :=
  (1-u*a)*(1-a*(u-v)) - (a+b)*p + (2*d-u*b)*(1+b*(u-v))

def rightNum (b u v q d : ℝ) : ℝ :=
  d*(1-v*b+d) + q*(1+b*(u-v)+d)

def leftNum (b u v p q h : ℝ) : ℝ :=
  -b*h*v-b*p-b*q*u+b*q*v-h^2+h*q

def balance (a b u v p q d : ℝ) : ℝ :=
  (1-u*a)*(1-a*(u-v)+2*d) - (a+b)*p + (-q-u*b)*(1+b*(u-v)) + (-q-v*b+d)*d

/-- The weakened problem. No sign is imposed at the left axis. -/
structure Boundary (a b u v p q d : ℝ) : Prop where
  hpos : 0 < horizon a b u v
  dpos : 0 < d
  Dpos : 0 < den a b u v p d
  Npos : 0 < rightNum b u v q d
  E1 : a-u+u*b*(v-p)-(d+q)*(u-p) = 0
  E2 : b+p-(1-u*a)*(v-p)+q*(u-p) = 0
  E3 : p*den a b u v p d - d*((a+b)-(1+b*(u-v))*(u-p)) = 0
  E4 : q*den a b u v p d + (1+b*(u-v))*d^2 = 0
  bal : balance a b u v p q d = 0

end PC3473

/- Reduction -/
namespace PC3473
set_option maxHeartbeats 1000000

structure Reduced (a b u v p q d h H e g R : ℝ) : Prop where
  he : 0 < e
  hr : 0 < R
  hq : q = -d*g
  hR : R = 1+2*H+(1-2*g)*e
  hx : u*a = g^2*e+R-h-d*(1-g)
  hy : v*b = 1-g^2*e-R+d*(1-g)
  hm : u*b = g*(1-g)*e-R+d*(1-g)
  hw' : u^2 = 1-(1-g)^2*H/R-h/e
  hz : u*p = g*(1-g)*H/R-h/e
  hw : 0 < u^2
  hne : u*b ≠ 0
  hf : ang (u*a) (v*b) (u*b) (u^2) (u*p) d g = 0
  hG : res (u*a) (v*b) (u*b) (u^2) (u*p) d g e = 0

/-- Every raw solution produces a reduced solution, including when B = 0. -/
theorem reduce (a b u v p q d h H : ℝ) (s : Boundary a b u v p q d)
    (hdef : h = horizon a b u v) (Hdef : H = h+d) :
    ∃ e g R : ℝ, Reduced a b u v p q d h H e g R := by
  have hh : 0 < h := hdef.symm ▸ s.hpos
  have hd := s.dpos
  let e := den a b u v p d / d
  let g := (1+b*(u-v)) / e
  let R := rightNum b u v q d / d
  have he := div_pos s.Dpos hd
  have hr := div_pos s.Npos hd
  change 0 < e at he
  change 0 < R at hr
  have hE : den a b u v p d = e*d := (div_mul_cancel₀ _ hd.ne').symm
  have hN : rightNum b u v q d = R*d := (div_mul_cancel₀ _ hd.ne').symm
  have hB : 1+b*(u-v) = e*g := (mul_div_cancel₀ _ he.ne').symm
  have hq : q = -d*g := by
    have t := s.E4
    rw [hB, hE] at t
    apply mul_left_cancel₀ (mul_pos he hd).ne'
    linear_combination t
  have hR : R = 1+2*H+(1-2*g)*e := by
    have t : den a b u v p d - rightNum b u v q d +
        d*(1+2*(horizon a b u v+d)-2*(1+b*(u-v))) = 0 := by
      have cb := s.bal
      unfold balance at cb
      unfold den rightNum horizon
      linear_combination cb
    rw [hE, hN, ← hdef, ← Hdef, hB] at t
    apply mul_left_cancel₀ hd.ne'
    linear_combination -t
  unfold horizon at hdef
  have hNR : R = 1-v*b+d-g*(1+b*(u-v)+d) := by
    unfold rightNum at hN
    rw [hq] at hN
    apply mul_right_cancel₀ hd.ne'
    linear_combination -hN
  have hy : v*b = 1-g^2*e-R+d*(1-g) := by
    have t := hNR
    rw [hB] at t
    linear_combination t
  have hx : u*a = g^2*e+R-h-d*(1-g) := by linear_combination hdef - hy
  have hm : u*b = g*(1-g)*e-R+d*(1-g) := by linear_combination hB + hy
  have htest : u*a = 1+h+d*(1+g)+e*(1-g)^2 := by
    rw [hx, hR, Hdef]; ring
  have hxpos (hpos : 0 < 1+b*(u-v)) : 1 < u*a := by
    have hg : 0 < g := div_pos hpos he
    have hdg : 0 < d*(1+g) := by positivity
    have hs : 0 ≤ e*(1-g)^2 := by positivity
    linarith only [htest, hh, hdg, hs]
  have hu : u ≠ 0 := by
    intro z
    have t := hxpos (by rw [z] at hdef ⊢; linarith only [hh, hdef])
    rw [z] at t
    linarith only [t]
  have hb : b ≠ 0 := by
    intro z
    have t := hxpos (by rw [z]; simp)
    rw [z] at hdef
    linarith only [hh, hdef, t]
  have ha : a+b = e*(g*u+(1-g)*p) := by
    have t := s.E3
    rw [hB,hE] at t
    apply mul_left_cancel₀ hd.ne'
    linear_combination -t
  have hA : u*(a+b) = e*g-h := by linear_combination hB + hdef
  have ha' : a = g*(a+b)+R*(u-p) := by
    have t := s.E1
    rw [hq] at t
    rw [hNR]
    linear_combination t - g*ha + (g*(u-p)+p)*hB
  have hz1 : g*u^2+(1-g)*(u*p) = g-h/e := by
    apply mul_left_cancel₀ he.ne'
    rw [mul_sub e g, mul_div_cancel₀ h he.ne']
    linear_combination hA - u*ha
  have hz2 : u^2-u*p = 1-(1-g)*H/R := by
    apply mul_left_cancel₀ hr.ne'
    rw [mul_sub R 1, mul_div_cancel₀ _ hr.ne', Hdef]
    linear_combination hx - u*ha' - g*hA
  have hw' : u^2 = 1-(1-g)^2*H/R-h/e := by
    linear_combination hz1 + (1-g)*hz2
  have hz : u*p = g*(1-g)*H/R-h/e := by
    linear_combination hz1 - g*hz2
  have hf : ang (u*a) (v*b) (u*b) (u^2) (u*p) d g = 0 := by
    have t := s.E2
    rw [hq] at t
    unfold ang
    linear_combination u^2*b*t
  have hG : res (u*a) (v*b) (u*b) (u^2) (u*p) d g e = 0 := by
    unfold den at hE
    unfold res
    linear_combination u^3*b*hE - u^3*b*(2*d-u*b)*hB
  exact ⟨e, g, R, he, hr, hq, hR, hx, hy, hm, hw', hz,
    sq_pos_of_ne_zero hu, mul_ne_zero hu hb, hf, hG⟩

end PC3473

/- Eliminate -/
namespace PC3473
set_option maxHeartbeats 2000000

/-- Eliminate without cancelling either B or 1-g. -/
theorem eliminate (h H d e g R x y m w z : ℝ)
    (he : 0 < e) (hr : 0 < R)
    (hD : d = H-h) (hR : R = 1+2*H+(1-2*g)*e)
    (hx : x = g^2*e+R-h-d*(1-g)) (hy : y = 1-g^2*e-R+d*(1-g))
    (hm : m = g*(1-g)*e-R+d*(1-g))
    (hw' : w = 1-(1-g)^2*H/R-h/e) (hz : z = g*(1-g)*H/R-h/e)
    (hf : ang x y m w z d g = 0) (hG : res x y m w z d g e = 0)
    (hne : m ≠ 0) : g = 1 ∨ pol h H e g R = 0 := by
  let t := m*(m+x) +
    w*(2*d*e*g - d*e - d*g*m - d*g*x - e*g*m + x^2 + x*y - 2*x - y + 1) -
    z*(m+x)*(-d*g+x-1)
  have ht : m*t = 0 := by
    unfold ang at hf
    unfold res at hG
    unfold t
    linear_combination hG + (m+x)*hf
  have h0 := (mul_eq_zero.mp ht).resolve_left hne
  have ident : R*t = (1-g)*pol h H e g R +
      (R-(1+2*H+(1-2*g)*e))*(g-1)*(H*e*g^2-H*h+R*h) := by
    unfold t pol
    rw [hx, hy, hm, hw', hz, hD]
    field_simp
    ring
  rw [h0, mul_zero, show R-(1+2*H+(1-2*g)*e) = 0 from sub_eq_zero.mpr hR,
      zero_mul, zero_mul, add_zero] at ident
  rcases mul_eq_zero.mp ident.symm with h1 | h2
  · exact Or.inl (sub_eq_zero.mp h1).symm
  · exact Or.inr h2

end PC3473

/- Positive -/
namespace PC3473

/-
  Polynomial certificate for the angular equation on P = 0.
  The auxiliary variables t = e/J and V = 1/((k+1)J) keep all identities
  polynomial. No step involves division by k, k-1 or k+g.
-/
private theorem angularFactor (h H d e g k x y m w z t V : ℝ)
    (hD : d = H-h)
    (hh : h = t*(k*(1-g^2)+2*g-g^2))
    (het : e = t*(k^2+k+1))
    (hV : V*((k+1)*(k^2+k+1)) = 1)
    (hx : x = g^2*e+H*(k+1)-h-d*(1-g))
    (hy : y = 1-g^2*e-H*(k+1)+d*(1-g))
    (hm : m = g*(1-g)*e-H*(k+1)+d*(1-g))
    (hw : w = k*(k+g)^2*V)
    (hz : z = (k+g)*(k*g-k-1)*V)
    (hbal : H*(k-1)+e*(2*g-1)-1 = 0) :
    ang x y m w z d g =
    (k+g)^2*V*(d*(H*k^2*(k+2)+k+1) + t*(k+1)*(1+k-k*g)^2) := by
  let Q := H*(k+1)^2 - k + t*(k+1)*(1-(k+1)*g)^2
  have key : ang x y m w z d g =
      (k+g)^2*V*(d*(H*k^2*(k+2)+k+1) + t*(k+1)*(1+k-k*g)^2
          - (H*(k-1)+e*(2*g-1)-1)*Q) +
      (1-V*((k+1)*(k^2+k+1)))*m^2 := by
    unfold ang
    dsimp only [Q]
    rw [hx, hy, hm, hw, hz, hD, hh, het]
    ring
  rw [key, hbal, hV, zero_mul, sub_zero, sub_self, zero_mul, add_zero]

theorem positiveBranch (h H d e g R x y m w z : ℝ)
    (hH : 0 < H) (hd : 0 < d) (he : 0 < e) (hr : 0 < R) (hw : 0 < w)
    (hD : d = H-h) (hR : R = 1+2*H+(1-2*g)*e)
    (hx : x = g^2*e+R-h-d*(1-g)) (hy : y = 1-g^2*e-R+d*(1-g))
    (hm : m = g*(1-g)*e-R+d*(1-g)) (hw' : w = 1-(1-g)^2*H/R-h/e)
    (hz : z = g*(1-g)*H/R-h/e) (hp : pol h H e g R = 0) :
    0 < ang x y m w z d g := by
  let k := R/H-1
  have hk : R = H*(k+1) := by
    dsimp [k]
    field_simp
    ring
  have hk1 : 0 < k+1 := by
    dsimp [k]
    rw [sub_add_cancel]
    exact div_pos hr hH
  have hJ : 0 < k^2+k+1 := by nlinarith [sq_nonneg (2*k+1)]
  let t := e/(k^2+k+1)
  let V := 1/((k+1)*(k^2+k+1))
  have ht : 0 < t := div_pos he hJ
  have hV : V*((k+1)*(k^2+k+1)) = 1 := div_mul_cancel₀ 1 (mul_pos hk1 hJ).ne'
  have hVpos : 0 < V := div_pos one_pos (mul_pos hk1 hJ)
  have het : e = t*(k^2+k+1) := (div_mul_cancel₀ e hJ.ne').symm
  have hbal : H*(k-1)+e*(2*g-1)-1 = 0 := by linarith only [hk, hR]
  have hh : h = t*(k*(1-g^2)+2*g-g^2) := by
    unfold pol at hp
    rw [hk, het] at hp
    apply mul_right_cancel₀ (mul_pos (sq_pos_of_pos hH) hJ).ne'
    linear_combination hp
  have hkw : w = k*(k+g)^2*V := by
    rw [hw', hk, hh]
    field_simp
    rw [het]
    linear_combination -(k*(k+g)^2)*t*hV
  have hkz : z = (k+g)*(k*g-k-1)*V := by
    rw [hz, hk, hh]
    field_simp
    rw [het]
    linear_combination -((k+g)*(k*g-k-1))*t*hV
  have hprod : 0 < k * ((k+g)^2 * V) := by rw [← mul_assoc, ← hkw]; exact hw
  have hU : 0 ≤ (k+g)^2*V := mul_nonneg (sq_nonneg _) hVpos.le
  have hkpos : 0 < k := pos_of_mul_pos_left hprod hU
  have hUpos : 0 < (k+g)^2*V := pos_of_mul_pos_right hprod hkpos.le
  rw [hk] at hx hy hm
  rw [angularFactor h H d e g k x y m w z t V hD hh het hV hx hy hm hkw hkz hbal]
  exact mul_pos hUpos (add_pos_of_pos_of_nonneg
    (mul_pos hd (by positivity)) (mul_nonneg (mul_pos ht hk1).le (sq_nonneg _)))

end PC3473

/- Special -/
namespace PC3473
set_option maxHeartbeats 1000000

/-- The exceptional factor g = 1. Here the sign on the left axis matters. -/
theorem specialBranch (h d e R x u b v p q : ℝ)
    (hh : 0 < h) (hd : 0 < d) (he : 0 < e) (hr : 0 < R)
    (hw : 0 < u^2) (hR : R = 1+2*(h+d)-e)
    (hx : x = 1+h+2*d) (hy : v*b = -2*(h+d)) (hm : u*b = -R)
    (hw' : u^2 = 1-h/e) (hz : u*p = -h/e) (hq : q = -d)
    (left : leftNum b u v p q h < 0) :
    0 < ang x (v*b) (u*b) (u^2) (u*p) d 1 := by
  have lt : h < e := by
    apply (div_lt_one he).mp
    linarith only [hw, hw']
  have bp : (e-h)*(b*p) = R*h := by
    calc
      _ = e*(u^2*(b*p)) := by rw [hw']; field_simp
      _ = e*((u*b)*(u*p)) := by ring
      _ = R*h := by rw [hm, hz]; field_simp
  have num : leftNum b u v p q h =
      2*h*(h+d) - b*p - R*d + 2*d*(h+d) - h^2 - h*d := by
    unfold leftNum
    rw [hq]
    linear_combination -(h+d)*hy + d*hm
  have L : (e-h)*leftNum b u v p q h = (e-h-1)*(d*e+h*(h+d)+h) := by
    rw [num]
    linear_combination -bp - (h + (e-h)*d)*hR
  have t : e-h-1 < 0 := by
    have hl := mul_neg_of_pos_of_neg (sub_pos.mpr lt) left
    rw [L] at hl
    exact neg_of_mul_neg_left hl (by positivity)
  have big : h+2*d < R := by linarith only [t, hR]
  have eq : ang x (v*b) (u*b) (u^2) (u*p) d 1 =
      (R-(h+2*d))*(R+(h+2*d)) + d*R + h*(R-(h+2*d))/e := by
    unfold ang
    rw [hx, hy, hm, hw', hz, hR]
    field_simp
    ring
  rw [eq]
  have : 0 < R-(h+2*d) := sub_pos.mpr big
  positivity

end PC3473

/- Obstruction -/
namespace PC3473

theorem forced (a b u v p q d h H e g R : ℝ) (hh : 0 < h) (hd : 0 < d)
    (hdef : H = h+d) (s : Reduced a b u v p q d h H e g R) : g = 1 := by
  have hH : 0 < H := hdef.symm ▸ add_pos hh hd
  have hD : d = H-h := by linarith only [hdef]
  rcases eliminate h H d e g R _ _ _ _ _ s.he s.hr hD s.hR s.hx s.hy s.hm
    s.hw' s.hz s.hf s.hG s.hne with r | t
  · exact r
  · have hp := positiveBranch h H d e g R _ _ _ _ _ hH hd s.he s.hr s.hw hD
      s.hR s.hx s.hy s.hm s.hw' s.hz t
    exact (hp.ne' s.hf).elim

/-- The four-rod n=1 obstruction from the scalar equations plus three signs.
    No geometric sufficiency assertion is used. -/
theorem noBalance (a b u v p q d : ℝ) (s : Boundary a b u v p q d)
    (left : leftNum b u v p q (horizon a b u v) < 0) : False := by
  let h := horizon a b u v
  obtain ⟨e,g,R,t⟩ := reduce a b u v p q d h (h+d) s rfl rfl
  have hg := forced a b u v p q d h (h+d) e g R s.hpos s.dpos rfl t
  subst g
  have hR : R = 1+2*(h+d)-e := by linarith only [t.hR]
  have hx : u*a = 1+h+2*d := by linarith only [t.hx, hR]
  have hy : v*b = -2*(h+d) := by linarith only [t.hy, hR]
  have hm : u*b = -R := by linarith only [t.hm]
  have hw : u^2 = 1-h/e := by simpa using t.hw'
  have hz : u*p = -h/e := by simpa [neg_div] using t.hz
  have hq : q = -d := by simpa using t.hq
  exact (specialBranch h d e R (u*a) u b v p q s.hpos s.dpos t.he t.hr t.hw
    hR hx hy hm hw hz hq left).ne' t.hf

end PC3473

open PC003473 PC3473
namespace Cert
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
def skew (m : Moduli) (i j : Fin 3) (k : ℝ) :=
  (boundaryNumerators m k).left i j - (boundaryNumerators m k).left j i
def M (a b u v p q d : ℝ) : Moduli := ⟨a,b,u,v,p,q,d⟩
variable (a b u v p q d : ℝ)

theorem left_end :
    adaptedLastEntry leftBasis (boundaryNumerators (M a b u v p q d) 0).left =
      leftNum b u v p q (horizon a b u v) := by
  simp only [adaptedLastEntry, leftBasis, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  simp only [M, boundaryNumerators, transferNumerators, leftBasis, horizonBasis, rightBasis,
    discBasis, asymptoticMatrix, Moduli.horizonLength, Matrix.neg_apply, Matrix.transpose_apply,
    Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val, zero_mul, mul_zero,
    one_mul, mul_one, zero_add, add_zero, neg_mul, mul_neg, neg_neg, horizon, leftNum]
  ring

theorem disc_start :
    adaptedLastEntry discBasis (boundaryNumerators (M a b u v p q d) (horizon a b u v)).disc =
      -den a b u v p d := by
  simp only [M, adaptedLastEntry, boundaryNumerators, transferNumerators, leftBasis, horizonBasis,
    rightBasis, discBasis, asymptoticMatrix, Moduli.horizonLength, Matrix.neg_apply,
    Matrix.transpose_apply, Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val,
    zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, sub_self, neg_mul, mul_neg, neg_neg,
    horizon, den]
  ring

theorem right_start :
    adaptedLastEntry rightBasis (boundaryNumerators (M a b u v p q d) (horizon a b u v+d)).right =
      rightNum b u v q d := by
  simp only [M, adaptedLastEntry, boundaryNumerators, transferNumerators, leftBasis, horizonBasis,
    rightBasis, discBasis, asymptoticMatrix, Moduli.horizonLength, Matrix.neg_apply,
    Matrix.transpose_apply, Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val,
    zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, sub_self, neg_mul, mul_neg, neg_neg,
    horizon, rightNum]
  ring

theorem disc_end :
    adaptedLastEntry discBasis (boundaryNumerators (M a b u v p q d) (horizon a b u v+d)).disc =
      -balance a b u v p q d - rightNum b u v q d := by
  simp only [M, adaptedLastEntry, boundaryNumerators, transferNumerators, leftBasis, horizonBasis,
    rightBasis, discBasis, asymptoticMatrix, Moduli.horizonLength, Matrix.neg_apply,
    Matrix.transpose_apply, Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val,
    zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, sub_self, neg_mul, mul_neg, neg_neg,
    horizon, rightNum, balance]
  ring

/-
Write Sᵢⱼ(k) = N_L(k)ᵢⱼ - N_L(k)ⱼᵢ. Four polynomial identities
extract all scalar equations solely from seven entries of this
skew part at k = -1, 0, 1. No singular transfer matrix is inverted.
-/

theorem momentum₁ :
    2*(a-u+u*b*(v-p)-(d+q)*(u-p)) =
      2*skew (M a b u v p q d) 0 1 0 - skew (M a b u v p q d) 0 1 1 - skew (M a b u v p q d) 0 1 (-1) := by
  simp only [skew, M, boundaryNumerators, transferNumerators, leftBasis, horizonBasis, rightBasis,
    discBasis, asymptoticMatrix, Moduli.horizonLength, Matrix.neg_apply, Matrix.transpose_apply,
    Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val, zero_mul, mul_zero,
    one_mul, mul_one, zero_add, add_zero, neg_mul, mul_neg, neg_neg]
  ring

theorem momentum₂ :
    (b+p-(1-u*a)*(v-p)+q*(u-p)) =
      (skew (M a b u v p q d) 0 2 1 - skew (M a b u v p q d) 0 2 0) := by
  simp only [skew, M, boundaryNumerators, transferNumerators, leftBasis, horizonBasis, rightBasis,
    discBasis, asymptoticMatrix, Moduli.horizonLength, Matrix.neg_apply, Matrix.transpose_apply,
    Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val, zero_mul, mul_zero,
    one_mul, mul_one, zero_add, add_zero, neg_mul, mul_neg, neg_neg]
  ring

theorem potential₀ :
    p*den a b u v p d - d*((a+b)-(1+b*(u-v))*(u-p)) =
      (-a*u+b*u-2*b*v)*(a-u+u*b*(v-p)-(d+q)*(u-p)) +
      (-2*a*u-b*v-q+1)*(b+p-(1-u*a)*(v-p)+q*(u-p)) +
      skew (M a b u v p q d) 0 2 0 +
      (p-u)*(skew (M a b u v p q d) 1 2 1 - skew (M a b u v p q d) 1 2 0) -
      (skew (M a b u v p q d) 0 1 1 - skew (M a b u v p q d) 0 1 0) := by
  simp only [skew, M, boundaryNumerators, transferNumerators, leftBasis, horizonBasis, rightBasis,
    discBasis, asymptoticMatrix, Moduli.horizonLength, Matrix.neg_apply, Matrix.transpose_apply,
    Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val, zero_mul, mul_zero,
    one_mul, mul_one, zero_add, add_zero, neg_mul, mul_neg, neg_neg, den]
  ring

theorem potential₁ :
    q*den a b u v p d + (1+b*(u-v))*d^2 =
      -b*(a-u+u*b*(v-p)-(d+q)*(u-p)) + a*(b+p-(1-u*a)*(v-p)+q*(u-p)) +
      (2-a*u-b*v)*(skew (M a b u v p q d) 1 2 1 - skew (M a b u v p q d) 1 2 0) +
      skew (M a b u v p q d) 1 2 0 := by
  simp only [skew, M, boundaryNumerators, transferNumerators, leftBasis, horizonBasis, rightBasis,
    discBasis, asymptoticMatrix, Moduli.horizonLength, Matrix.neg_apply, Matrix.transpose_apply,
    Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val, zero_mul, mul_zero,
    one_mul, mul_one, zero_add, add_zero, neg_mul, mul_neg, neg_neg, den]
  ring

/-- A finite certificate. We only need three of the six endpoint signs
and seven scalar equalities sampled from the symmetry of the left matrix. -/
theorem exclude (hh : 0 < horizon a b u v) (hd : 0 < d)
    (x₀ : skew (M a b u v p q d) 0 1 0 = 0)
    (x₁ : skew (M a b u v p q d) 0 1 1 = 0)
    (x₂ : skew (M a b u v p q d) 0 1 (-1) = 0)
    (y₀ : skew (M a b u v p q d) 0 2 0 = 0)
    (y₁ : skew (M a b u v p q d) 0 2 1 = 0)
    (z₀ : skew (M a b u v p q d) 1 2 0 = 0)
    (z₁ : skew (M a b u v p q d) 1 2 1 = 0)
    (hl : adaptedLastEntry leftBasis (boundaryNumerators (M a b u v p q d) 0).left < 0)
    (hs : adaptedLastEntry discBasis
      (boundaryNumerators (M a b u v p q d) (horizon a b u v)).disc < 0)
    (hr : 0 < adaptedLastEntry rightBasis
      (boundaryNumerators (M a b u v p q d) (horizon a b u v + d)).right)
    (hc : adaptedLastEntry discBasis
      (boundaryNumerators (M a b u v p q d) (horizon a b u v + d)).disc +
      adaptedLastEntry rightBasis
      (boundaryNumerators (M a b u v p q d) (horizon a b u v + d)).right = 0) : False := by
  rw [left_end] at hl
  rw [disc_start, neg_lt_zero] at hs
  rw [right_start] at hr
  rw [disc_end, right_start, sub_add_cancel, neg_eq_zero] at hc
  have e₁ := momentum₁ a b u v p q d
  rw [x₀, x₁, x₂, mul_zero, sub_zero, sub_zero] at e₁
  have e := (mul_eq_zero.mp e₁).resolve_left (by norm_num)
  have f := momentum₂ a b u v p q d
  rw [y₁, y₀, sub_zero] at f
  apply noBalance a b u v p q d _ hl
  refine ⟨hh, hd, hs, hr, e, f, ?_, ?_, hc⟩
  · rw [potential₀, e, f, y₀, z₁, z₀, x₁, x₀]
    ring
  · rw [potential₁, e, f, z₁, z₀]
    ring

theorem skew_zero {m : Moduli} (s : SymmetricBoundaryMatrix m) (i j : Fin 3) (k : ℝ) :
    skew m i j k = 0 := by
  apply sub_eq_zero.mpr
  exact congrArg (fun B : RodMatrix => B j i) (s k)

end Cert

/-- Exclude balanced boundary data for the spherical-horizon four-rod class. -/
theorem no_balanced_capped_moduli :
    ¬ ∃ m : Moduli, 0 < m.horizonLength ∧ 0 < m.axisLength ∧
      SymmetricBoundaryMatrix m ∧ BalancedResidues m := by
  rintro ⟨m, hh, hd, sym, signs⟩
  obtain ⟨a,b,u,v,p,q,d⟩ := m
  obtain ⟨hl, _, _, hs, _, hr, hc⟩ := signs
  have S := Cert.skew_zero sym
  exact Cert.exclude a b u v p q d hh hd (S 0 1 0) (S 0 1 1) (S 0 1 (-1))
    (S 0 2 0) (S 0 2 1) (S 1 2 0) (S 1 2 1) hl hs hr hc

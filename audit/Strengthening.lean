import Solution

/-!
## Two necessary signs suffice in the Physics Commons matrix model

Supplement to PC-003473. This file is checked separately from the submission.
The cubic and normal form are shared with PC3473.lean. We work directly with
the official matrix (through Cert.skew). No independent disc or right
symmetries are assumed. Residues in this file use the official coordinate k.
-/

namespace PC3473

/-- Cubic whose root makes the exceptional branch solve the weakened system. -/
def weakPoly (h d e : ℝ) : ℝ :=
  let R := 1+2*(h+d)-e
  e*(R^2-(h+2*d)^2+d*R)+h*(R-h-2*d)

set_option maxHeartbeats 1800000

/-- Normal form of all roots of the scalar problem with the left sign omitted. -/
structure Shape (a b u v p q d h e : ℝ) : Prop where
  he : 0 < e
  hr : e < 1+2*(h+d)
  root : weakPoly h d e = 0
  hu : u ≠ 0
  sq : u^2 = 1-h/e
  ua : u*a = 1+h+2*d
  ub : u*b = -(1+2*(h+d)-e)
  vb : v*b = -2*(h+d)
  up : u*p = -h/e
  qd : q = -d
  residue : (e-h)*leftNum b u v p q h = (e-h-1)*(d*e+h*(h+d)+h)

/-- Necessity of the normal form, directly from the seven scalar unknowns. -/
theorem normalForm (a b u v p q d h : ℝ) (s : Boundary a b u v p q d)
    (hh0 : horizon a b u v = h) : ∃ e : ℝ, Shape a b u v p q d h e := by
  have hh : 0 < h := hh0 ▸ s.hpos
  obtain ⟨e,g,R,t⟩ := reduce a b u v p q d h (h+d) s hh0.symm rfl
  have hg := forced a b u v p q d h (h+d) e g R hh s.dpos rfl t
  subst g
  have hR : R = 1+2*(h+d)-e := by linarith only [t.hR]
  have hx : u*a = 1+h+2*d := by linarith only [t.hx, hR]
  have hy : v*b = -2*(h+d) := by linarith only [t.hy, hR]
  have hm : u*b = -R := by linarith only [t.hm]
  have hw : u^2 = 1-h/e := by simpa using t.hw'
  have hz : u*p = -h/e := by simpa [neg_div] using t.hz
  have hq : q = -d := by simpa using t.hq
  have he := t.he
  have hroot : weakPoly h d e = 0 := by
    have hf := t.hf
    unfold ang at hf
    rw [hx, hy, hm, hw, hz, hR] at hf
    field_simp at hf
    unfold weakPoly
    linear_combination hf
  have bp : (e-h)*(b*p) = R*h := by
    calc
      _ = e*(u^2*(b*p)) := by rw [hw]; field_simp
      _ = e*((u*b)*(u*p)) := by ring
      _ = R*h := by rw [hm, hz]; field_simp
  have hl : (e-h)*leftNum b u v p q h = (e-h-1)*(d*e+h*(h+d)+h) := by
    unfold leftNum
    rw [hq]
    rw [hR] at bp hm
    linear_combination -(e-h)*(h+d)*hy + (e-h)*d*hm - bp
  have hu : u ≠ 0 := left_ne_zero_of_mul t.hne
  exact ⟨e, he, by linarith only [hR, t.hr], hroot, hu, hw, hx, hm.trans (congrArg Neg.neg hR),
    hy, hz, hq, hl⟩

end PC3473

namespace PC3473
set_option maxHeartbeats 1600000

/-- The parameter δ is confined to an interval of length d/6. -/
theorem defectData (a b u v p q d h : ℝ) (s : Boundary a b u v p q d)
    (hh0 : horizon a b u v = h) :
    ∃ δ : ℝ, 0 < δ ∧ 2*δ < d ∧ d < 3*δ ∧
       d*(h+2*d-δ)*(1+h+δ) = δ*((2*(h+2*d-δ)+δ)*(1+h+δ)+h) ∧
       (1+δ)*leftNum b u v p q h = δ*((h+d)*(1+δ)+h*(h+2*d-δ)) := by
  have hd := s.dpos
  have hh : 0 < h := hh0 ▸ s.hpos
  obtain ⟨e,x⟩ := normalForm a b u v p q d h s hh0
  let δ := e-h-1
  let R := h+2*d-δ
  have he := x.he
  have hR : 0 < R := by unfold R δ; linarith only [x.hr]
  have heq : e = 1+h+δ := by unfold δ; ring
  have eq : d*R*e = δ*((2*R+δ)*e+h) := by
    have t := x.root
    unfold weakPoly at t
    unfold R δ
    linear_combination t
  have hδ : 0 < δ := by
    have ht : 0 < 2*R+δ := by unfold R δ; linarith only [x.hr, hh, hd]
    have hp : 0 < d*R*e := by positivity
    rw [eq] at hp
    exact pos_of_mul_pos_left hp (by positivity)
  have small : 2*δ < d := by
    have eq' : (d-2*δ)*(R*e) = δ*(δ*e+h) := by linear_combination eq
    have hs : 0 < (d-2*δ)*(R*e) := by rw [eq']; positivity
    exact sub_pos.mp (pos_of_mul_pos_left hs (by positivity))
  have large : d < 3*δ := by
    have hx : h < (R-δ)*e := by
      have ht : h < R-δ := by unfold R; linarith only [small, hd]
      exact lt_trans ht (lt_mul_of_one_lt_right (lt_trans hh ht) (by linarith only [heq,hh,hδ]))
    have eq' : (3*δ-d)*(R*e) = δ*((R-δ)*e-h) := by linear_combination -eq
    have hs : 0 < (3*δ-d)*(R*e) := by rw [eq']; exact mul_pos hδ (sub_pos.mpr hx)
    exact sub_pos.mp (pos_of_mul_pos_left hs (by positivity))
  refine ⟨δ,hδ,small,large,?_,?_⟩
  · rw [← heq]
    exact eq
  · unfold δ
    linear_combination x.residue

/-- Uniform gap in the left regularity condition.
    Since L = 2h(h+d) r_L^+, this states r_L^+ > d/(6h). -/
theorem leftGap (a b u v p q d h : ℝ) (s : Boundary a b u v p q d)
    (hh0 : horizon a b u v = h) :
    1/3 * d*(h+d) < leftNum b u v p q h := by
  have hd := s.dpos
  have hh : 0 < h := hh0 ▸ s.hpos
  obtain ⟨δ,hδ,hsmall,hlarge,_,hl⟩ := defectData a b u v p q d h s hh0
  have hR : 0 < h+2*d-δ := by linarith only [hh,hd,hsmall]
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 1+δ by positivity)
  rw [hl]
  have hex : 0 < δ*h*(h+2*d-δ) := by positivity
  have hp := mul_lt_mul_of_pos_right hlarge (show 0 < (h+d)*(1+δ) by positivity)
  linarith only [hex,hp]


end PC3473

open PC003473 PC3473
namespace Cert
variable (a b u v p q d h e : ℝ)
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

/-- The residue with respect to k, twice the residue with respect to ξ = k/2. -/
noncomputable def officialResidue (m : Moduli) : ℝ :=
  adaptedLastEntry leftBasis (boundaryNumerators m 0).left /
    (m.horizonLength * (m.horizonLength + m.axisLength))

theorem officialGap (s : Boundary a b u v p q d) :
    d / (3 * horizon a b u v) < officialResidue (M a b u v p q d) := by
  have hh := s.hpos
  have hd := s.dpos
  unfold officialResidue
  rw [left_end]
  change d / (3 * horizon a b u v) <
    leftNum b u v p q (horizon a b u v) / (horizon a b u v * (horizon a b u v + d))
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
  have ht := mul_lt_mul_of_pos_right (leftGap a b u v p q d _ s rfl) hh
  linarith only [ht]

theorem at_zero (hh : horizon a b u v = h) :
    skew (M a b u v p q d) 0 2 0 = -b*(h+d) - (v-p)*leftNum b u v p q h := by
  subst h
  simp only [skew, M, boundaryNumerators, transferNumerators, leftBasis, horizonBasis, rightBasis,
    discBasis, asymptoticMatrix, Moduli.horizonLength, Matrix.neg_apply, Matrix.transpose_apply,
    Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val, zero_mul, mul_zero,
    one_mul, mul_one, zero_add, add_zero, neg_mul, mul_neg, neg_neg, leftNum, horizon]
  ring

theorem slope (r : ℝ) :
    skew (M a b u v p q d) 0 2 r - skew (M a b u v p q d) 0 2 0 =
      r * (b+p-(1-u*a)*(v-p)+q*(u-p)) := by
  simp only [skew, M, boundaryNumerators, transferNumerators, leftBasis, horizonBasis, rightBasis,
    discBasis, asymptoticMatrix, Moduli.horizonLength, Matrix.neg_apply, Matrix.transpose_apply,
    Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val, zero_mul, mul_zero,
    one_mul, mul_one, zero_add, add_zero, neg_mul, mul_neg, neg_neg]
  ring

theorem left_constant (hh : horizon a b u v = h) (s : Shape a b u v p q d h e) :
    e*(e-h)*(u * (skew (M a b u v p q d) 0 2 0)) =
    d^2*e*(e-h)+2*d*e*h+h^2*(h+1) := by
  let R := 1+2*(h+d)-e
  have hr : 0 < R := sub_pos.mpr s.hr
  have he := s.he
  have uv : R*e*(u*(v-p)) = 2*(h+d)*(e-h) + R*h := by
    calc
      _ = -e*(u^2*(v*b)) - R*(e*(u*p)) := by
        dsimp only [R]
        linear_combination e*u*v*s.ub
      _ = _ := by rw [s.sq, s.vb, s.up]; field_simp; ring
  rw [at_zero a b u v p q d h hh]
  apply mul_left_cancel₀ hr.ne'
  have root := s.root
  unfold weakPoly at root
  dsimp only [R] at uv ⊢
  linear_combination
    -(1+2*(h+d)-e)*e*(e-h)*(h+d)*s.ub -
    (e-h)*leftNum b u v p q h*uv -
    (2*(h+d)*(e-h)+(1+2*(h+d)-e)*h)*s.residue +
    (h+d)*(e-h)*root

/-- The 02 symmetry fails uniformly, including at the poles when evaluated
    by polynomial continuation. Here u is the first angular velocity. -/
theorem left_gap (s : Boundary a b u v p q d) (r : ℝ) :
    d^2 < u*(skew (M a b u v p q d) 0 2 r) := by
  let h := horizon a b u v
  obtain ⟨e, sh⟩ := normalForm a b u v p q d h s rfl
  have hh : 0 < h := s.hpos
  have hd := s.dpos
  have he := sh.he
  have hu := sh.hu
  have ht : 0 < e-h := by
    have eq : e - h = e*u^2 := by rw [sh.sq]; field_simp
    rw [eq]
    positivity
  have t := slope a b u v p q d r
  rw [s.E2, mul_zero, sub_eq_zero] at t
  rw [t]
  apply lt_of_mul_lt_mul_left _ (mul_pos he ht).le
  rw [left_constant a b u v p q d h e rfl sh]
  have pos : 0 < 2*d*e*h+h^2*(h+1) := by positivity
  linarith only [pos]

/-- The same seven finite equalities in Solution, with just the D- and R- signs. -/
theorem exclude_two (hh : 0 < horizon a b u v) (hd : 0 < d)
    (x₀ : skew (M a b u v p q d) 0 1 0 = 0)
    (x₁ : skew (M a b u v p q d) 0 1 1 = 0)
    (x₂ : skew (M a b u v p q d) 0 1 (-1) = 0)
    (y₀ : skew (M a b u v p q d) 0 2 0 = 0)
    (y₁ : skew (M a b u v p q d) 0 2 1 = 0)
    (z₀ : skew (M a b u v p q d) 1 2 0 = 0)
    (z₁ : skew (M a b u v p q d) 1 2 1 = 0)
    (hs : adaptedLastEntry discBasis
      (boundaryNumerators (M a b u v p q d) (horizon a b u v)).disc < 0)
    (hr : 0 < adaptedLastEntry rightBasis
      (boundaryNumerators (M a b u v p q d) (horizon a b u v + d)).right)
    (hc : adaptedLastEntry discBasis
      (boundaryNumerators (M a b u v p q d) (horizon a b u v + d)).disc +
      adaptedLastEntry rightBasis
      (boundaryNumerators (M a b u v p q d) (horizon a b u v + d)).right = 0) : False := by
  rw [disc_start, neg_lt_zero] at hs
  rw [right_start] at hr
  rw [disc_end, right_start, sub_add_cancel, neg_eq_zero] at hc
  have e₁ := momentum₁ a b u v p q d
  rw [x₀, x₁, x₂, mul_zero, sub_zero, sub_zero] at e₁
  have e := (mul_eq_zero.mp e₁).resolve_left (by norm_num)
  have f := momentum₂ a b u v p q d
  rw [y₁, y₀, sub_zero] at f
  suffices s : Boundary a b u v p q d by
    have gap := left_gap a b u v p q d s 0
    rw [y₀, mul_zero] at gap
    exact (sq_nonneg d).not_gt gap
  refine ⟨hh, hd, hs, hr, e, f, ?_, ?_, hc⟩
  · rw [potential₀, e, f, y₀, z₁, z₀, x₁, x₀]
    ring
  · rw [potential₁, e, f, z₁, z₀]
    ring

/-- Direct version with the moduli and numerators from Challenge. -/
theorem no_balance_two (m : Moduli)
    (hh : 0 < m.horizonLength) (hd : 0 < m.axisLength)
    (sym : SymmetricBoundaryMatrix m)
    (hs : adaptedLastEntry discBasis (boundaryNumerators m m.horizonLength).disc < 0)
    (hr : 0 < adaptedLastEntry rightBasis
      (boundaryNumerators m (m.horizonLength + m.axisLength)).right)
    (hc : adaptedLastEntry discBasis
      (boundaryNumerators m (m.horizonLength + m.axisLength)).disc +
      adaptedLastEntry rightBasis
      (boundaryNumerators m (m.horizonLength + m.axisLength)).right = 0) : False := by
  obtain ⟨a,b,u,v,p,q,d⟩ := m
  have S := skew_zero sym
  exact exclude_two a b u v p q d hh hd (S 0 1 0) (S 0 1 1) (S 0 1 (-1))
    (S 0 2 0) (S 0 2 1) (S 1 2 0) (S 1 2 1) hs hr hc

end Cert

#print axioms Cert.officialGap
#print axioms Cert.left_gap
#print axioms Cert.exclude_two
#print axioms Cert.no_balance_two

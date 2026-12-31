import Init

namespace BallCdf

/-- Polynomial evaluation helper for integer coefficients (constant term first). -/
def evalPoly (cs : List Int) (x : Int) : Int :=
  match cs with
  | [] => 0
  | c :: rest => c + x * evalPoly rest x

/-- Formal derivative of a polynomial with constant term first. -/
def deriv (cs : List Int) : List Int :=
  let rec go (k : Nat) : List Int → List Int
    | [] => []
    | c :: rest => ((k : Int) * c) :: go (k + 1) rest
  match cs with
  | [] => []
  | _ :: rest => go 1 rest

/-- Exact integer-scaled polynomial coefficients of C_15(a) (odd powers a^{2i+1}). -/
def coef15 : List Int :=
  [45045, -105105, 189189, -225225, 175175, -85995, 24255, -3003]

def full15 : List Int :=
  [0, 45045, 0, -105105, 0, 189189, 0, -225225, 0, 175175, 0, -85995, 0, 24255, 0, -3003]

def target15 : List Int :=
  [45045, 0, -315315, 0, 945945, 0, -1576575, 0, 1576575, 0, -945945, 0, 315315, 0, -45045]

theorem cdf15_deriv : deriv full15 = target15 := by decide

theorem cdf15_norm : coef15.foldl (· + ·) 0 = 14336 := by decide

/-- Exact integer-scaled antiderivative of P_11(y^2) = (1-y^2)^6 * T_5(y^2). -/
def den14 : Int := 2595989760

def p11Full : List Int :=
  [2595989760, 0, -16873933440, 0, 46403316960, 0, -69604975440, 0, 60904353510, 0,
   -30452176755, 0, 7666282260, 0, -821387385, 0, 547591590, 0, -618575685, 0,
   324498720, 0, -70984095]

def p11IntFull : List Int :=
  [0, 2595989760, 0, -5624644480, 0, 9280663392, 0, -9943567920, 0, 6767150390, 0,
   -2768379705, 0, 589714020, 0, -54759159, 0, 32211270, 0, -32556615, 0,
   15452320, 0, -3086265]

theorem p11_deriv : deriv p11IntFull = p11Full := by decide

/-- T_5(u) = 1 - u/2 - u^2/8 - u^3/16 - 5u^4/128 - 7u^5/256, scaled by 256. -/
def t5Scaled (u d : Int) : Int :=
  256 * d^5 - 128 * u * d^4 - 32 * u^2 * d^3 - 16 * u^3 * d^2 - 10 * u^4 * d - 7 * u^5

private theorem pow_nonneg_int {x : Int} (hx : 0 ≤ x) (n : Nat) : 0 ≤ x^n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Int.pow_succ]
    exact Int.mul_nonneg ih hx

private theorem pow_pos_int {x : Int} (hx : 0 < x) (n : Nat) : 0 < x^n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Int.pow_succ]
    exact Int.mul_pos ih hx

private theorem pow_le_pow_int {u d : Int} (h0 : 0 ≤ u) (h1 : u ≤ d) (n : Nat) : u^n ≤ d^n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Int.pow_succ, Int.pow_succ]
    exact Int.mul_le_mul ih h1 h0 (pow_nonneg_int (Int.le_trans h0 h1) k)

/-- For all rationals 0 <= u/d <= 1 (with d > 0), T_5(u/d) > 0. -/
theorem t5_pos (u d : Int) (hd : 0 < d) (h0 : 0 ≤ u) (h1 : u ≤ d) :
    0 < t5Scaled u d := by
  have hd_nn : 0 ≤ d := Int.le_of_lt hd
  have le_pow (k : Nat) (hk : k ≤ 5) : u^k * d^(5 - k) ≤ d^5 := by
    have hpow := Int.mul_le_mul_of_nonneg_right (pow_le_pow_int h0 h1 k) (pow_nonneg_int hd_nn (5 - k))
    rw [← Int.pow_add, show k + (5 - k) = 5 by omega] at hpow
    exact hpow
  have p1 := le_pow 1 (by decide)
  have p2 := le_pow 2 (by decide)
  have p3 := le_pow 3 (by decide)
  have p4 := le_pow 4 (by decide)
  have p5 : u^5 ≤ d^5 := pow_le_pow_int h0 h1 5
  have hd5 : 0 < d^5 := pow_pos_int hd 5
  simp only [Nat.reduceSub, Int.pow_one] at p1 p2 p3 p4
  unfold t5Scaled
  grind

/-- Exact algebraic certificate: T_5(u/d)^2 >= 1 - u/d for all u >= 0, d >= 0.
    The difference factors as u^6 * (positive-coefficient polynomial in u, d). -/
theorem t5_sq_ge (u d : Int) (h0 : 0 ≤ u) (hd : 0 ≤ d) :
    (d - u) * 65536 * d^9 ≤ (t5Scaled u d)^2 := by
  have diff : (t5Scaled u d)^2 - (d - u) * 65536 * d^9 =
      u^6 * (2688 * d^4 + 768 * u * d^3 + 324 * u^2 * d^2 + 140 * u^3 * d + 49 * u^4) := by
    unfold t5Scaled
    grind
  have t0 : 0 ≤ 2688 * d^4 := Int.mul_nonneg (by decide) (pow_nonneg_int hd 4)
  have t1 : 0 ≤ 768 * u * d^3 :=
    Int.mul_nonneg (Int.mul_nonneg (by decide) h0) (pow_nonneg_int hd 3)
  have t2 : 0 ≤ 324 * u^2 * d^2 :=
    Int.mul_nonneg (Int.mul_nonneg (by decide) (pow_nonneg_int h0 2)) (pow_nonneg_int hd 2)
  have t3 : 0 ≤ 140 * u^3 * d :=
    Int.mul_nonneg (Int.mul_nonneg (by decide) (pow_nonneg_int h0 3)) hd
  have t4 : 0 ≤ 49 * u^4 := Int.mul_nonneg (by decide) (pow_nonneg_int h0 4)
  have hpos : 0 ≤ u^6 * (2688 * d^4 + 768 * u * d^3 + 324 * u^2 * d^2 + 140 * u^3 * d + 49 * u^4) :=
    Int.mul_nonneg (pow_nonneg_int h0 6) (by omega)
  omega

/-- g(u) = u - u^3/6 + u^5/120 has g'(u) = 1 - u^2/2 + u^4/24 > 0 on [0, 1]. -/
theorem sin_taylor_deriv_pos (u d : Int) (hd : 0 < d) (h0 : 0 ≤ u) (h1 : u ≤ d) :
    0 < 24 * d^4 - 12 * u^2 * d^2 + u^4 := by
  have hd_nn : 0 ≤ d := Int.le_of_lt hd
  have h2d : u^2 * d^2 ≤ d^4 := by
    have a := Int.mul_le_mul_of_nonneg_right (pow_le_pow_int h0 h1 2) (pow_nonneg_int hd_nn 2)
    rw [← Int.pow_add] at a
    exact a
  have hd4 : 0 < d^4 := pow_pos_int hd 4
  have hu4 : 0 ≤ u^4 := pow_nonneg_int h0 4
  grind

/-- h(v) = 1 - v^2/2 + v^4/24 has h'(v) = -v*(6*d^2 - v^2)/(6*d^3) <= 0 on [0, 1]. -/
theorem cos_taylor_deriv_nonpos (v d : Int) (h0 : 0 ≤ v) (h1 : v ≤ d) :
    0 ≤ v * (6 * d^2 - v^2) := by
  have hd_nn : 0 ≤ d := Int.le_trans h0 h1
  have h2 : v^2 ≤ d^2 := pow_le_pow_int h0 h1 2
  have hd2 : 0 ≤ d^2 := pow_nonneg_int hd_nn 2
  exact Int.mul_nonneg h0 (by omega)

/-- Dalzell exact polynomial identity:
    x^8 * (1 - x)^8 * (25 + 816 * x^2) = (1 + x^2) * dalzellQ(x) - 12656. -/
def dalzellQ : List Int :=
  [12656, 0, -12656, 0, 12656, 0, -12656, 0, 12681, -200, -11165, -7728, 35763, -39368, 22057, -6528, 816]

theorem dalzell_identity (x : Int) :
    x^8 * (1 - x)^8 * (25 + 816 * x^2) = (1 + x^2) * evalPoly dalzellQ x - 12656 := by
  simp only [dalzellQ, evalPoly]
  grind

def intZeroToOneScaled (lcmDen : Nat) (cs : List Int) : Int :=
  let rec go (k : Nat) : List Int → Int
    | [] => 0
    | c :: rest => c * (lcmDen / k : Nat) + go (k + 1) rest
  go 1 cs

theorem dalzell_int_q :
    intZeroToOneScaled 12252240 dalzellQ = 9940 * 12252240 ∧ 3164 * 355 = 113 * 9940 := by
  decide

/-- Upper bound on (355/113 - pi) from 1/(1+x^2) <= 1 gives pi > 3141592/1000000. -/
theorem dalzell_pi_lo :
    3141592 * (113 * 2630555928) < 355 * (1000000 * 2630555928) - 911 * (113 * 1000000) := by
  decide

#print axioms cdf15_deriv
#print axioms p11_deriv
#print axioms t5_pos
#print axioms t5_sq_ge
#print axioms sin_taylor_deriv_pos
#print axioms cos_taylor_deriv_nonpos
#print axioms dalzell_identity
#print axioms dalzell_int_q
#print axioms dalzell_pi_lo
end BallCdf

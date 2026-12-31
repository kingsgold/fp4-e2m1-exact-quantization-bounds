import Init

namespace SignedL4

/-- Exact recursive 1st, 2nd, 3rd, 4th moment sums over all 2^|ws| sign choices in {±1}^|ws|. -/
def sumS2 : List Int → Int
  | [] => 0
  | w :: ws => w * w + sumS2 ws

def sumS4 : List Int → Int
  | [] => 0
  | w :: ws => w * w * w * w + sumS4 ws

def walshSum1 (acc : Int) : List Int → Int
  | [] => acc
  | w :: ws => walshSum1 (acc + w) ws + walshSum1 (acc - w) ws

def walshSum2 (acc : Int) : List Int → Int
  | [] => acc * acc
  | w :: ws => walshSum2 (acc + w) ws + walshSum2 (acc - w) ws

def walshSum3 (acc : Int) : List Int → Int
  | [] => acc * acc * acc
  | w :: ws => walshSum3 (acc + w) ws + walshSum3 (acc - w) ws

def walshSum4 (acc : Int) : List Int → Int
  | [] => acc * acc * acc * acc
  | w :: ws => walshSum4 (acc + w) ws + walshSum4 (acc - w) ws

theorem walshSum1_eq (acc : Int) (ws : List Int) :
    walshSum1 acc ws = (2 : Int)^ws.length * acc := by
  induction ws generalizing acc with
  | nil => simp [walshSum1]
  | cons w ws ih =>
    simp only [walshSum1, List.length_cons, Int.pow_succ, ih]
    grind

theorem walshSum2_eq (acc : Int) (ws : List Int) :
    walshSum2 acc ws = (2 : Int)^ws.length * (acc * acc + sumS2 ws) := by
  induction ws generalizing acc with
  | nil => simp [walshSum2, sumS2]
  | cons w ws ih =>
    simp only [walshSum2, sumS2, List.length_cons, Int.pow_succ, ih]
    grind

theorem walshSum3_eq (acc : Int) (ws : List Int) :
    walshSum3 acc ws = (2 : Int)^ws.length * (acc * acc * acc + 3 * acc * sumS2 ws) := by
  induction ws generalizing acc with
  | nil => simp [walshSum3, sumS2]
  | cons w ws ih =>
    simp only [walshSum3, sumS2, List.length_cons, Int.pow_succ, ih]
    grind

/-- Exact algebraic 4th-moment Walsh-sign identity for ALL integer vectors (zero enumeration!). -/
theorem walshSum4_eq (acc : Int) (ws : List Int) :
    walshSum4 acc ws = (2 : Int)^ws.length *
      (acc^4 + 6 * acc^2 * sumS2 ws + 3 * (sumS2 ws)^2 - 2 * sumS4 ws) := by
  induction ws generalizing acc with
  | nil => simp [walshSum4, sumS2, sumS4]; grind
  | cons w ws ih =>
    simp only [walshSum4, sumS2, sumS4, List.length_cons, Int.pow_succ, ih]
    grind

theorem walshSum4_zero (ws : List Int) :
    walshSum4 0 ws = (2 : Int)^ws.length * (3 * (sumS2 ws)^2 - 2 * sumS4 ws) := by
  have h := walshSum4_eq 0 ws
  grind

/-- Abstract pigeonhole over 2^k sign choices (no 2^16 list allocation). -/
def sumSigns : Nat → (List Int → Int) → Int
  | 0, f => f []
  | k + 1, f => sumSigns k (fun s => f (1 :: s)) + sumSigns k (fun s => f (-1 :: s))

theorem exists_sign_le_avg (k : Nat) (f : List Int → Int) (avg : Int)
    (h : sumSigns k f ≤ (2 : Int)^k * avg) :
    ∃ s : List Int, s.length = k ∧ (∀ e ∈ s, e = 1 ∨ e = -1) ∧ f s ≤ avg := by
  induction k generalizing f with
  | zero => exact ⟨[], rfl, by simp, by simpa [sumSigns] using h⟩
  | succ k ih =>
    simp only [sumSigns, Int.pow_succ] at h
    by_cases h1 : sumSigns k (fun s => f (1 :: s)) ≤ (2 : Int)^k * avg
    · obtain ⟨s, hl, hs, hf⟩ := ih (fun s => f (1 :: s)) h1
      exact ⟨1 :: s, by simp [hl], fun e he => by
        rcases List.mem_cons.mp he with rfl | hm; exact Or.inl rfl; exact hs e hm, hf⟩
    · have h2 : sumSigns k (fun s => f (-1 :: s)) ≤ (2 : Int)^k * avg := by grind
      obtain ⟨s, hl, hs, hf⟩ := ih (fun s => f (-1 :: s)) h2
      exact ⟨-1 :: s, by simp [hl], fun e he => by
        rcases List.mem_cons.mp he with rfl | hm; exact Or.inr rfl; exact hs e hm, hf⟩

/-- L4 uncertainty implies S4 <= S2^2 / 6 for at least one branch in {I, H16 D},
    and Cauchy-Schwarz on 15 tails implies 3 * S2 >= 8 * M^2 (R >= 8/3). -/
theorem l4_branch_choice (s2 s4 s4h : Int) (_hs2 : 0 ≤ s2)
    (havg : 256 * s4h ≤ 16 * (3 * s2^2 - 2 * s4)) :
    6 * s4 ≤ s2^2 ∨ 6 * s4h ≤ s2^2 := by
  by_cases h : 6 * s4 ≤ s2^2
  · exact Or.inl h
  · right; grind

theorem l4_implies_R_ge_8_3 (m2 T s4t : Int) (hm2 : 0 ≤ m2) (hT : 0 ≤ T)
    (hcs : T^2 ≤ 15 * s4t) (hl4 : 6 * (m2^2 + s4t) ≤ (m2 + T)^2) :
    8 * m2 ≤ 3 * (m2 + T) := by
  have hm : 0 ≤ 3 * T^2 + 10 * m2 * T - 25 * m2^2 := by grind
  have hfac : (3 * T - 5 * m2) * (T + 5 * m2) = 3 * T^2 + 10 * m2 * T - 25 * m2^2 := by grind
  by_cases hzero : T + 5 * m2 = 0
  · omega
  · have hp : 0 < T + 5 * m2 := by omega
    have hge : 0 ≤ 3 * T - 5 * m2 :=
      Classical.byContradiction fun hn => by
        have := Int.mul_neg_of_neg_of_pos (show 3 * T - 5 * m2 < 0 by omega) hp
        omega
    omega

/-- Exact degree-4 Bernstein positivity lemma for ALL real/rational x in [l, r] (d > 0). -/
def bern4 (b0 b1 b2 b3 b4 u v : Int) : Int :=
  b0 * v^4 + 4 * b1 * u * v^3 + 6 * b2 * u^2 * v^2 + 4 * b3 * u^3 * v + b4 * u^4

private theorem pow_nn {x : Int} (hx : 0 ≤ x) (n : Nat) : 0 ≤ x^n := by
  induction n with
  | zero => simp
  | succ k ih => rw [Int.pow_succ]; exact Int.mul_nonneg ih hx

theorem bern4_nonneg (b0 b1 b2 b3 b4 u v : Int)
    (h0 : 0 ≤ b0) (h1 : 0 ≤ b1) (h2 : 0 ≤ b2) (h3 : 0 ≤ b3) (h4 : 0 ≤ b4)
    (hu : 0 ≤ u) (hv : 0 ≤ v) : 0 ≤ bern4 b0 b1 b2 b3 b4 u v := by
  unfold bern4
  have t0 := Int.mul_nonneg h0 (pow_nn hv 4)
  have t1 := Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by decide : (0 : Int) ≤ 4) h1) hu) (pow_nn hv 3)
  have t2 := Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by decide : (0 : Int) ≤ 6) h2) (pow_nn hu 2)) (pow_nn hv 2)
  have t3 := Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by decide : (0 : Int) ≤ 4) h3) (pow_nn hu 3)) hv
  have t4 := Int.mul_nonneg h4 (pow_nn hu 4)
  omega

/-- Exact algebraic equivalence between quartic P(x) = mu*x^4 + A*x^2 + B*x + D0
    and its scaled Bernstein form on [l*d, r*d]. -/
def poly4 (mu A B D0 d x : Int) : Int :=
  mu * x^4 + A * d^2 * x^2 + B * d^3 * x + D0 * d^4

theorem bern4_eval_eq (mu A B D0 l r d x : Int) :
    let h := r - l
    let c0 := mu * l^4 + A * l^2 + B * l + D0
    let c1 := (4 * mu * l^3 + 2 * A * l + B) * h
    let c2 := (6 * mu * l^2 + A) * h^2
    let c3 := 4 * mu * l * h^3
    let c4 := mu * h^4
    let b0 := 12 * c0
    let b1 := 12 * c0 + 3 * c1
    let b2 := 12 * c0 + 6 * c1 + 2 * c2
    let b3 := 12 * c0 + 9 * c1 + 6 * c2 + 3 * c3
    let b4 := 12 * c0 + 12 * c1 + 12 * c2 + 12 * c3 + 12 * c4
    12 * h^4 * poly4 mu A B D0 d x = bern4 b0 b1 b2 b3 b4 (x - l * d) (r * d - x) := by
  dsimp only
  unfold poly4 bern4
  grind

def digit (k : Nat) : Int :=
  match k with
  | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 6 | 6 => 8 | 7 => 12
  | _ => 0

def bern4OK (mu A B D0 l r : Int) : Bool :=
  let h := r - l
  let c0 := mu * l^4 + A * l^2 + B * l + D0
  let c1 := (4 * mu * l^3 + 2 * A * l + B) * h
  let c2 := (6 * mu * l^2 + A) * h^2
  let c3 := 4 * mu * l * h^3
  let c4 := mu * h^4
  let b0 := 12 * c0
  let b1 := 12 * c0 + 3 * c1
  let b2 := 12 * c0 + 6 * c1 + 2 * c2
  let b3 := 12 * c0 + 9 * c1 + 6 * c2 + 3 * c3
  let b4 := 12 * c0 + 12 * c1 + 12 * c2 + 12 * c3 + 12 * c4
  decide (l < r ∧ 0 ≤ b0 ∧ 0 ≤ b1 ∧ 0 ≤ b2 ∧ 0 ≤ b3 ∧ 0 ≤ b4)

theorem bern4OK_sound (mu A B D0 l r d x : Int) (_hd : 0 < d)
    (hl : l * d ≤ x) (hr : x ≤ r * d) (ok : bern4OK mu A B D0 l r = true) :
    0 ≤ poly4 mu A B D0 d x := by
  simp only [bern4OK, decide_eq_true_eq] at ok
  obtain ⟨hlr, h0, h1, h2, h3, h4⟩ := ok
  have hnn := bern4_nonneg _ _ _ _ _ (x - l * d) (r * d - x) h0 h1 h2 h3 h4 (by omega) (by omega)
  rw [← bern4_eval_eq mu A B D0 l r d x] at hnn
  have hp : 0 < 12 * (r - l)^4 :=
    Int.mul_pos (by decide) (by
      have hrp : 0 < r - l := by omega
      have h2 := Int.mul_pos hrp hrp
      have h4 := Int.mul_pos h2 h2
      grind)
  exact Int.nonneg_of_mul_nonneg_right hnn hp

def Bcoef (sc : List (Int × Int)) (bits : Nat) (scaleB : Int) : Int :=
  match sc with
  | [] => 0
  | (lu, w) :: rs => w * 2 * lu * digit (bits % 8) * scaleB + Bcoef rs (bits / 8) scaleB

def D0offset (sc : List (Int × Int)) (bits : Nat) (scaleD : Int) : Int :=
  match sc with
  | [] => 0
  | (lu, w) :: rs => w * (lu * digit (bits % 8))^2 * scaleD + D0offset rs (bits / 8) scaleD

def coversB4 (sc : List (Int × Int)) (mu A cTail scaleB scaleD hi : Int) :
    Int → List (Int × Nat) → Bool
  | _, [] => false
  | lo, (r, bits) :: rest =>
    bern4OK mu A (Bcoef sc bits scaleB) (cTail - D0offset sc bits scaleD) lo r &&
    (decide (r = hi) || coversB4 sc mu A cTail scaleB scaleD hi r rest)

/-- Sum of w_k * err_k over valid packed code choice bits is >= sum w_k * best_k. -/
def chosenTail (sc : List (Int × Int)) (bits : Nat) (scaleD d x : Int) : Int :=
  match sc with
  | [] => 0
  | (lu, w) :: rs =>
    w * (x - d * lu * digit (bits % 8))^2 * scaleD + chosenTail rs (bits / 8) scaleD d x

theorem coversB4_sound (sc : List (Int × Int)) (mu A cTail scaleB scaleD hi : Int)
    (lo d x : Int) (ps : List (Int × Nat)) (hd : 0 < d)
    (hl : lo * d ≤ x) (hh : x ≤ hi * d)
    (ok : coversB4 sc mu A cTail scaleB scaleD hi lo ps = true) :
    ∃ bits : Nat, 0 ≤ poly4 mu A (Bcoef sc bits scaleB) (cTail - D0offset sc bits scaleD) d x := by
  induction ps generalizing lo with
  | nil => simp [coversB4] at ok
  | cons p rest ih =>
    obtain ⟨r, bits⟩ := p
    simp only [coversB4, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ok
    obtain ⟨hok, next⟩ := ok
    by_cases hx : x ≤ r * d
    · exact ⟨bits, bern4OK_sound _ _ _ _ lo r d x hd hl hx hok⟩
    · rcases next with rfl | more
      · exact False.elim (hx hh)
      · exact ih r (by omega) more

#print axioms walshSum4_eq
#print axioms walshSum4_zero
#print axioms exists_sign_le_avg
#print axioms l4_branch_choice
#print axioms l4_implies_R_ge_8_3
#print axioms bern4_nonneg
#print axioms bern4_eval_eq
#print axioms bern4OK_sound
#print axioms coversB4_sound
end SignedL4

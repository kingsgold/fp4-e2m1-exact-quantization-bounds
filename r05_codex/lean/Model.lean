import Init
namespace FP4

-- Coordinates are nonnegative magnitudes in units of 1/(2048*d).
-- scale512 b = 512 times a nonnegative E4M3 scale.
def scale512 (b : Nat) : Nat :=
  if b < 8 then b else (8 + b%8) * 2^(b/8-1)

def level (b j : Nat) : Int := ↑(2 * scale512 b * j)
def err (d x y : Int) : Int := 887 * (x-d*y)^2 - 23*x^2

def best (b : Nat) (d x : Int) : Int :=
  let f := fun j => err d x (level b j)
  min (min (min (f 0) (f 1)) (min (f 2) (f 3)))
      (min (min (f 4) (f 6)) (min (f 8) (f 12)))

def digit (k : Nat) : Nat :=
  match k with
  | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 6 | 6 => 8 | 7 => 12
  | _ => 0

theorem best_le (b k : Nat) (d x : Int) :
    best b d x ≤ err d x (level b (digit k)) := by
  unfold best digit
  split
  · exact Int.le_trans (Int.min_le_left _ _) (Int.le_trans (Int.min_le_left _ _) (Int.min_le_right _ _))
  · exact Int.le_trans (Int.min_le_left _ _) (Int.le_trans (Int.min_le_right _ _) (Int.min_le_left _ _))
  · exact Int.le_trans (Int.min_le_left _ _) (Int.le_trans (Int.min_le_right _ _) (Int.min_le_right _ _))
  · exact Int.le_trans (Int.min_le_right _ _) (Int.le_trans (Int.min_le_left _ _) (Int.min_le_left _ _))
  · exact Int.le_trans (Int.min_le_right _ _) (Int.le_trans (Int.min_le_left _ _) (Int.min_le_right _ _))
  · exact Int.le_trans (Int.min_le_right _ _) (Int.le_trans (Int.min_le_right _ _) (Int.min_le_left _ _))
  · exact Int.le_trans (Int.min_le_right _ _) (Int.le_trans (Int.min_le_right _ _) (Int.min_le_right _ _))
  · exact Int.le_trans (Int.min_le_left _ _) (Int.le_trans (Int.min_le_left _ _) (Int.min_le_left _ _))

def sumOn (f : Int → Int) : List Int → Int
  | [] => 0
  | x::xs => f x + sumOn f xs

def row (b : Nat) (d : Int) (xs : List Int) := sumOn (best b d) xs

abbrev Weights := List (Nat × Nat)

def mix (d x : Int) : Weights → Int
  | [] => 0
  | (b,w)::ws => (w : Int) * best b d x + mix d x ws

def priced (ws : Weights) (d x : Int) := mix d x ws

def bill (x : Int) : Weights → List Nat → Int
  | [], _ => 0
  | (b,w)::ws, js =>
    (w : Int) * err 1 x (level b (digit (js.headD 0))) + bill x ws js.tail

theorem secant (x y l r d : Int) (h : l*d ≤ x) (k : x ≤ r*d) :
    (r*d-l*d)*err d x y ≤
    (r*d-x)*d^2*err 1 l y + (x-l*d)*d^2*err 1 r y := by
  have hp := Int.mul_nonneg (Int.mul_nonneg (Int.sub_nonneg.mpr k)
    (Int.sub_nonneg.mpr h)) (Int.sub_nonneg.mpr (Int.le_trans h k))
  unfold err
  grind

theorem chord (x l r d : Int) (h : l*d ≤ x) (k : x ≤ r*d)
    (ws : Weights) (js : List Nat) :
    (r*d-l*d)*mix d x ws ≤
    (r*d-x)*d^2*bill l ws js + (x-l*d)*d^2*bill r ws js := by
  induction ws generalizing js with
  | nil => simp [mix,bill]
  | cons bw ws ih =>
    obtain ⟨b,w⟩ := bw
    have le := Int.mul_le_mul_of_nonneg_left (best_le b (js.headD 0) d x)
      (Int.sub_nonneg.mpr (Int.le_trans h k))
    have st := Int.mul_le_mul_of_nonneg_left (Int.le_trans le
      (secant x (level b (digit (js.headD 0))) l r d h k)) (Int.natCast_nonneg w)
    have t := ih js.tail
    simp only [bill,mix]
    grind

abbrev Pieces := List (Int × List Nat)

def covers (ws : Weights) (cap hi : Int) : Int → Pieces → Bool
  | _, [] => false
  | lo, (r,js)::rest =>
    decide (lo < r ∧ bill lo ws js ≤ cap ∧ bill r ws js ≤ cap) &&
      (decide (r = hi) || covers ws cap hi r rest)

theorem interval (d x cap lo hi : Int) (ws : Weights) (ps : Pieces)
    (hd : 0 < d) (hl : lo*d ≤ x) (hh : x ≤ hi*d)
    (ok : covers ws cap hi lo ps = true) : priced ws d x ≤ cap*d^2 := by
  induction ps generalizing lo with
  | nil => simp [covers] at ok
  | cons pair rest ih =>
    obtain ⟨r,js⟩ := pair
    simp only [covers, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨lr,lc,rc⟩,next⟩ := ok
    by_cases h : x ≤ r*d
    · have st := chord x lo r d hl h ws js
      have left := Int.mul_le_mul_of_nonneg_left lc
        (Int.mul_nonneg (Int.sub_nonneg.mpr h) (Int.sq_nonneg d))
      have right := Int.mul_le_mul_of_nonneg_left rc
        (Int.mul_nonneg (Int.sub_nonneg.mpr hl) (Int.sq_nonneg d))
      have pos := Int.sub_pos_of_lt (Int.mul_lt_mul_of_pos_right lr hd)
      apply Int.le_of_mul_le_mul_left _ pos
      unfold priced
      grind
    · rcases next with eq | more
      · subst r; exact False.elim (h hh)
      · exact ih r (by omega) more
end FP4

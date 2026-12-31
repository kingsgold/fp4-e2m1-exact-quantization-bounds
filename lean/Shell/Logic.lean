import Init

namespace Price

-- The absolute scale in units of 1/512, for unsigned finite E4M3.
def unit (b : Nat) : Int := ↑(if b < 8 then b else (8 + b%8)*2^(b/8-1) : Nat)
abbrev Choice := Nat × Int

-- A common denominator is left symbolic. Targets are in units of 1/1024.
def loss (x d : Int) (b : Nat) (j : Int) :=
  887 * (x-d*unit b*j)*(x-d*unit b*j) - 23*x*x

def valid (j : Int) := j ∈ ([0,1,2,3,4,6,8,12] : List Int)
instance (j : Int) : Decidable (valid j) := by unfold valid; infer_instance

def defect (x d : Int) (b : Nat) :=
  min (min (min (loss x d b 0) (loss x d b 1)) (min (loss x d b 2) (loss x d b 3)))
      (min (min (loss x d b 4) (loss x d b 6)) (min (loss x d b 8) (loss x d b 12)))

theorem one (x d : Int) (b : Nat) (j : Int) (ok : valid j) :
    defect x d b ≤ loss x d b j := by
  simp [valid] at ok
  unfold defect
  rcases ok with h|h|h|h|h|h|h|h <;> subst j <;> omega

def total (f : Int → Int) : List Int → Int
  | [] => 0
  | x::xs => f x + total f xs

def mix (f : Nat → Int) : List Choice → Int
  | [] => 0
  | (b,p)::ws => p * f b + mix f ws

def good (w : List Choice) := ∀ s ∈ w, s.1 < 127 ∧ 0 < s.2

def lane (w : List Choice) (d x : Int) := mix (defect x d) w

theorem swap (xs : List Int) (w : List Choice) (d : Int) :
    total (lane w d) xs = mix (fun b => total (fun x => defect x d b) xs) w := by
  induction xs with
  | nil =>
    induction w with
    | nil => rfl
    | cons a as ih =>
      rcases a with ⟨b,p⟩
      simp only [mix, total] at *
      omega
  | cons x xs ih =>
    rw [total,ih]
    unfold lane
    clear ih
    induction w with
    | nil => rfl
    | cons a as ih =>
      rcases a with ⟨b,p⟩
      simp only [mix, total] at *
      rw [Int.mul_add]
      omega

private theorem positive (f : Nat → Int) (w : List Choice)
    (g : good w) (h : ∀ b : Nat, b < 127 → 0 < f b) :
    0 ≤ mix f w := by
  induction w with
  | nil => exact Int.le_refl _
  | cons a as ih =>
    rcases a with ⟨b,p⟩
    have gh := g (b,p) (by simp)
    have z := ih (fun s ht => g s (by simp [ht]))
    exact Int.add_nonneg (Int.le_of_lt (Int.mul_pos gh.2 (h b gh.1))) z

theorem selector (xs : List Int) (w : List Choice) (d : Int) (g : good w) (ne : w ≠ [])
    (m : total (lane w d) xs ≤ 0) :
    ∃ b : Nat, b < 127 ∧ total (fun x => defect x d b) xs ≤ 0 := by
  rw [swap] at m
  apply Classical.byContradiction
  intro no
  let f := fun b => total (fun x => defect x d b) xs
  have h : ∀ b : Nat, b < 127 → 0 < f b := by
    intro b hb
    exact Int.lt_of_not_ge (fun bad => no ⟨b,hb,bad⟩)
  cases w with
  | nil => contradiction
  | cons a as =>
    rcases a with ⟨b,p⟩
    have gh := g (b,p) (by simp)
    have t := positive f as (fun s ht => g s (by simp [ht])) h
    have r : 0 < p*f b := Int.mul_pos gh.2 (h b gh.1)
    exact Int.not_le.mpr (Int.add_pos_of_pos_of_nonneg r t) m

theorem cap (xs : List Int) (f : Int → Int) (K : Int)
    (h : ∀ x ∈ xs, f x ≤ K) : total f xs ≤ xs.length*K := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    have u := h x (by simp)
    have v := ih (fun y hy => h y (by simp [hy]))
    rw [total,List.length_cons,Int.natCast_add,Int.natCast_one,Int.add_mul,Int.one_mul]
    omega

end Price

import Shell.Logic

namespace Price

-- A node gives one legal code per scale. This is an upper bound even
-- when the chosen code is not the nearest one.
def chosen (x d : Int) : List Choice → List Int → Int
  | (b,w)::bs, j::js => w*loss x d b j + chosen x d bs js
  | _,_ => 0

def aligned : List Choice → List Int → Prop
  | [], [] => True
  | (_,_)::bs, j::js => valid j ∧ aligned bs js
  | _,_ => False

theorem major (d x : Int) (w : List Choice) (js : List Int)
    (h : good w) (a : aligned w js) : lane w d x ≤ chosen x d w js := by
  induction w generalizing js with
  | nil => exact Int.le_refl _
  | cons pair bs ih =>
    cases js with
    | nil => simp [aligned] at a
    | cons j js =>
      rcases pair with ⟨b,p⟩
      have pos := (h (b,p) (by simp)).2
      have step := Int.mul_le_mul_of_nonneg_left (one x d b j a.1) (Int.le_of_lt pos)
      exact Int.add_le_add step (ih js (fun s hs => h s (by simp [hs])) a.2)

theorem line (a x b d j : Int) (i : Nat) (l : a ≤ x) (r : x ≤ b) :
    (b-a)*loss x d i j ≤ (b-x)*loss a d i j + (x-a)*loss b d i j := by
  have h := Int.mul_nonneg (show 0 ≤ b-x by omega) (show 0 ≤ x-a by omega)
  have t := Int.mul_nonneg (show 0 ≤ b-a by omega) h
  unfold loss
  grind

theorem secant (a x b d : Int) (w : List Choice) (js : List Int)
    (l : a ≤ x) (r : x ≤ b) (hw : good w) :
    (b-a)*chosen x d w js ≤
    (b-x)*chosen a d w js + (x-a)*chosen b d w js := by
  induction w generalizing js with
  | nil => simp [chosen]
  | cons pair ws ih =>
    rcases pair with ⟨i,p⟩
    cases js with
    | nil => simp [chosen]
    | cons j js =>
      have hp : 0 < p := (hw (i,p) (by simp)).2
      have u := Int.mul_le_mul_of_nonneg_left (line a x b d j i l r) (Int.le_of_lt hp)
      have v := ih js (fun s hs => hw _ (by simp [hs]))
      simp only [chosen]
      grind

theorem bound (a x b d K : Int) (w : List Choice) (js : List Int)
    (l : a ≤ x) (r : x ≤ b) (hw : good w) (ha : aligned w js)
    (left : chosen a d w js ≤ K) (right : chosen b d w js ≤ K) :
    lane w d x ≤ K := by
  apply Int.le_trans (major d x w js hw ha)
  by_cases h : a=b
  · have t : x=a := by omega
    rw [t]
    exact left
  have z := secant a x b d w js l r hw
  have u := Int.mul_le_mul_of_nonneg_left left (show 0 ≤ b-x by omega)
  have v := Int.mul_le_mul_of_nonneg_left right (show 0 ≤ x-a by omega)
  apply Classical.byContradiction
  intro no
  have p := Int.mul_pos (show 0 < b-a by omega) (show 0 < chosen x d w js-K by omega)
  grind

theorem scaled (a d : Int) (w : List Choice) (js : List Int) :
    chosen (a*d) d w js = chosen a 1 w js * (d*d) := by
  induction w generalizing js with
  | nil => simp [chosen]
  | cons pair bs ih =>
    rcases pair with ⟨b,p⟩
    cases js with
    | nil => simp [chosen]
    | cons j js =>
      simp only [chosen, ih, loss]
      grind

end Price

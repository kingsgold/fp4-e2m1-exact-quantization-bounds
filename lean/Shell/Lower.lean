import Shell.Logic

namespace Price

def err (b : Nat) (x j : Int) := (x-unit b*j)*(x-unit b*j)
def low (b : Nat) (x : Int) :=
  min (min (min (err b x 0) (err b x 1)) (min (err b x 2) (err b x 3)))
      (min (min (err b x 4) (err b x 6)) (min (err b x 8) (err b x 12)))

set_option maxRecDepth 3000 in
set_option maxHeartbeats 900000 in
theorem grid : ∀ b : Fin 127,
    1248256 ≤ low b.val 6848 + 15*low b.val 288 ∧
    (low b.val 6848 + 15*low b.val 288 = 1248256 ↔
       b.val = 56 ∨ b.val = 57 ∨ b.val = 65 ∨ b.val = 73) := by decide

private theorem minCode (x j : Int) (b : Nat) (hj : valid j) :
    low b x ≤ err b x j := by
  simp [valid] at hj
  unfold low
  rcases hj with h|h|h|h|h|h|h|h <;> subst j <;> omega

theorem signed (b : Nat) (x j : Int) (hx : 0 ≤ x) (hj : valid j ∨ valid (-j)) :
    low b x ≤ err b x j := by
  rcases hj with h|h
  · exact minCode x j b h
  have y := minCode x (-j) b h
  have u : 0 ≤ unit b := by unfold unit; omega
  have n : 0 ≤ -j := by
    simp [valid] at h
    omega
  have p := Int.mul_nonneg hx (Int.mul_nonneg u n)
  unfold err at *
  grind

theorem lower (b : Fin 127) (j : Int) (js : List Int) (n : js.length=15)
    (h : valid j ∨ valid (-j)) (hv : ∀ k ∈ js, valid k ∨ valid (-k)) :
    1248256 ≤ err b.val 6848 j + total (err b.val 288) js := by
  have a := (grid b).1
  have v := signed b.val 6848 j (by decide) h
  have w : (js.length : Int)*low b.val 288 ≤ total (err b.val 288) js := by
    clear n
    induction js with
    | nil => simp [total]
    | cons k ks ih =>
      have u := ih (fun y hy => hv y (by simp [hy]))
      have t := signed b.val 288 k (by decide) (hv k (by simp))
      rw [total,List.length_cons,Int.natCast_add,Int.natCast_one,Int.add_mul,Int.one_mul]
      omega
  rw [n] at w
  omega

theorem equality :
    err 56 6848 12 + 15*err 56 288 1 = 1248256 ∧
    err 57 6848 12 + 15*err 57 288 0 = 1248256 ∧
    887*1248256 = 23*(6848*6848+15*288*288) ∧ 23*5911 > 151*887 := by decide

end Price

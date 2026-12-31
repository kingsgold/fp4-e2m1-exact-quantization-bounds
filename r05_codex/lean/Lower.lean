import Model
namespace FP4
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def atWitness (b : Nat) : Int := best b 1 13696 + 15*best b 1 576

theorem scaleCheck : (List.range 127).all (fun b =>
    decide (0 ≤ atWitness b ∧
      (atWitness b = 0 ↔ b = 56 ∨ b = 57 ∨ b = 65 ∨ b = 73))) = true := by
  decide +kernel

theorem repeatSum (f : Int → Int) (x : Int) (n : Nat) :
    sumOn f (List.replicate n x) = n*f x := by
  induction n with
  | zero => simp [sumOn]
  | succ n ih =>
    rw [List.replicate_succ,sumOn,ih]
    simp only [Int.natCast_add,Int.natCast_one,Int.add_mul,Int.one_mul]
    omega

def witness : List Int := 13696 :: List.replicate 15 576

theorem hardware_lower (b : Nat) (hb : b < 127) :
    0 ≤ row b 1 witness ∧
    (row b 1 witness = 0 ↔ b = 56 ∨ b = 57 ∨ b = 65 ∨ b = 73) := by
  have h := List.all_eq_true.mp scaleCheck b (List.mem_range.mpr hb)
  have e : row b 1 witness = atWitness b := by
    unfold row witness
    rw [sumOn,repeatSum]
    rfl
  rw [e]
  exact of_decide_eq_true h

#print axioms hardware_lower
end FP4

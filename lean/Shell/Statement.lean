import Shell.Certificate
import Shell.Lower

namespace Price

def Realizes (x d : Int) (b : Nat) (y : Int) := ∃ j, valid j ∧ loss x d b j = y

private theorem bestOf (x d : Int) (b : Nat) (u v : Int)
    (hu : Realizes x d b u) (hv : Realizes x d b v) : Realizes x d b (min u v) := by
  by_cases h : u ≤ v
  · rwa [Int.min_eq_left h]
  · rwa [Int.min_eq_right (show v ≤ u by omega)]

theorem realized (x d : Int) (b : Nat) : Realizes x d b (defect x d b) := by
  unfold defect
  refine bestOf _ _ _ _ _ (bestOf _ _ _ _ _ (bestOf _ _ _ _ _ ?_ ?_) (bestOf _ _ _ _ _ ?_ ?_))
    (bestOf _ _ _ _ _ (bestOf _ _ _ _ _ ?_ ?_) (bestOf _ _ _ _ _ ?_ ?_))
  · exact ⟨0,by decide,rfl⟩
  · exact ⟨1,by decide,rfl⟩
  · exact ⟨2,by decide,rfl⟩
  · exact ⟨3,by decide,rfl⟩
  · exact ⟨4,by decide,rfl⟩
  · exact ⟨6,by decide,rfl⟩
  · exact ⟨8,by decide,rfl⟩
  · exact ⟨12,by decide,rfl⟩

def energy (v : List Int) := total (fun x => x*x) v

def sse (d : Int) (b : Nat) : List Int → List Int → Int
  | x::xs,j::js => (x-d*unit b*j)*(x-d*unit b*j) + sse d b xs js
  | _,_ => 0

theorem materialize (xs : List Int) (b : Nat) (d : Int) :
    ∃ js, js.length = xs.length ∧ (∀ j ∈ js, valid j) ∧
      887*sse d b xs js - 23*energy xs = total (fun x => defect x d b) xs := by
  induction xs with
  | nil => exact ⟨[],rfl,by simp,by simp [sse, energy, total]⟩
  | cons x xs ih =>
    obtain ⟨js,hj,hk,ht⟩ := ih
    obtain ⟨j,v,u⟩ := realized x d b
    refine ⟨j::js,by simp [hj],?_,?_⟩
    · intro k h
      rcases List.mem_cons.mp h with rfl|hm
      · exact v
      · exact hk k hm
    · simp only [sse,energy,total] at *
      unfold loss at u
      grind

/-- Every rational magnitude row; d is an arbitrary common denominator multiplier.
    The distinguished maximum occupies the first slot, without loss by permutation. -/
theorem finiteUpper (d m : Int) (xs : List Int) (hd : 0 < d) (n : xs.length=15)
    (l : 4096*d ≤ m) (u : m ≤ 8192*d) (t : ∀ y ∈ xs, 0 ≤ y ∧ y ≤ m) :
    ∃ b : Fin 127, ∃ js : List Int, js.length=16 ∧ (∀ j ∈ js, valid j) ∧
      887*sse d b.val (m::xs) js ≤ 23*energy (m::xs) := by
  obtain ⟨b,h,v⟩ := hardwareUpper d m xs hd n l u t
  obtain ⟨js,hj,hk,ht⟩ := materialize (m::xs) b d
  exact ⟨⟨b,h⟩,js,by simp [hj,n],hk,by change 887*sse d b _ _ ≤ _; omega⟩

theorem exactSpike (b : Fin 127) (j : Int) (js : List Int)
    (n : js.length=15) (h : valid j ∨ valid (-j)) (hv : ∀ k ∈ js, valid k ∨ valid (-k)) :
    23*(6848*6848+15*288*288) ≤ 887*(err b.val 6848 j + total (err b.val 288) js) := by
  have v := lower b j js n h hv
  omega

end Price

import Model
namespace FP4

def Good (d : Int) (xs : List Int) : Prop := ∃ b < 127, row b d xs ≤ 0

def valid (ws : Weights) : Bool :=
  ws.all fun (b,w) => decide (b < 127 ∧ 0 < w)

theorem additive (xs : List Int) (b w : Nat) (ws : Weights) (d : Int) :
    sumOn (priced ((b,w)::ws) d) xs =
      (w : Int) * row b d xs + sumOn (priced ws d) xs := by
  induction xs with
  | nil => simp [row,sumOn]
  | cons x xs ih =>
    unfold row at *
    simp only [sumOn,ih,priced,mix]
    grind

theorem pick (xs : List Int) (ws : Weights) (d : Int)
    (pos : ws ≠ []) (ok : valid ws = true)
    (le : sumOn (priced ws d) xs ≤ 0) : Good d xs := by
  induction ws with
  | nil => contradiction
  | cons bw ws ih =>
    obtain ⟨b,w⟩ := bw
    simp only [valid,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at ok
    rw [additive] at le
    by_cases hb : row b d xs ≤ 0
    · exact ⟨b,ok.1.1,hb⟩
    · have pw : (0 : Int) < w := by omega
      have pwb := Int.mul_pos pw (Int.lt_of_not_ge hb)
      by_cases e : ws = []
      · subst ws
        have z : sumOn (priced [] d) xs = 0 := by
          clear le ih pwb hb
          induction xs <;> simp_all only [sumOn,priced,mix,Int.zero_add]
        omega
      · exact ih e ok.2 (by omega)

theorem sumCap (xs : List Int) (f : Int → Int) (c : Int)
    (h : ∀ x ∈ xs, f x ≤ c) : sumOn f xs ≤ xs.length * c := by
  induction xs with
  | nil => simp [sumOn]
  | cons x xs ih =>
    simp only [List.forall_mem_cons] at h
    have t := ih h.2
    simp only [sumOn,List.length_cons,Int.natCast_add,Int.natCast_one,Int.add_mul,Int.one_mul]
    omega

structure Cert where
  lo : Int
  hi : Int
  a : Int
  u : Int
  ws : Weights
  cp : Int
  cs : Int
  ct : Int
  pp : Pieces
  ps : Pieces
  pt : Pieces

def check (c : Cert) : Bool :=
  decide (c.ws ≠ []) && valid c.ws &&
  decide (c.cp + c.cs + 14*c.ct ≤ 0) &&
  covers c.ws c.cp c.hi c.lo c.pp &&
  covers c.ws c.cs c.u c.a c.ps &&
  covers c.ws c.ct c.u 0 c.pt

theorem leaf (c : Cert) (ok : check c = true) (d p s : Int) (t : List Int)
    (hd : 0 < d) (n : t.length = 14)
    (pl : c.lo*d ≤ p) (ph : p ≤ c.hi*d) (sl : c.a*d ≤ s) (sh : s ≤ c.u*d)
    (tails : ∀ x ∈ t, 0 ≤ x ∧ x ≤ s) : Good d (p::s::t) := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨ne,leg⟩,total⟩,hp⟩,hs⟩,ht⟩ := ok
  apply pick _ c.ws _ ne leg
  have pp := interval _ _ _ _ _ _ _ hd pl ph hp
  have ps := interval _ _ _ _ _ _ _ hd sl sh hs
  have pt := sumCap t (priced c.ws d) (c.ct*d^2) (by
    intro x hx
    obtain ⟨z,u⟩ := tails x hx
    exact interval d x _ 0 _ _ _ hd (by simpa using z) (Int.le_trans u sh) ht)
  rw [n] at pt
  have neg := Int.mul_le_mul_of_nonneg_right total (Int.sq_nonneg d)
  simp only [sumOn]
  norm_cast at pt
  grind

end FP4

import Shell.Convex

namespace Price

abbrev Pieces := List (Int × List Int)
structure Envelope where
  limit : Int
  parts : Pieces

def compatible : List Choice → List Int → Bool
  | [], [] => true
  | (_,_)::bs, j::js => decide (valid j) && compatible bs js
  | _,_ => false

theorem compatible_ok (w : List Choice) (js : List Int) (h : compatible w js = true) :
    aligned w js := by
  induction w generalizing js with
  | nil => cases js <;> simp_all [compatible,aligned]
  | cons pair ws ih =>
    rcases pair with ⟨i,p⟩
    cases js with
    | nil => simp [compatible] at h
    | cons j js =>
      simp only [compatible,Bool.and_eq_true,decide_eq_true_eq] at h
      exact ⟨h.1,ih js h.2⟩

def check (w : List Choice) (K r : Int) (a : Int) : Pieces → Bool
  | [] => false
  | (b,js)::rs =>
    compatible w js &&
    decide (chosen a 1 w js ≤ K) && decide (chosen b 1 w js ≤ K) &&
    (decide (r ≤ b) || check w K r b rs)

def covers (w : List Choice) (a r : Int) (e : Envelope) := check w e.limit r a e.parts

theorem sound (w : List Choice) (g : good w) (d x a r K : Int) (rs : Pieces)
    (hd : 0 < d) (l : a*d ≤ x) (u : x ≤ r*d) (h : check w K r a rs = true) :
    lane w d x ≤ K*(d*d) := by
  induction rs generalizing a with
  | nil => simp [check] at h
  | cons p rs ih =>
    rcases p with ⟨b,js⟩
    simp only [check,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨hc,v⟩,z⟩,cut⟩ := h
    have nd := Int.le_of_lt hd
    by_cases hx : x ≤ b*d
    · have t := Int.mul_nonneg nd nd
      apply bound (a*d) x (b*d) d _ w js l hx g (compatible_ok w js hc)
      · rw [scaled]
        exact Int.mul_le_mul_of_nonneg_right v t
      · rw [scaled]
        exact Int.mul_le_mul_of_nonneg_right z t
    · rcases cut with c|c
      · have hr := Int.mul_le_mul_of_nonneg_right c nd
        omega
      · exact ih b (by omega) c

def ok (w : List Choice) :=
  !w.isEmpty && w.all (fun a => decide (a.1 < 127 ∧ 0 < a.2))

theorem ok_good (w : List Choice) (hw : ok w = true) :
    good w ∧ w ≠ [] := by
  simp only [ok,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at hw
  refine ⟨hw.2,?_⟩
  intro h
  rw [h] at hw
  simp at hw

private theorem exceptional (f : Int → Int) (K M : Int) (xs : List Int)
    (all : ∀ y ∈ xs, f y ≤ K) (special : ∃ y ∈ xs, f y ≤ M) :
    total f xs ≤ M + ((xs.length : Int)-1)*K := by
  induction xs with
  | nil => simp at special
  | cons x xs ih =>
    have u := all x (by simp)
    have a : ∀ z ∈ xs, f z ≤ K := fun z hz => all z (by simp [hz])
    obtain ⟨y,hy,v⟩ := special
    simp only [total,List.length_cons,Int.natCast_add,Int.natCast_one,Int.add_sub_cancel]
    rcases List.mem_cons.mp hy with rfl|h
    · have t := cap xs f K a
      omega
    · have t := ih a ⟨y,h,v⟩
      rw [Int.sub_mul,Int.one_mul] at t
      omega

def Wins (d m : Int) (xs : List Int) :=
  ∃ b : Nat, b < 127 ∧ total (fun x => defect x d b) (m::xs) ≤ 0

def simple (a r z : Int) (w : List Choice) (peak tail : Envelope) :=
  ok w && covers w a r peak && covers w 0 z tail && decide (peak.limit + 15*tail.limit ≤ 0)

theorem small (a r z : Int) (w : List Choice) (pk tl : Envelope)
    (h : simple a r z w pk tl = true)
    (d m : Int) (xs : List Int) (hd : 0 < d) (n : xs.length=15)
    (l : a*d ≤ m) (u : m ≤ r*d) (t : ∀ y ∈ xs, 0 ≤ y ∧ y ≤ z*d) :
    Wins d m xs := by
  simp only [simple,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨ow,hp⟩,ht⟩,hz⟩ := h
  obtain ⟨g,ne⟩ := ok_good w ow
  have p := sound w g d m a r pk.limit pk.parts hd l u hp
  have k := cap xs (lane w d) (tl.limit*(d*d))
    (fun y hy => sound w g d y 0 z tl.limit tl.parts hd (by simpa using (t y hy).1) (t y hy).2 ht)
  rw [n] at k
  have b := Int.mul_le_mul_of_nonneg_right hz
    (Int.mul_nonneg (Int.le_of_lt hd) (Int.le_of_lt hd))
  rw [Int.add_mul,Int.mul_assoc,Int.zero_mul] at b
  apply selector _ w d g ne
  rw [total]
  omega

def highCheck (a r z : Int) (w : List Choice) (pk tl sp : Envelope) :=
  ok w && covers w a r pk && covers w 0 r tl && covers w z r sp &&
    decide (pk.limit + 14*tl.limit + sp.limit ≤ 0)

theorem high (a r z : Int) (w : List Choice) (pk tl sp : Envelope)
    (h : highCheck a r z w pk tl sp = true)
    (d m : Int) (xs : List Int) (hd : 0 < d) (n : xs.length=15)
    (l : a*d ≤ m) (u : m ≤ r*d) (t : ∀ y ∈ xs, 0 ≤ y ∧ y ≤ m)
    (ex : ∃ y ∈ xs, z*d ≤ y) : Wins d m xs := by
  simp only [highCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨ow,hp⟩,ht⟩,hs⟩,hz⟩ := h
  obtain ⟨g,ne⟩ := ok_good w ow
  obtain ⟨y,hy,htop⟩ := ex
  have p := sound w g d m a r pk.limit pk.parts hd l u hp
  have s := sound w g d y z r sp.limit sp.parts hd htop (Int.le_trans (t y hy).2 u) hs
  have k := exceptional (lane w d) (tl.limit*(d*d)) (sp.limit*(d*d)) xs
    (fun x hx => sound w g d x 0 r tl.limit tl.parts hd (by simpa using (t x hx).1)
      (Int.le_trans (t x hx).2 u) ht) ⟨y,hy,s⟩
  rw [n] at k
  have b := Int.mul_le_mul_of_nonneg_right hz
    (Int.mul_nonneg (Int.le_of_lt hd) (Int.le_of_lt hd))
  rw [Int.add_mul,Int.add_mul,Int.mul_assoc,Int.zero_mul] at b
  apply selector _ w d g ne
  rw [total]
  omega

def Band (a r : Int) :=
  ∀ (d m : Int) (xs : List Int), 0 < d → xs.length=15 →
    a*d ≤ m → m ≤ r*d → (∀ y ∈ xs, 0 ≤ y ∧ y ≤ m) → Wins d m xs

theorem cut (a b r : Int) (left : Band a b) (right : Band b r) : Band a r := by
  intro d m xs hd n l u t
  by_cases c : m ≤ b*d
  · exact left d m xs hd n l c t
  · exact right d m xs hd n (by omega) u t

theorem simpleBand (a r : Int) (w : List Choice) (pk tl : Envelope)
    (h : simple a r r w pk tl = true) : Band a r := by
  intro d m xs hd n l u t
  exact small a r r w pk tl h d m xs hd n l u
    (fun y hy => ⟨(t y hy).1,Int.le_trans (t y hy).2 u⟩)

theorem splitBand (a r z : Int) (w : List Choice) (pk tl : Envelope)
    (v : List Choice) (p q s : Envelope)
    (h : simple a r z w pk tl = true) (k : highCheck a r z v p q s = true) :
    Band a r := by
  intro d m xs hd n l u t
  by_cases e : ∃ y ∈ xs, z*d ≤ y
  · exact high a r z v p q s k d m xs hd n l u t e
  · apply small a r z w pk tl h d m xs hd n l u
    intro y hy
    have no : ¬ z*d ≤ y := fun hz => e ⟨y,hy,hz⟩
    exact ⟨(t y hy).1,by omega⟩

end Price

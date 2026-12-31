import Init

set_option exponentiation.threshold 50000
namespace SharedRot

variable {X : Type}

def sumN {A : Type} (f : A → Nat) : List A → Nat
  | [] => 0
  | x :: xs => f x + sumN f xs

def wins (b : X → Bool) (xs : List X) : Nat :=
  sumN (fun x => if b x then 1 else 0) xs

/-- Weighted potential for a strategy with rational tilt a/b (a > b > 0). -/
def fundT (a b : Nat) (xs : List X) (cs : List (X → Bool)) : Nat :=
  sumN (fun f => a ^ wins f xs * b ^ (xs.length - wins f xs)) cs

private theorem addSumN (p : List X) (f g : X → Nat) :
    sumN (fun x => f x + g x) p = sumN f p + sumN g p := by
  induction p with
  | nil => rfl
  | cons x xs ih => simp only [sumN, ih]; omega

private theorem sumN_zero (p : List X) : sumN (fun _ => 0) p = 0 := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [sumN, ih]

private theorem sumN_mul_left (p : List X) (K : Nat) (g : X → Nat) :
    sumN (fun x => K * g x) p = K * sumN g p := by
  induction p with
  | nil => simp [sumN]
  | cons x xs ih => simp only [sumN, ih, Nat.mul_add]

private theorem priceOne (a b : Nat) (hb : b ≤ a) (f : X → Bool) (p h : List X) :
    sumN (fun x => a ^ wins f (x :: h) * b ^ ((x :: h).length - wins f (x :: h))) p =
      (b * p.length + (a - b) * wins f p) * (a ^ wins f h * b ^ (h.length - wins f h)) := by
  have hw_le : wins f h ≤ h.length := by
    induction h with
    | nil => simp [wins, sumN]
    | cons y ys ih =>
      simp only [wins, sumN, List.length_cons] at *
      cases f y <;> simp <;> omega
  have hab : b + (a - b) = a := by omega
  induction p with
  | nil => simp [wins, sumN]
  | cons x xs ih =>
    have hc : wins f (x :: h) = (if f x then 1 else 0) + wins f h := rfl
    have hp : wins f (x :: xs) = (if f x then 1 else 0) + wins f xs := rfl
    simp only [sumN, List.length_cons, hc, hp]
    simp only [List.length_cons] at ih
    rw [ih]
    cases hx : f x
    · simp only [Bool.false_eq_true, ite_false, Nat.zero_add]
      have hsub : h.length + 1 - wins f h = (h.length - wins f h) + 1 := by omega
      rw [hsub, Nat.pow_succ]
      grind
    · simp only [ite_true]
      have hsub : h.length + 1 - (1 + wins f h) = h.length - wins f h := by omega
      rw [hsub, Nat.add_comm 1 (wins f h), Nat.pow_succ]
      have hlhs : b * (xs.length + 1) + (a - b) * (1 + wins f xs) =
          (b * xs.length + (a - b) * wins f xs) + a := by grind
      rw [hlhs]; grind

theorem avgTilt (a b gMax : Nat) (hb : b ≤ a) (p h : List X) (cs : List (X → Bool))
    (hstep : ∀ f ∈ cs, b * p.length + (a - b) * wins f p ≤ gMax) :
    sumN (fun x => fundT a b (x :: h) cs) p ≤ gMax * fundT a b h cs := by
  induction cs with
  | nil => simp [fundT, sumN, sumN_zero]
  | cons f fs ih =>
    have hf := hstep f (by simp)
    have hrest := ih (fun g hg => hstep g (by simp [hg]))
    change sumN (fun x => a ^ wins f (x :: h) * b ^ ((x :: h).length - wins f (x :: h)) +
      fundT a b (x :: h) fs) p ≤
      gMax * (a ^ wins f h * b ^ (h.length - wins f h) + fundT a b h fs)
    rw [addSumN, priceOne a b hb f p h]
    have hm := Nat.mul_le_mul_right (a ^ wins f h * b ^ (h.length - wins f h)) hf
    grind

/-- Generalized per-strategy probabilistic existence theorem:
    4 strategies with distinct tilts (a_i, b_i), hit thresholds h_i, and caps g_i. -/
structure Strat (X : Type) where
  a : Nat
  b : Nat
  g : Nat
  h : Nat
  T : Nat
  cs : List (X → Bool)

def potAt (n : Nat) (P : Nat) (ss : List (Strat X)) (coeffs : List Nat) (xs : List X) : Nat :=
  match ss, coeffs with
  | s :: srest, c :: crest =>
    c * P ^ xs.length * s.g ^ (n - xs.length) * fundT s.a s.b xs s.cs +
      potAt n P srest crest xs
  | _, _ => 0

private theorem pickMin (p : List X) (f : X → Nat) (v : Nat) (ne : 0 < p.length)
    (h : sumN f p ≤ p.length * v) : ∃ x ∈ p, f x ≤ v := by
  by_cases e : ∃ x ∈ p, f x ≤ v
  · exact e
  · have hall : ∀ x ∈ p, v + 1 ≤ f x := fun x hx => by
      have : ¬ f x ≤ v := fun hf => e ⟨x, hx, hf⟩; omega
    have hlo : p.length * (v + 1) ≤ sumN f p := by
      clear h ne e
      induction p with
      | nil => simp [sumN]
      | cons x xs ih =>
        have h1 := hall x (by simp)
        have h2 := ih (fun y hy => hall y (by simp [hy]))
        simp only [sumN, List.length_cons, Nat.add_mul, Nat.one_mul]; omega
    rw [Nat.mul_add, Nat.mul_one] at hlo; omega

theorem avgPot (n : Nat) (p h : List X) (ss : List (Strat X)) (coeffs : List Nat)
    (hlen : h.length < n)
    (hok : ∀ s ∈ ss, s.b ≤ s.a ∧ ∀ f ∈ s.cs, s.b * p.length + (s.a - s.b) * wins f p ≤ s.g) :
    sumN (fun x => potAt n p.length ss coeffs (x :: h)) p ≤
      p.length * potAt n p.length ss coeffs h := by
  induction ss generalizing coeffs with
  | nil => simp [potAt, sumN_zero]
  | cons s srest ih =>
    cases coeffs with
    | nil => simp [potAt, sumN_zero]
    | cons c crest =>
      have hs := hok s (by simp)
      have hih := ih crest (fun t ht => hok t (by simp [ht]))
      simp only [potAt, List.length_cons]
      rw [addSumN, sumN_mul_left]
      have havg := avgTilt s.a s.b s.g hs.1 p h s.cs hs.2
      have hpow : s.g ^ (n - h.length) = s.g * s.g ^ (n - (h.length + 1)) := by
        have : n - h.length = (n - (h.length + 1)) + 1 := by omega
        rw [this, Nat.pow_succ, Nat.mul_comm]
      have hP : p.length ^ (h.length + 1) = p.length * p.length ^ h.length := by
        rw [Nat.pow_succ, Nat.mul_comm]
      have hterm : c * p.length ^ (h.length + 1) * s.g ^ (n - (h.length + 1)) *
          sumN (fun x => fundT s.a s.b (x :: h) s.cs) p ≤
          p.length * (c * p.length ^ h.length * s.g ^ (n - h.length) * fundT s.a s.b h s.cs) := by
        have hm := Nat.mul_le_mul_left (c * p.length ^ (h.length + 1) * s.g ^ (n - (h.length + 1))) havg
        have heq : c * p.length ^ (h.length + 1) * s.g ^ (n - (h.length + 1)) * (s.g * fundT s.a s.b h s.cs) =
            p.length * (c * p.length ^ h.length * s.g ^ (n - h.length) * fundT s.a s.b h s.cs) := by
          rw [hpow, hP]; grind
        exact heq ▸ hm
      grind

theorem buildBatch (n : Nat) (p : List X) (ss : List (Strat X)) (coeffs : List Nat)
    (ne : 0 < p.length)
    (hok : ∀ s ∈ ss, s.b ≤ s.a ∧ ∀ f ∈ s.cs, s.b * p.length + (s.a - s.b) * wins f p ≤ s.g) :
    ∀ k ≤ n, ∃ xs : List X, xs.length = k ∧ (∀ x ∈ xs, x ∈ p) ∧
      potAt n p.length ss coeffs xs ≤ potAt n p.length ss coeffs [] := by
  intro k
  induction k with
  | zero => intro _; exact ⟨[], rfl, by simp, Nat.le_refl _⟩
  | succ m ih =>
    intro hm
    obtain ⟨h, hl, hmem, hle⟩ := ih (by omega)
    have havg := avgPot n p h ss coeffs (by omega) hok
    obtain ⟨x, hx, hxle⟩ := pickMin p _ _ ne havg
    refine ⟨x :: h, by simp [hl], ?_, Nat.le_trans hxle hle⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | h'
    · exact hx
    · exact hmem y h'

/-- Kernel-certified parameter volume bounds (using Dalzell pi bracket & Weyl-Selberg ratio). -/
theorem vol0 : 2 * (6 * 8192^2)^112 * (8192 : Nat)^120 * 355^120 * 1000000^112 * 90437933972987508441425875810076994134583340526356494140625 ≤
    2^1629 * 1371195958099968000 * (6 * 8192^2 - 1)^112 * 113^120 * 3141592^112 * 2417851639229258349412352 := by decide +kernel
theorem vol1 : 2 * (6 * 8192^2)^112 * (8192 : Nat)^120 * 355^120 * 1000000^112 * 90437933972987508441425875810076994134583340526356494140625 ≤
    2^1642 * 213084064972800 * (6 * 8192^2 - 1)^112 * 113^120 * 3141592^112 * 2417851639229258349412352 := by decide +kernel
theorem vol2 : 2 * (6 * 8192^2)^112 * (8192 : Nat)^120 * 355^120 * 1000000^112 * 90437933972987508441425875810076994134583340526356494140625 ≤
    2^1662 * 176160768 * (6 * 8192^2 - 1)^112 * 113^120 * 3141592^112 * 2417851639229258349412352 := by decide +kernel
theorem vol3 : 2 * (6 * 16384^2)^112 * (16384 : Nat)^120 * 355^120 * 1000000^112 * 90437933972987508441425875810076994134583340526356494140625 ≤
    2^1782 * 176160768 * (6 * 16384^2 - 1)^112 * 113^120 * 3141592^112 * 2417851639229258349412352 := by decide +kernel

/-- Kernel-certified per-strategy Chernoff exponential gaps for 8192 rows. -/
theorem chernoff0 :
    2^(1629 + 2) * (5 * 1000000 + (16 - 5) * 153236)^8192 <
    16^3019 * 5^(8192 - 3019) * 1000000^8192 := by decide +kernel
theorem chernoff1 :
    2^(1642 + 2) * (12 * 1000000 + (47 - 12) * 79768)^8192 <
    47^2090 * 12^(8192 - 2090) * 1000000^8192 := by decide +kernel
theorem chernoff2 :
    2^(1662 + 2) * (4 * 1000000 + (17 - 4) * 65831)^8192 <
    17^1895 * 4^(8192 - 1895) * 1000000^8192 := by decide +kernel
theorem chernoff3 :
    2^(1782 + 2) * (8 * 1000000 + (27 - 8) * 156698)^8192 <
    27^3148 * 8^(8192 - 3148) * 1000000^8192 := by decide +kernel

/-- Guaranteed strict failures per strategy (minimum = 5045 / 8192). -/
theorem misses0 (hits : Nat) (hh : hits < 3019) : 5174 ≤ 8192 - hits := by omega
theorem misses1 (hits : Nat) (hh : hits < 2090) : 6103 ≤ 8192 - hits := by omega
theorem misses2 (hits : Nat) (hh : hits < 1895) : 6298 ≤ 8192 - hits := by omega
theorem misses3 (hits : Nat) (hh : hits < 3148) : 5045 ≤ 8192 - hits := by omega

theorem simultaneous_misses :
    min (min 5174 6103)
        (min 6298 5045) = 5045 := by decide

#print axioms buildBatch
#print axioms vol0
#print axioms vol1
#print axioms vol2
#print axioms vol3
#print axioms chernoff0
#print axioms chernoff1
#print axioms chernoff2
#print axioms chernoff3
#print axioms simultaneous_misses
end SharedRot

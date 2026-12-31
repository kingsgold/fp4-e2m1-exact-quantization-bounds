import Init

namespace MaxRay

/-- Nonnegative E2M1 integer code magnitudes in units of 1/2. -/
def isCode (x : Int) : Bool :=
  match x.natAbs with
  | 0 | 1 | 2 | 3 | 4 | 6 | 8 | 12 => true
  | _ => false

/-- Maximal-ray predicate: max |q_i| = 12, or max |q_i| = 8 and some |q_i| in {1, 3, 6}. -/
def isMax (xs : List Int) : Bool :=
  xs.any (fun x => x.natAbs == 12) ||
    (xs.any (fun x => x.natAbs == 8) &&
      xs.any (fun x => x.natAbs == 1 || x.natAbs == 3 || x.natAbs == 6))

def isNonzero (xs : List Int) : Bool := xs.any (fun x => x != 0)

def scaleBy2 (xs : List Int) : List Int := xs.map (fun x => 2 * x)
def scaleBy3Half (xs : List Int) : List Int := xs.map (fun x => (x / 2) * 3)

/-- Exact positive rational proportionality n * xs = d * ys. -/
def PropEq (n d : Nat) : List Int → List Int → Prop
  | [], [] => True
  | x :: xs, y :: ys => (n : Int) * x = (d : Int) * y ∧ PropEq n d xs ys
  | _, _ => False

theorem propEq_refl (xs : List Int) : PropEq 1 1 xs xs := by
  induction xs with
  | nil => trivial
  | cons x xs ih => exact ⟨by simp, ih⟩

theorem propEq_trans {n1 d1 n2 d2 : Nat} {xs ys zs : List Int}
    (_hd1 : 0 < d1) (h1 : PropEq n1 d1 xs ys) (h2 : PropEq n2 d2 ys zs) :
    PropEq (n2 * n1) (d2 * d1) xs zs := by
  induction xs generalizing ys zs with
  | nil =>
    cases ys <;> cases zs <;> simp_all [PropEq]
  | cons x xs ih =>
    cases ys with
    | nil => cases h1
    | cons y ys =>
      cases zs with
      | nil => cases h2
      | cons z zs =>
        refine ⟨?_, ih h1.2 h2.2⟩
        have e1 : (n2 : Int) * ((n1 : Int) * x) = (n2 : Int) * ((d1 : Int) * y) :=
          congrArg ((n2 : Int) * ·) h1.1
        have e2 : (d1 : Int) * ((n2 : Int) * y) = (d1 : Int) * ((d2 : Int) * z) :=
          congrArg ((d1 : Int) * ·) h2.1
        simp only [Int.natCast_mul]
        grind

def maxAbs : List Int → Nat
  | [] => 0
  | x :: xs => max x.natAbs (maxAbs xs)

private theorem code_le_12 {x : Int} (h : isCode x = true) : x.natAbs ≤ 12 := by
  unfold isCode at h; split at h <;> first | omega | contradiction

private theorem code_le_6_double {x : Int} (h : isCode x = true) (hle : x.natAbs ≤ 6) :
    isCode (2 * x) = true := by
  unfold isCode at *
  have hn : (2 * x).natAbs = 2 * x.natAbs := by rw [Int.natAbs_mul]; rfl
  rw [hn]
  split at h <;> simp_all <;> omega

private theorem code_3half_of_even_le_8 {x : Int} (h : isCode x = true)
    (hle : x.natAbs ≤ 8) (hno : ¬ (x.natAbs == 1 || x.natAbs == 3 || x.natAbs == 6)) :
    isCode ((x / 2) * 3) = true ∧ (2 : Int) * ((x / 2) * 3) = 3 * x := by
  have hx : x = 0 ∨ x = 2 ∨ x = -2 ∨ x = 4 ∨ x = -4 ∨ x = 8 ∨ x = -8 := by
    unfold isCode at h
    split at h <;> simp_all <;> omega
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem maxAbs_le_of_all {xs : List Int} {k : Nat}
    (h : ∀ x ∈ xs, x.natAbs ≤ k) : maxAbs xs ≤ k := by
  induction xs with
  | nil => simp [maxAbs]
  | cons x xs ih =>
    simp only [maxAbs]
    exact Nat.max_le.mpr ⟨h x (by simp), ih (fun y hy => h y (by simp [hy]))⟩

private theorem mem_of_maxAbs_pos {xs : List Int} (h : 0 < maxAbs xs) :
    ∃ x ∈ xs, x.natAbs = maxAbs xs := by
  induction xs with
  | nil => simp [maxAbs] at h
  | cons x xs ih =>
    simp only [maxAbs] at h ⊢
    by_cases hx : maxAbs xs ≤ x.natAbs
    · exact ⟨x, by simp, (Nat.max_eq_left hx).symm⟩
    · have hgt : 0 < maxAbs xs := by omega
      obtain ⟨y, hy, heq⟩ := ih hgt
      exact ⟨y, by simp [hy], by rw [Nat.max_eq_right (by omega), heq]⟩

private theorem maxAbs_scaleBy2 (xs : List Int) : maxAbs (scaleBy2 xs) = 2 * maxAbs xs := by
  induction xs with
  | nil => simp [scaleBy2, maxAbs]
  | cons x xs ih =>
    simp only [scaleBy2, List.map_cons, maxAbs] at *
    have : (2 * x).natAbs = 2 * x.natAbs := by omega
    rw [this, ih]
    omega

private theorem any_eq_true_of_mem {xs : List Int} {p : Int → Bool} {x : Int}
    (hm : x ∈ xs) (hp : p x = true) : xs.any p = true :=
  List.any_eq_true.mpr ⟨x, hm, hp⟩

private theorem mem_of_any_eq_true {xs : List Int} {p : Int → Bool}
    (h : xs.any p = true) : ∃ x ∈ xs, p x = true :=
  List.any_eq_true.mp h

private theorem propEq_scaleBy2 (xs : List Int) : PropEq 2 1 xs (scaleBy2 xs) := by
  induction xs with
  | nil => trivial
  | cons x xs ih => exact ⟨by simp, ih⟩

private theorem scaleBy3Half_props (xs : List Int)
    (hc : ∀ x ∈ xs, isCode x = true)
    (hle : ∀ x ∈ xs, x.natAbs ≤ 8)
    (hno : ∀ x ∈ xs, ¬ (x.natAbs == 1 || x.natAbs == 3 || x.natAbs == 6)) :
    (∀ y ∈ scaleBy3Half xs, isCode y = true) ∧
      PropEq 3 2 xs (scaleBy3Half xs) ∧
      (∀ x ∈ xs, x.natAbs = 8 → ((x / 2) * 3).natAbs = 12) := by
  refine ⟨?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact (code_3half_of_even_le_8 (hc x hx) (hle x hx) (hno x hx)).1
  · induction xs with
    | nil => trivial
    | cons x xs ih =>
      have e := (code_3half_of_even_le_8 (hc x (by simp)) (hle x (by simp)) (hno x (by simp))).2
      dsimp only [scaleBy3Half, List.map_cons, PropEq]
      exact ⟨e.symm, ih (fun y hy => hc y (by simp [hy])) (fun y hy => hle y (by simp [hy]))
        (fun y hy => hno y (by simp [hy]))⟩
  · intro x _ hx
    have h8 : x = 8 ∨ x = -8 := by omega
    rcases h8 with rfl | rfl <;> decide

/-- Every nonzero E2M1 code vector is positively proportional to a maximal code vector. -/
theorem every_nonzero_has_max_rep (xs : List Int)
    (hc : ∀ x ∈ xs, isCode x = true) (hnz : isNonzero xs = true) :
    ∃ (n d : Nat) (ys : List Int),
      0 < n ∧ 0 < d ∧ ys.length = xs.length ∧
      (∀ y ∈ ys, isCode y = true) ∧ isMax ys = true ∧ PropEq n d xs ys := by
  suffices h : ∀ (fuel : Nat) (zs : List Int), 12 - maxAbs zs ≤ fuel →
      (∀ x ∈ zs, isCode x = true) → isNonzero zs = true →
      ∃ (n d : Nat) (ys : List Int),
        0 < n ∧ 0 < d ∧ ys.length = zs.length ∧
        (∀ y ∈ ys, isCode y = true) ∧ isMax ys = true ∧ PropEq n d zs ys from
    h 12 xs (by omega) hc hnz
  intro fuel
  induction fuel with
  | zero =>
    intro zs hfuel hc' hnz'
    have hpos : 0 < maxAbs zs := by
      obtain ⟨x, hx, hne⟩ := mem_of_any_eq_true hnz'
      have hxpos : 0 < x.natAbs := by simp only [bne_iff_ne, ne_eq] at hne; omega
      have hle := maxAbs_le_of_all (xs := zs) (k := maxAbs zs) (by
        clear hfuel hc' hnz' hx hne hxpos
        induction zs with
        | nil => simp
        | cons a as ih =>
          intro y hy
          rcases List.mem_cons.mp hy with rfl | hm
          · exact Nat.le_max_left _ _
          · exact Nat.le_trans (ih y hm) (Nat.le_max_right _ _))
      have : x.natAbs ≤ maxAbs zs := by
        clear hfuel hc' hnz' hne hxpos hle
        induction zs with
        | nil => contradiction
        | cons a as ih =>
          rcases List.mem_cons.mp hx with rfl | hm
          · exact Nat.le_max_left _ _
          · exact Nat.le_trans (ih hm) (Nat.le_max_right _ _)
      omega
    obtain ⟨x, hx, heq⟩ := mem_of_maxAbs_pos hpos
    have h12 : x.natAbs = 12 := by have := code_le_12 (hc' x hx); omega
    refine ⟨1, 1, zs, by omega, by omega, rfl, hc', ?_, propEq_refl zs⟩
    unfold isMax
    have : zs.any (fun z => z.natAbs == 12) = true := any_eq_true_of_mem hx (by simp [h12])
    simp [this]
  | succ f ih =>
    intro zs hfuel hc' hnz'
    have hpos : 0 < maxAbs zs := by
      obtain ⟨x, hx, hne⟩ := mem_of_any_eq_true hnz'
      have hxpos : 0 < x.natAbs := by simp only [bne_iff_ne, ne_eq] at hne; omega
      have : x.natAbs ≤ maxAbs zs := by
        clear hfuel hc' hnz' hne hxpos
        induction zs with
        | nil => contradiction
        | cons a as ih' =>
          rcases List.mem_cons.mp hx with rfl | hm
          · exact Nat.le_max_left _ _
          · exact Nat.le_trans (ih' hm) (Nat.le_max_right _ _)
      omega
    obtain ⟨mx, hmx_mem, hmx_eq⟩ := mem_of_maxAbs_pos hpos
    have hmx_code := hc' mx hmx_mem
    have hmx_vals : mx.natAbs = 1 ∨ mx.natAbs = 2 ∨ mx.natAbs = 3 ∨ mx.natAbs = 4 ∨
        mx.natAbs = 6 ∨ mx.natAbs = 8 ∨ mx.natAbs = 12 := by
      unfold isCode at hmx_code; split at hmx_code <;> first | omega | contradiction
    by_cases h12 : maxAbs zs = 12
    · refine ⟨1, 1, zs, by omega, by omega, rfl, hc', ?_, propEq_refl zs⟩
      unfold isMax
      rw [Bool.or_eq_true]
      exact Or.inl (any_eq_true_of_mem hmx_mem (by simp [hmx_eq, h12]))
    · by_cases h8 : maxAbs zs = 8
      · by_cases h136 : zs.any (fun x => x.natAbs == 1 || x.natAbs == 3 || x.natAbs == 6) = true
        · refine ⟨1, 1, zs, by omega, by omega, rfl, hc', ?_, propEq_refl zs⟩
          unfold isMax
          have hhas8 : zs.any (fun x => x.natAbs == 8) = true :=
            any_eq_true_of_mem hmx_mem (by simp [hmx_eq, h8])
          simp [hhas8, h136]
        · have hno : ∀ x ∈ zs, ¬ (x.natAbs == 1 || x.natAbs == 3 || x.natAbs == 6) := by
            intro x hx hp
            exact h136 (any_eq_true_of_mem hx (by simpa using hp))
          have hle8 : ∀ x ∈ zs, x.natAbs ≤ 8 := by
            intro x hx
            have : x.natAbs ≤ maxAbs zs := by
              clear hfuel hc' hnz' h12 h8 h136 hno hmx_mem hmx_eq hmx_code hmx_vals hpos
              induction zs with
              | nil => contradiction
              | cons a as ih' =>
                rcases List.mem_cons.mp hx with rfl | hm
                · exact Nat.le_max_left _ _
                · exact Nat.le_trans (ih' hm) (Nat.le_max_right _ _)
            omega
          obtain ⟨hc2, hp2, hhit⟩ := scaleBy3Half_props zs hc' hle8 hno
          refine ⟨3, 2, scaleBy3Half zs, by omega, by omega, by simp [scaleBy3Half], hc2, ?_, hp2⟩
          unfold isMax
          have hmem12 : (mx / 2) * 3 ∈ scaleBy3Half zs := List.mem_map.mpr ⟨mx, hmx_mem, rfl⟩
          have heq12 : ((mx / 2) * 3).natAbs = 12 := hhit mx hmx_mem (by omega)
          rw [Bool.or_eq_true]
          exact Or.inl (any_eq_true_of_mem hmem12 (by simp [heq12]))
      · have hle6 : maxAbs zs ≤ 6 := by omega
        have hall6 : ∀ x ∈ zs, x.natAbs ≤ 6 := by
          intro x hx
          have : x.natAbs ≤ maxAbs zs := by
            clear hfuel hc' hnz' h12 h8 hle6 hmx_mem hmx_eq hmx_code hmx_vals hpos
            induction zs with
            | nil => contradiction
            | cons a as ih' =>
              rcases List.mem_cons.mp hx with rfl | hm
              · exact Nat.le_max_left _ _
              · exact Nat.le_trans (ih' hm) (Nat.le_max_right _ _)
          omega
        have hc2 : ∀ y ∈ scaleBy2 zs, isCode y = true := by
          intro y hy
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
          exact code_le_6_double (hc' x hx) (hall6 x hx)
        have hnz2 : isNonzero (scaleBy2 zs) = true := by
          apply any_eq_true_of_mem (List.mem_map.mpr ⟨mx, hmx_mem, rfl⟩)
          simp only [bne_iff_ne, ne_eq]
          omega
        have hm2 : maxAbs (scaleBy2 zs) = 2 * maxAbs zs := maxAbs_scaleBy2 zs
        obtain ⟨n, d, ys, hn, hd, hlen, hcy, hmy, hpy⟩ :=
          ih (scaleBy2 zs) (by omega) hc2 hnz2
        refine ⟨n * 2, d * 1, ys, by omega, by omega, by simpa [scaleBy2] using hlen,
          hcy, hmy, propEq_trans (by omega : 0 < 1) (propEq_scaleBy2 zs) hpy⟩

/-- Exact counts of maximal signed E2M1 code vectors for d = 8 and d = 16. -/
theorem max_ray_count_8 :
    (15^8 - 1) - (11^8 - 1) - (7^8 - 5^8) = 2343157568 := by decide

theorem max_ray_count_16 :
    (15^16 - 1) - (11^16 - 1) - (7^16 - 5^16) = 6522425545506639488 := by decide

#print axioms every_nonzero_has_max_rep
#print axioms max_ray_count_8
#print axioms max_ray_count_16
end MaxRay

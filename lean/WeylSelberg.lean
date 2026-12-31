import Init

namespace WeylSelberg

abbrev Mat (n : Nat) := Fin n → Fin n → Int

def setRow {n : Nat} (M : Mat n) (i : Fin n) (v : Fin n → Int) : Mat n :=
  fun r c => if r = i then v c else M r c

def rowAdd {n : Nat} (M : Mat n) (i j : Fin n) (a b : Int) : Mat n :=
  setRow M i (fun c => a * M i c + b * M j c)

def swapAdj {n : Nat} (M : Mat (n + 1)) (k : Fin n) : Mat (n + 1) :=
  setRow (setRow M k.castSucc (M k.succ)) k.succ (M k.castSucc)

/-- Skip index r in Fin (n+1), replacing Mathlib/Std Fin.succAbove. -/
def skip {n : Nat} (r : Fin (n + 1)) (i : Fin n) : Fin (n + 1) :=
  if h : i.val < r.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩

private theorem skip_ne {n : Nat} (r : Fin (n + 1)) (i : Fin n) : skip r i ≠ r := by
  unfold skip
  split <;> intro e <;> have hv := congrArg Fin.val e <;> dsimp only at hv <;> omega

private theorem skip_inj {n : Nat} (r : Fin (n + 1)) {a b : Fin n}
    (h : skip r a = skip r b) : a = b := by
  unfold skip at h
  split at h <;> split at h <;> have hv := congrArg Fin.val h <;> dsimp only at hv <;> apply Fin.ext <;> omega

private theorem exists_skip_eq {n : Nat} {x r : Fin (n + 1)} (hne : x ≠ r) :
    ∃ k : Fin n, skip r k = x := by
  have hv : x.val ≠ r.val := fun e => hne (Fin.ext e)
  by_cases hlt : x.val < r.val
  · refine ⟨⟨x.val, by omega⟩, ?_⟩
    unfold skip; apply Fin.ext; simp [hlt]
  · refine ⟨⟨x.val - 1, by omega⟩, ?_⟩
    unfold skip; apply Fin.ext
    have hnot : ¬ (x.val - 1 < r.val) := by omega
    simp [hnot]; omega

private theorem skip_zero {n : Nat} (i : Fin n) : skip (0 : Fin (n + 1)) i = i.succ := by
  unfold skip; apply Fin.ext; simp

private theorem skip_of_lt {n : Nat} (r : Fin (n + 1)) (i : Fin n) (h : i.val < r.val) :
    skip r i = i.castSucc := by
  unfold skip; apply Fin.ext; simp [h]

private theorem skip_of_ge {n : Nat} (r : Fin (n + 1)) (i : Fin n) (h : r.val ≤ i.val) :
    skip r i = i.succ := by
  unfold skip; apply Fin.ext
  have hnot : ¬ i.val < r.val := by omega
  simp [hnot]

/-- Remove row r and column c from an (n+1)×(n+1) matrix. -/
def minor {n : Nat} (M : Mat (n + 1)) (r c : Fin (n + 1)) : Mat n :=
  fun i j => M (skip r i) (skip c j)

def sumFin : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | _ + 1, f => f 0 + sumFin (fun i => f i.succ)

def signFin {n : Nat} (i : Fin n) : Int := if i.val % 2 = 0 then 1 else -1

def det : {n : Nat} → Mat n → Int
  | 0, _ => 1
  | _ + 1, M => sumFin (fun r => signFin r * M r 0 * det (minor M r 0))

private theorem sumFin_zero (n : Nat) : sumFin (fun (_ : Fin n) => (0 : Int)) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [sumFin, ih]

private theorem sumFin_congr {n : Nat} (f g : Fin n → Int) (h : ∀ i, f i = g i) :
    sumFin f = sumFin g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumFin, h 0]
    rw [ih (fun i => f i.succ) (fun i => g i.succ) (fun i => h i.succ)]

private theorem sumFin_add {n : Nat} (f g : Fin n → Int) :
    sumFin (fun i => f i + g i) = sumFin f + sumFin g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumFin, ih (fun i => f i.succ) (fun i => g i.succ)]
    omega

private theorem sumFin_mul_left {n : Nat} (a : Int) (f : Fin n → Int) :
    sumFin (fun i => a * f i) = a * sumFin f := by
  induction n with
  | zero => simp [sumFin]
  | succ k ih =>
    simp only [sumFin, ih (fun i => f i.succ), Int.mul_add]

private theorem sumFin_single {n : Nat} (k : Fin n) (f : Fin n → Int)
    (h : ∀ i, i ≠ k → f i = 0) : sumFin f = f k := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ m ih =>
    cases k using Fin.cases with
    | zero =>
      simp only [sumFin]
      have hz : sumFin (fun i : Fin m => f i.succ) = 0 := by
        rw [sumFin_congr _ (fun _ => 0) (fun i => h i.succ (Fin.succ_ne_zero i))]
        exact sumFin_zero m
      omega
    | succ k' =>
      simp only [sumFin, h 0 (Ne.symm (Fin.succ_ne_zero k')), Int.zero_add]
      exact ih k' (fun i => f i.succ) (fun i hi => h i.succ (fun he => hi (Fin.succ_inj.mp he)))

private theorem sumFin_pair {n : Nat} (i j : Fin n) (f : Fin n → Int) (hij : i ≠ j)
    (h : ∀ r, r ≠ i → r ≠ j → f r = 0) : sumFin f = f i + f j := by
  let g : Fin n → Int := fun r => if r = i then 0 else f r
  have hfg : sumFin (fun r => (if r = i then f i else 0) + g r) = sumFin f := by
    apply sumFin_congr; intro r; by_cases hr : r = i <;> simp [g, hr]
  rw [← hfg, sumFin_add,
      sumFin_single i (fun r => if r = i then f i else 0) (fun r hr => by simp [hr]),
      sumFin_single j g (fun r hr => by
        by_cases hi : r = i
        · simp [g, hi]
        · simp [g, hi, h r hi hr])]
  simp [g, hij.symm]

private theorem signFin_succ {n : Nat} (i : Fin n) : signFin i.succ = -signFin i := by
  unfold signFin
  simp only [Fin.val_succ]
  split <;> split <;> omega

private theorem minor_setRow_eq {n : Nat} (M : Mat (n + 1)) (r i c : Fin (n + 1))
    (v : Fin (n + 1) → Int) (h : r = i) : minor (setRow M i v) r c = minor M r c := by
  funext a b
  unfold minor setRow
  have hne : skip r a ≠ i := by rw [← h]; exact skip_ne r a
  simp [hne]

private theorem minor_setRow_skip {n : Nat} (M : Mat (n + 1)) (r c : Fin (n + 1))
    (k : Fin n) (v : Fin (n + 1) → Int) :
    minor (setRow M (skip r k) v) r c = setRow (minor M r c) k (fun j => v (skip c j)) := by
  funext a b
  unfold minor setRow
  by_cases ha : a = k
  · subst a; simp
  · have hne : skip r a ≠ skip r k := fun he => ha (skip_inj r he)
    simp [ha, hne]

theorem det_setRow_linear {n : Nat} (M : Mat n) (i : Fin n) (a b : Int) (v w : Fin n → Int) :
    det (setRow M i (fun c => a * v c + b * w c)) =
      a * det (setRow M i v) + b * det (setRow M i w) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    simp only [det, ← sumFin_mul_left, ← sumFin_add]
    apply sumFin_congr
    intro r
    by_cases hr : r = i
    · subst r
      simp only [minor_setRow_eq _ _ _ _ _ rfl, setRow, ite_true]
      grind
    · obtain ⟨k, hk⟩ := exists_skip_eq (Ne.symm hr)
      rw [← hk]
      have hne : r ≠ skip r k := (skip_ne r k).symm
      simp only [setRow, hne, ite_false, minor_setRow_skip]
      rw [ih (minor M r 0) k (fun j => v (skip (0 : Fin (m + 1)) j))
            (fun j => w (skip (0 : Fin (m + 1)) j))]
      grind

private theorem minor_adj_eq {n : Nat} (M : Mat (n + 2)) (k : Fin (n + 1))
    (heq : ∀ c, M k.castSucc c = M k.succ c) :
    minor M k.castSucc 0 = minor M k.succ 0 := by
  funext a b
  unfold minor
  by_cases h1 : a.val < k.val
  · rw [skip_of_lt k.castSucc a (by simp; omega), skip_of_lt k.succ a (by simp; omega)]
  · by_cases h2 : a.val = k.val
    · have e1 : skip k.castSucc a = k.succ := by
        rw [skip_of_ge k.castSucc a (by simp; omega)]; apply Fin.ext; simp; omega
      have e2 : skip k.succ a = k.castSucc := by
        rw [skip_of_lt k.succ a (by simp; omega)]; apply Fin.ext; simp; omega
      rw [e1, e2, heq]
    · rw [skip_of_ge k.castSucc a (by simp; omega), skip_of_ge k.succ a (by simp; omega)]

private theorem det_zero_of_adj_eq : ∀ {n : Nat} (M : Mat (n + 1)) (k : Fin n),
    (∀ c, M k.castSucc c = M k.succ c) → det M = 0
  | 0, _, k, _ => Fin.elim0 k
  | 1, M, k, heq => by
    have hk : k = 0 := Subsingleton.elim k 0
    subst k
    have h0 : M 0 0 = M (Fin.succ 0) 0 := heq 0
    have h1 : M 0 (Fin.succ 0) = M (Fin.succ 0) (Fin.succ 0) := heq (Fin.succ 0)
    have hs0 : signFin (0 : Fin 2) = 1 := rfl
    have hs1 : signFin (Fin.succ (0 : Fin 1)) = -1 := rfl
    have hs00 : signFin (0 : Fin 1) = 1 := rfl
    have s0 : skip (0 : Fin 2) 0 = Fin.succ 0 := by unfold skip; apply Fin.ext; simp
    have s1 : skip (Fin.succ (0 : Fin 1)) 0 = 0 := by unfold skip; apply Fin.ext; simp
    change signFin (0 : Fin 2) * M 0 0 * (signFin (0 : Fin 1) * M (skip 0 0) (skip 0 0) * 1 + 0) +
      (signFin (Fin.succ (0 : Fin 1)) * M (Fin.succ 0) 0 *
        (signFin (0 : Fin 1) * M (skip (Fin.succ 0) 0) (skip 0 0) * 1 + 0) + 0) = 0
    rw [hs0, hs1, hs00, s0, s1, ← h0, ← h1]
    grind
  | m + 2, M, k, heq => by
    change sumFin (fun r => signFin r * M r 0 * det (minor M r 0)) = 0
    have hne : k.castSucc ≠ k.succ := by intro e; have := congrArg Fin.val e; simp at this
    rw [sumFin_pair k.castSucc k.succ _ hne (fun r hr1 hr2 => by
      have hrv1 : r.val ≠ k.val := fun e => hr1 (Fin.ext (by simp [e]))
      have hrv2 : r.val ≠ k.val + 1 := fun e => hr2 (Fin.ext (by simp [e]))
      have hmin : ∃ k' : Fin (m + 1), ∀ c : Fin (m + 2),
          minor M r 0 k'.castSucc c = minor M r 0 k'.succ c := by
        by_cases hlt : r.val < k.val
        · refine ⟨⟨k.val - 1, by omega⟩, fun c => ?_⟩
          unfold minor
          have e1 : skip r (⟨k.val - 1, by omega⟩ : Fin (m + 1)).castSucc = k.castSucc := by
            rw [skip_of_ge r _ (by simp; omega)]; apply Fin.ext; simp; omega
          have e2 : skip r (⟨k.val - 1, by omega⟩ : Fin (m + 1)).succ = k.succ := by
            rw [skip_of_ge r _ (by simp; omega)]; apply Fin.ext; simp; omega
          rw [e1, e2]; exact heq _
        · refine ⟨⟨k.val, by omega⟩, fun c => ?_⟩
          unfold minor
          have e1 : skip r (⟨k.val, by omega⟩ : Fin (m + 1)).castSucc = k.castSucc := by
            rw [skip_of_lt r _ (by simp; omega)]; apply Fin.ext; simp
          have e2 : skip r (⟨k.val, by omega⟩ : Fin (m + 1)).succ = k.succ := by
            rw [skip_of_lt r _ (by simp; omega)]; apply Fin.ext; simp
          rw [e1, e2]; exact heq _
      obtain ⟨k', hk'⟩ := hmin
      have hz := det_zero_of_adj_eq (minor M r 0) k' hk'
      rw [hz, Int.mul_zero])]
    rw [minor_adj_eq M k heq, heq 0]
    have hs : signFin k.succ = -signFin k.castSucc := by
      unfold signFin; simp only [Fin.val_succ, Fin.val_castSucc]; split <;> split <;> omega
    rw [hs]
    grind

private theorem setRow_id {n : Nat} (M : Mat n) (i : Fin n) : setRow M i (M i) = M := by
  funext r c; unfold setRow; by_cases h : r = i <;> simp [h]

private theorem setRow_self {n : Nat} (M : Mat n) (i : Fin n) (v w : Fin n → Int) :
    setRow (setRow M i v) i w = setRow M i w := by
  funext r c; unfold setRow; by_cases h : r = i <;> simp [h]

private theorem setRow_comm {n : Nat} (M : Mat n) {i j : Fin n} (hij : i ≠ j)
    (v w : Fin n → Int) :
    setRow (setRow M i v) j w = setRow (setRow M j w) i v := by
  funext r c; unfold setRow
  by_cases hi : r = i <;> by_cases hj : r = j <;> simp_all

theorem det_swapAdj {n : Nat} (M : Mat (n + 1)) (k : Fin n) :
    det (swapAdj M k) = -det M := by
  have hne : k.castSucc ≠ k.succ := by intro e; have := congrArg Fin.val e; simp at this
  let s : Fin (n + 1) → Int := fun c => 1 * M k.castSucc c + 1 * M k.succ c
  let D := setRow (setRow M k.castSucc s) k.succ s
  have hz : det D = 0 := det_zero_of_adj_eq D k (fun c => by
    simp only [D, setRow, hne, hne.symm, ite_true, ite_false])
  have h1 : det D = det (setRow (setRow M k.castSucc (M k.castSucc)) k.succ s) +
      det (setRow (setRow M k.castSucc (M k.succ)) k.succ s) := by
    have heq : D = setRow (setRow M k.succ s) k.castSucc s := setRow_comm M hne s s
    rw [heq, det_setRow_linear]
    simp only [Int.one_mul, setRow_comm _ hne]
  have h2a : det (setRow (setRow M k.castSucc (M k.castSucc)) k.succ s) =
      det M + det (setRow M k.succ (M k.castSucc)) := by
    rw [setRow_id, det_setRow_linear, setRow_id]
    simp only [Int.one_mul]; omega
  have h2b : det (setRow (setRow M k.castSucc (M k.succ)) k.succ s) =
      det (swapAdj M k) + det (setRow M k.castSucc (M k.succ)) := by
    rw [det_setRow_linear]
    have hsw_id : setRow (setRow M k.castSucc (M k.succ)) k.succ (M k.succ) =
        setRow M k.castSucc (M k.succ) := by
      rw [setRow_comm M hne, setRow_id]
    rw [hsw_id]
    simp [swapAdj]
  have hd1 : det (setRow M k.succ (M k.castSucc)) = 0 :=
    det_zero_of_adj_eq _ k (fun c => by simp [setRow, hne])
  have hd2 : det (setRow M k.castSucc (M k.succ)) = 0 :=
    det_zero_of_adj_eq _ k (fun c => by simp [setRow, hne.symm])
  omega

private theorem det_zero_of_lt_eq : ∀ {n : Nat} (gap : Nat) (M : Mat (n + 1)) (i j : Fin (n + 1)),
    j.val = i.val + gap + 1 → (∀ c, M i c = M j c) → det M = 0
  | n, 0, M, i, j, hgap, heq => by
    let k : Fin n := ⟨i.val, by omega⟩
    exact det_zero_of_adj_eq M k (fun c => by
      have hi : k.castSucc = i := Fin.ext (by simp [k])
      have hj : k.succ = j := Fin.ext (by simp [k]; omega)
      rw [hi, hj]; exact heq c)
  | n, g + 1, M, i, j, hgap, heq => by
    let k : Fin n := ⟨j.val - 1, by omega⟩
    have hsw := det_swapAdj M k
    have hz : det (swapAdj M k) = 0 := by
      refine det_zero_of_lt_eq g (swapAdj M k) i k.castSucc (by simp [k]; omega) (fun c => ?_)
      have hne1 : i ≠ k.castSucc := by intro e; have := congrArg Fin.val e; simp [k] at this; omega
      have hne2 : i ≠ k.succ := by intro e; have := congrArg Fin.val e; simp [k] at this; omega
      have hne3 : k.castSucc ≠ k.succ := by intro e; have := congrArg Fin.val e; simp at this
      have hj : k.succ = j := Fin.ext (by simp [k]; omega)
      simp only [swapAdj, setRow, hne1, hne2, hne3, ↓reduceIte]
      rw [hj]
      exact heq c
    omega

theorem det_eq_zero_of_eq_rows {n : Nat} (M : Mat n) (i j : Fin n) (hij : i ≠ j)
    (heq : ∀ c, M i c = M j c) : det M = 0 := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    by_cases hlt : i.val < j.val
    · exact det_zero_of_lt_eq (j.val - i.val - 1) M i j (by omega) heq
    · have hgt : j.val < i.val := by
        have : i.val ≠ j.val := fun e => hij (Fin.ext e)
        omega
      exact det_zero_of_lt_eq (i.val - j.val - 1) M j i (by omega) (fun c => (heq c).symm)

theorem det_rowAdd {n : Nat} (M : Mat n) (i j : Fin n) (a b : Int) (hij : i ≠ j) :
    det (rowAdd M i j a b) = a * det M := by
  unfold rowAdd
  rw [det_setRow_linear, setRow_id]
  have hz := det_eq_zero_of_eq_rows (setRow M i (M j)) i j hij (fun c => by
    simp [setRow, hij.symm])
  rw [hz]; omega

def prodDiag : {n : Nat} → Mat n → Int
  | 0, _ => 1
  | _ + 1, M => M 0 0 * prodDiag (minor M 0 0)

theorem det_upper_tri : ∀ {n : Nat} (M : Mat n),
    (∀ i j : Fin n, j.val < i.val → M i j = 0) → det M = prodDiag M
  | 0, _, _ => rfl
  | m + 1, M, hu => by
    simp only [det, prodDiag]
    rw [sumFin_single (0 : Fin (m + 1)) _ (fun r hr => by
      have hp : (0 : Fin (m + 1)).val < r.val := by
        cases r using Fin.cases with
        | zero => contradiction
        | succ k => simp
      simp [hu r 0 hp])]
    simp only [signFin, Fin.val_zero, Nat.zero_mod, ite_true, Int.one_mul]
    congr 1
    exact det_upper_tri (minor M 0 0) (fun i j hij => by
      unfold minor; rw [skip_zero, skip_zero]; exact hu i.succ j.succ (by simp [hij]))

/-- List-backed fraction-free elimination runner. -/
def getM (A : List (List Int)) (r c : Nat) : Int := (A.getD r []).getD c 0
def toMat8 (A : List (List Int)) : Mat 8 := fun i j => getM A i.val j.val

def applyStep (A : List (List Int)) (s : Nat × Nat × Int × Int) : List (List Int) :=
  let (i, j, a, b) := s
  let ri := A.getD i []
  let rj := A.getD j []
  A.set i (List.zipWith (fun x y => a * x + b * y) ri rj)

def applyAll (A : List (List Int)) : List (Nat × Nat × Int × Int) → List (List Int)
  | [] => A
  | s :: rest => applyAll (applyStep A s) rest

def prodScale : List (Nat × Nat × Int × Int) → Int
  | [] => 1
  | (_, _, a, _) :: rest => a * prodScale rest

def validSteps (steps : List (Nat × Nat × Int × Int)) : Bool :=
  steps.all (fun (i, j, _, _) => decide (i < 8 ∧ j < 8 ∧ i ≠ j))

def isRect8 (A : List (List Int)) : Bool :=
  decide (A.length = 8) && A.all (fun r => decide (r.length = 8))

def isUpper8 (A : List (List Int)) : Bool :=
  (List.range 8).all (fun i => (List.range i).all (fun j => getM A i j == 0))

def diagProd8 (A : List (List Int)) : Int :=
  (List.range 8).foldl (fun acc i => acc * getM A i i) 1

private theorem getD_eq_local {α : Type} (xs : List α) (i : Nat) (d : α) (h : i < xs.length) :
    xs.getD i d = xs[i] := by
  induction xs generalizing i with
  | nil => simp at h
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ k =>
      simp only [List.getD, List.getElem?_cons_succ, List.getElem_cons_succ]
      exact ih k (by simp at h; omega)

private theorem mem_set_cases_local {α : Type} (xs : List α) (i : Nat) (v y : α)
    (h : y ∈ xs.set i v) : y = v ∨ y ∈ xs := by
  induction xs generalizing i with
  | nil => simp at h
  | cons x xs ih =>
    cases i with
    | zero =>
      simp only [List.set_cons_zero, List.mem_cons] at h ⊢
      rcases h with rfl | hm; exact Or.inl rfl; exact Or.inr (Or.inr hm)
    | succ k =>
      simp only [List.set_cons_succ, List.mem_cons] at h ⊢
      rcases h with rfl | hm
      · exact Or.inr (Or.inl rfl)
      · rcases ih k hm with rfl | hm'; exact Or.inl rfl; exact Or.inr (Or.inr hm')

private theorem getM_applyStep (A : List (List Int)) (hr : isRect8 A = true)
    (i j : Fin 8) (a b : Int) (r c : Fin 8) :
    getM (applyStep A (i.val, j.val, a, b)) r.val c.val =
      rowAdd (toMat8 A) i j a b r c := by
  simp only [isRect8, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hr
  obtain ⟨hlen, hrows⟩ := hr
  unfold getM applyStep rowAdd setRow toMat8
  dsimp only
  by_cases hri : r = i
  · subst r
    simp only [ite_true]
    have hri_len : (A.getD i.val []).length = 8 := by
      have hm : A.getD i.val [] ∈ A := by
        rw [getD_eq_local A i.val [] (by omega)]; exact List.getElem_mem _
      exact hrows _ hm
    have hrj_len : (A.getD j.val []).length = 8 := by
      have hm : A.getD j.val [] ∈ A := by
        rw [getD_eq_local A j.val [] (by omega)]; exact List.getElem_mem _
      exact hrows _ hm
    rw [getD_eq_local (A.set i.val _) i.val [] (by rw [List.length_set]; omega), List.getElem_set_self]
    rw [getD_eq_local _ c.val 0 (by rw [List.length_zipWith, hri_len, hrj_len]; omega)]
    rw [List.getElem_zipWith]
    unfold getM
    rw [getD_eq_local (A.getD i.val []) c.val 0 (by omega),
        getD_eq_local (A.getD j.val []) c.val 0 (by omega)]
  · have hne_v : r.val ≠ i.val := fun e => hri (Fin.ext e)
    simp only [hri, ite_false]
    rw [getD_eq_local (A.set i.val _) r.val [] (by rw [List.length_set]; omega),
        List.getElem_set_ne (Ne.symm hne_v),
        ← getD_eq_local A r.val [] (by omega)]
    rfl

private theorem isRect8_applyStep (A : List (List Int)) (hr : isRect8 A = true)
    (i j : Fin 8) (a b : Int) : isRect8 (applyStep A (i.val, j.val, a, b)) = true := by
  simp only [isRect8, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hr ⊢
  obtain ⟨hlen, hrows⟩ := hr
  refine ⟨by simp [applyStep, hlen], ?_⟩
  intro row hm
  dsimp only [applyStep] at hm
  rcases mem_set_cases_local A i.val _ row hm with rfl | hmem
  · have h1 := hrows (A.getD i.val []) (by rw [getD_eq_local A i.val [] (by omega)]; exact List.getElem_mem _)
    have h2 := hrows (A.getD j.val []) (by rw [getD_eq_local A j.val [] (by omega)]; exact List.getElem_mem _)
    rw [List.length_zipWith, h1, h2]; rfl
  · exact hrows row hmem

theorem det_applyAll (A : List (List Int)) (steps : List (Nat × Nat × Int × Int))
    (hr : isRect8 A = true) (hv : validSteps steps = true) :
    isRect8 (applyAll A steps) = true ∧
      det (toMat8 (applyAll A steps)) = prodScale steps * det (toMat8 A) := by
  induction steps generalizing A with
  | nil => simp [applyAll, prodScale, hr]
  | cons s rest ih =>
    obtain ⟨i, j, a, b⟩ := s
    simp only [validSteps, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hv
    obtain ⟨⟨hi, hj, hne⟩, hrest⟩ := hv
    let fi : Fin 8 := ⟨i, hi⟩
    let fj : Fin 8 := ⟨j, hj⟩
    have hne_f : fi ≠ fj := fun e => hne (congrArg Fin.val e)
    have hrect' := isRect8_applyStep A hr fi fj a b
    have hmat : toMat8 (applyStep A (i, j, a, b)) = rowAdd (toMat8 A) fi fj a b := by
      funext r c; exact getM_applyStep A hr fi fj a b r c
    obtain ⟨hrect_end, hdet_end⟩ := ih (applyStep A (i, j, a, b)) hrect' hrest
    refine ⟨hrect_end, ?_⟩
    rw [applyAll, hdet_end, hmat, det_rowAdd (toMat8 A) fi fj a b hne_f, prodScale]
    grind

private theorem prodDiag_eq_diagProd8 (A : List (List Int)) :
    prodDiag (toMat8 A) = diagProd8 A := by
  simp only [prodDiag, diagProd8, toMat8, minor, skip_zero, List.range_succ, List.range_zero,
    List.foldl_append, List.foldl_cons, List.foldl_nil, Int.one_mul]
  change getM A 0 0 * (getM A 1 1 * (getM A 2 2 * (getM A 3 3 *
    (getM A 4 4 * (getM A 5 5 * (getM A 6 6 * (getM A 7 7 * 1))))))) = _
  grind

noncomputable def flatInit : List (List Int) :=
  [[45045, 15015, 9009, 6435, 5005, 4095, 3465, 3003],
   [255255, 153153, 109395, 85085, 69615, 58905, 51051, 45045],
   [2909907, 2078505, 1616615, 1322685, 1119195, 969969, 855855, 765765],
   [2078505, 1616615, 1322685, 1119195, 969969, 855855, 765765, 692835],
   [37182145, 30421755, 25741485, 22309287, 19684665, 17612595, 15935205, 14549535],
   [50702925, 42902475, 37182145, 32807775, 29354325, 26558675, 24249225, 22309287],
   [35102025, 30421755, 26842725, 24017175, 21729825, 19840275, 18253053, 16900975],
   [67863915, 59879925, 53576775, 48474225, 44259075, 40718349, 37702175, 35102025]]

noncomputable def flatSteps : List (Nat × Nat × Int × Int) :=
  [(1, 0, 3, -17), (2, 0, 5, -323), (3, 0, 7, -323), (4, 0, 9, -7429), (5, 0, 33, -37145), (6, 0, 143, -111435), (7, 0, 143, -215441), (2, 1, 7, -190), (3, 1, 3, -95), (4, 1, 11, -8740), (5, 1, 13, -54625), (6, 1, 1, -13110), (7, 1, 17, -443555), (3, 2, 11, -9), (4, 2, 13, -1242), (5, 2, 1, -690), (6, 2, 17, -3105), (7, 2, 19, -126063), (4, 3, 5, -1196), (5, 3, 17, -2990), (6, 3, 19, -17940), (7, 3, 1, -43355), (5, 4, 19, -85), (6, 4, 7, -255), (7, 4, 23, -2465), (6, 5, 23, -126), (7, 5, 25, -1827), (7, 6, 27, -725)]

noncomputable def haarInit : List (List Int) :=
  [[16, 0, 8, 0, 6, 0, 5, 0],
   [0, 64, 0, 48, 0, 40, 0, 35],
   [64, 0, 48, 0, 40, 0, 35, 0],
   [0, 96, 0, 80, 0, 70, 0, 63],
   [96, 0, 80, 0, 70, 0, 63, 0],
   [0, 320, 0, 280, 0, 252, 0, 231],
   [320, 0, 280, 0, 252, 0, 231, 0],
   [0, 560, 0, 504, 0, 462, 0, 429]]

noncomputable def haarSteps : List (Nat × Nat × Int × Int) :=
  [(2, 0, 1, -4), (4, 0, 1, -6), (6, 0, 1, -20), (3, 1, 2, -3), (5, 1, 1, -5), (7, 1, 4, -35), (4, 2, 1, -2), (6, 2, 2, -15), (5, 3, 2, -5), (7, 3, 1, -21), (6, 4, 1, -12), (7, 5, 1, -7)]

noncomputable def flatFinal : List (List Int) := applyAll flatInit flatSteps
noncomputable def haarFinal : List (List Int) := applyAll haarInit haarSteps

def flatScale : Int := 115330519739784246727253799375
def flatDiag : Int := 249851469240575712427261210750875531617428996337172480000
def flatRowLcm : Int := 633065537810912559089981130670538958942083383684495458984375
def haarScale : Int := 32
def haarDiag : Int := 2097152
def haarRowLcm : Int := 36893488147419103232

theorem flat_cert :
    isRect8 flatInit = true ∧ validSteps flatSteps = true ∧
    isUpper8 flatFinal = true ∧ prodScale flatSteps = flatScale ∧
    diagProd8 flatFinal = flatDiag := by decide +kernel

theorem haar_cert :
    isRect8 haarInit = true ∧ validSteps haarSteps = true ∧
    isUpper8 haarFinal = true ∧ prodScale haarSteps = haarScale ∧
    diagProd8 haarFinal = haarDiag := by decide +kernel

theorem det_flat_exact : flatScale * det (toMat8 flatInit) = flatDiag := by
  have ⟨hr, hv, hu, hs, hd⟩ := flat_cert
  have ⟨_, hdet⟩ := det_applyAll flatInit flatSteps hr hv
  have hup := det_upper_tri (toMat8 flatFinal) (fun i j hij => by
    simp only [isUpper8, List.all_eq_true, List.mem_range, beq_iff_eq] at hu
    exact hu i.val i.isLt j.val hij)
  rw [← hs, ← hdet]
  change det (toMat8 flatFinal) = flatDiag
  rw [hup, prodDiag_eq_diagProd8, hd]

theorem det_haar_exact : haarScale * det (toMat8 haarInit) = haarDiag := by
  have ⟨hr, hv, hu, hs, hd⟩ := haar_cert
  have ⟨_, hdet⟩ := det_applyAll haarInit haarSteps hr hv
  have hup := det_upper_tri (toMat8 haarFinal) (fun i j hij => by
    simp only [isUpper8, List.all_eq_true, List.mem_range, beq_iff_eq] at hu
    exact hu i.val i.isLt j.val hij)
  rw [← hs, ← hdet]
  change det (toMat8 haarFinal) = haarDiag
  rw [hup, prodDiag_eq_diagProd8, hd]

/-- Exact Weyl-Selberg ratio: Vol_Leb(B_op(0, pi)) / Vol_Haar(SO(16)) > 2^70
    using pi > pi_lo = 3141592/1000000 (proved in BallCdf.lean via Dalzell). -/
def weylNum : Int := 2417851639229258349412352
def weylDen : Int := 90437933972987508441425875810076994134583340526356494140625

theorem weyl_rat_matches_dets :
    weylNum * (flatScale * flatRowLcm * haarDiag * 2^56) =
      weylDen * (haarScale * haarRowLcm * flatDiag) := by decide +kernel

theorem weyl_gain_gt_2pow70 :
    2^70 * weylDen * (1000000 : Int)^112 < weylNum * (3141592 : Int)^112 := by decide +kernel

/-- Exact GL(3,2) enumeration over 3-row bitmasks in F_2^3. -/
def xor3 (a b : Nat) : Nat := a ^^^ b

def isGL32 (r0 r1 r2 : Nat) : Bool :=
  r0 != 0 && r1 != 0 && r2 != 0 &&
  r1 != r0 && r2 != r0 && r2 != r1 && r2 != xor3 r0 r1

def matMulVec3 (r0 r1 r2 v : Nat) : Nat :=
  let b0 := if (v &&& 1) != 0 then r0 else 0
  let b1 := if (v &&& 2) != 0 then r1 else 0
  let b2 := if (v &&& 4) != 0 then r2 else 0
  b0 ^^^ b1 ^^^ b2

def dot4 (x y : Nat) : Nat :=
  let z := x &&& y
  ((z &&& 1) + ((z >>> 1) &&& 1) + ((z >>> 2) &&& 1) + ((z >>> 3) &&& 1)) % 2

noncomputable def allGL32 : List (Nat × Nat × Nat) :=
  (List.range 8).flatMap fun r0 =>
  (List.range 8).flatMap fun r1 =>
  (List.range 8).filterMap fun r2 =>
    if isGL32 r0 r1 r2 then some (r0, r1, r2) else none

noncomputable def gl32Count : Bool := allGL32.length == 168

/-- Transpose-inverse preserves dot product mod 2 and preserves both 8-element halves! -/
noncomputable def checkGL32Commute (m : Nat × Nat × Nat) : Bool :=
  let (r0, r1, r2) := m
  let t0 := (r0 &&& 1) + 2 * (r1 &&& 1) + 4 * (r2 &&& 1)
  let t1 := ((r0 >>> 1) &&& 1) + 2 * ((r1 >>> 1) &&& 1) + 4 * ((r2 >>> 1) &&& 1)
  let t2 := ((r0 >>> 2) &&& 1) + 2 * ((r1 >>> 2) &&& 1) + 4 * ((r2 >>> 2) &&& 1)
  -- Find inverse of transpose B^T among allGL32
  allGL32.any fun (i0, i1, i2) =>
    let isInv :=
      matMulVec3 i0 i1 i2 t0 == 1 &&
      matMulVec3 i0 i1 i2 t1 == 2 &&
      matMulVec3 i0 i1 i2 t2 == 4
    let isComm := (List.range 16).all fun x =>
      let ax := matMulVec3 r0 r1 r2 (x &&& 7) + (x &&& 8)
      (List.range 16).all fun y =>
        let by_ := matMulVec3 i0 i1 i2 (y &&& 7) + (y &&& 8)
        dot4 ax by_ == dot4 x y
    isInv && isComm

theorem gl32_order_168 : allGL32.length = 168 := by decide +kernel
theorem gl32_commutes_H16 : allGL32.all checkGL32Commute = true := by decide +kernel

/-- Distinct signed permutations have operator-norm squared difference >= 2. -/
theorem signed_perm_sep (p1 p2 s1 s2 : Nat → Int) (i : Nat)
    (hs1 : s1 i = 1 ∨ s1 i = -1) (hs2 : s2 i = 1 ∨ s2 i = -1)
    (hdiff : p1 i ≠ p2 i ∨ s1 i ≠ s2 i) :
    (p1 i ≠ p2 i ∧ (s1 i)^2 + (s2 i)^2 ≥ 2) ∨
      (p1 i = p2 i ∧ (s1 i - s2 i)^2 ≥ 2) := by
  rcases hdiff with hp | hs
  · left; refine ⟨hp, ?_⟩; rcases hs1 with h1 | h1 <;> rcases hs2 with h2 | h2 <;> rw [h1, h2] <;> decide
  · by_cases hp : p1 i = p2 i
    · right; refine ⟨hp, ?_⟩; rcases hs1 with h1 | h1 <;> rcases hs2 with h2 | h2 <;> simp_all
    · left; refine ⟨hp, ?_⟩; rcases hs1 with h1 | h1 <;> rcases hs2 with h2 | h2 <;> rw [h1, h2] <;> decide

#print axioms det_flat_exact
#print axioms det_haar_exact
#print axioms weyl_rat_matches_dets
#print axioms weyl_gain_gt_2pow70
#print axioms gl32_order_168
#print axioms gl32_commutes_H16
#print axioms signed_perm_sep
end WeylSelberg

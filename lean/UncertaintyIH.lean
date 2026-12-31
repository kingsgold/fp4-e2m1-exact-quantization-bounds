import Init

namespace UncertaintyIH

def sumFin : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | _ + 1, f => f 0 + sumFin (fun i => f i.succ)

def hadSign (i j : Fin 16) : Int :=
  let z := i.val &&& j.val
  if (((z &&& 1) + ((z >>> 1) &&& 1) + ((z >>> 2) &&& 1) + ((z >>> 3) &&& 1)) % 2) = 0
  then 1 else -1

def h16 (w : Fin 16 → Int) (i : Fin 16) : Int :=
  sumFin (fun j => hadSign i j * w j)

private theorem hadSign_sq (i j : Fin 16) : hadSign i j = 1 ∨ hadSign i j = -1 := by
  unfold hadSign; dsimp only; split <;> simp

private theorem abs_had_mul (i j : Fin 16) (x : Int) :
    ((hadSign i j * x).natAbs : Int) = (x.natAbs : Int) := by
  rcases hadSign_sq i j with h | h <;> rw [h] <;> omega

private theorem natAbs_sumFin_le {n : Nat} (f : Fin n → Int) :
    ((sumFin f).natAbs : Int) ≤ sumFin (fun i => (f i).natAbs) := by
  induction n with
  | zero => simp [sumFin]
  | succ k ih =>
    simp only [sumFin]
    have h1 := ih (fun i => f i.succ)
    omega

theorem h16_abs_le_l1 (w : Fin 16 → Int) (i : Fin 16) :
    ((h16 w i).natAbs : Int) ≤ sumFin (fun j => (w j).natAbs) := by
  unfold h16
  have h1 := natAbs_sumFin_le (fun j => hadSign i j * w j)
  have h2 : sumFin (fun j => (hadSign i j * w j).natAbs) = sumFin (fun j => (w j).natAbs) := by
    have : ∀ m (g : Fin m → Int) (h : Fin m → Int), (∀ k, g k = h k) → sumFin g = sumFin h := by
      intro m; induction m with
      | zero => intros; rfl
      | succ k ih => intro g h he; simp only [sumFin, he 0, ih _ _ (fun j => he j.succ)]
    exact this 16 _ _ (fun j => abs_had_mul i j (w j))
  omega

private theorem had_ortho (i k : Fin 16) :
    sumFin (fun j => hadSign i j * hadSign j k) = if i = k then 16 else 0 := by
  revert i k; decide +kernel

private theorem sumFin_swap16 (f : Fin 16 → Fin 16 → Int) :
    sumFin (fun j => sumFin (fun k => f j k)) = sumFin (fun k => sumFin (fun j => f j k)) := by
  have add : ∀ n (g h : Fin n → Int), sumFin (fun i => g i + h i) = sumFin g + sumFin h := by
    intro n; induction n with
    | zero => intros; rfl
    | succ m ih => intro g h; simp only [sumFin, ih]; omega
  have gen : ∀ n (g : Fin n → Fin n → Int),
      sumFin (fun j => sumFin (fun k => g j k)) = sumFin (fun k => sumFin (fun j => g j k)) := by
    intro n; induction n with
    | zero => intros; rfl
    | succ m ih =>
      intro g; simp only [sumFin]; rw [add, add, ih]; omega
  exact gen 16 f

private theorem sumFin_mul_left16 (a : Int) (f : Fin 16 → Int) :
    sumFin (fun i => a * f i) = a * sumFin f := by
  have gen : ∀ n (g : Fin n → Int), sumFin (fun i => a * g i) = a * sumFin g := by
    intro n; induction n with
    | zero => intro _; simp [sumFin]
    | succ m ih => intro g; simp only [sumFin, ih, Int.mul_add]
  exact gen 16 f

private theorem sumFin_mul_right16 (f : Fin 16 → Int) (a : Int) :
    sumFin (fun i => f i * a) = sumFin f * a := by
  have gen : ∀ n (g : Fin n → Int), sumFin (fun i => g i * a) = sumFin g * a := by
    intro n; induction n with
    | zero => intro _; simp [sumFin]
    | succ m ih => intro g; simp only [sumFin, ih, Int.add_mul]
  exact gen 16 f

theorem h16_involution (w : Fin 16 → Int) (i : Fin 16) : h16 (h16 w) i = 16 * w i := by
  unfold h16
  have step1 : sumFin (fun j => hadSign i j * sumFin (fun k => hadSign j k * w k)) =
      sumFin (fun j => sumFin (fun k => (hadSign i j * hadSign j k) * w k)) := by
    congr 1; funext j; rw [← sumFin_mul_left16]; congr 1; funext k; grind
  rw [step1, sumFin_swap16]
  have step2 : sumFin (fun k => sumFin (fun j => (hadSign i j * hadSign j k) * w k)) =
      sumFin (fun k => (if i = k then (16 : Int) else 0) * w k) := by
    congr 1; funext k; rw [sumFin_mul_right16, had_ortho]
  rw [step2]
  have pick : ∀ (n : Nat) (idx : Fin n) (f : Fin n → Int),
      sumFin (fun k => if idx = k then f k else 0) = f idx := by
    intro n; induction n with
    | zero => intro idx; exact Fin.elim0 idx
    | succ m ih =>
      intro idx f
      cases idx using Fin.cases with
      | zero =>
        simp only [sumFin, ite_true]
        have hz : ∀ g : Fin m → Int, (∀ k, g k = 0) → sumFin g = 0 := by
          clear ih f
          intro g hg; induction m with
          | zero => rfl
          | succ m' ih' => simp only [sumFin, hg 0, Int.zero_add]; exact ih' _ (fun k => hg k.succ)
        rw [hz _ (fun k => by simp [(Fin.succ_ne_zero k).symm])]; omega
      | succ k' =>
        simp only [sumFin, Fin.succ_ne_zero, ↓reduceIte, Int.zero_add]
        simpa [Fin.succ_inj] using ih k' (fun k => f k.succ)
  have hrew : (fun k : Fin 16 => (if i = k then (16 : Int) else 0) * w k) =
      (fun k : Fin 16 => if i = k then 16 * w k else 0) := by
    funext k; by_cases h : i = k <;> simp [h]
  rw [hrew, pick]

/-- Exact L1/L_inf Hadamard uncertainty theorem for ALL integer 16-vectors:
    choosing the branch u in {w, H16 w} with smaller peak gives sum |u_j| >= 4 * peak. -/
theorem uncertainty_l1 (w : Fin 16 → Int) (mW mH : Int)
    (hmW_mem : ∃ i, ((w i).natAbs : Int) = mW)
    (hmH_mem : ∃ i, ((h16 w i).natAbs : Int) = mH) :
    (4 * mW ≤ mH ∧ 4 * mW ≤ sumFin (fun j => (w j).natAbs)) ∨
    (mH ≤ 4 * mW ∧ 4 * mH ≤ sumFin (fun j => (h16 w j).natAbs)) := by
  by_cases h : 4 * mW ≤ mH
  · left
    obtain ⟨i, hi⟩ := hmH_mem
    have hb := h16_abs_le_l1 w i
    omega
  · right
    obtain ⟨i, hi⟩ := hmW_mem
    have hb := h16_abs_le_l1 (h16 w) i
    rw [h16_involution w i] at hb
    have hmul : ((16 * w i).natAbs : Int) = 16 * ((w i).natAbs : Int) := by omega
    omega

/-- L1-penalized secant-chord verification of L(I, H16) <= 169/10000 for ALL real/rational rows. -/
def ampU : Int := 256
def alphaN : Int := 67
def alphaD : Int := 2048
def sumW : Int := 501
def peakU : Int := 1536
def cTail : Int := 42581226784768
def cPeak : Int := -640410978353152

def digit (k : Nat) : Int :=
  match k with
  | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 6 | 6 => 8 | 7 => 12
  | _ => 0

def err1 (d x y : Int) : Int := 10000 * alphaD * (x - d * y)^2 - 169 * alphaD * x^2

def best1 (lu : Int) (d x : Int) : Int :=
  let f := fun k => err1 d x (lu * digit k)
  min (min (min (f 0) (f 1)) (min (f 2) (f 3)))
      (min (min (f 4) (f 5)) (min (f 6) (f 7)))

theorem best1_le (lu k : Int) (kn : Nat) (d x : Int) (he : digit kn = k) :
    best1 lu d x ≤ err1 d x (lu * k) := by
  subst he; unfold best1 digit
  match kn with
  | 0 => exact Int.le_trans (Int.min_le_left _ _) (Int.le_trans (Int.min_le_left _ _) (Int.min_le_left _ _))
  | 1 => exact Int.le_trans (Int.min_le_left _ _) (Int.le_trans (Int.min_le_left _ _) (Int.min_le_right _ _))
  | 2 => exact Int.le_trans (Int.min_le_left _ _) (Int.le_trans (Int.min_le_right _ _) (Int.min_le_left _ _))
  | 3 => exact Int.le_trans (Int.min_le_left _ _) (Int.le_trans (Int.min_le_right _ _) (Int.min_le_right _ _))
  | 4 => exact Int.le_trans (Int.min_le_right _ _) (Int.le_trans (Int.min_le_left _ _) (Int.min_le_left _ _))
  | 5 => exact Int.le_trans (Int.min_le_right _ _) (Int.le_trans (Int.min_le_left _ _) (Int.min_le_right _ _))
  | 6 => exact Int.le_trans (Int.min_le_right _ _) (Int.le_trans (Int.min_le_right _ _) (Int.min_le_left _ _))
  | 7 => exact Int.le_trans (Int.min_le_right _ _) (Int.le_trans (Int.min_le_right _ _) (Int.min_le_right _ _))
  | _ + 8 => exact Int.le_trans (Int.min_le_left _ _) (Int.le_trans (Int.min_le_left _ _) (Int.min_le_left _ _))

abbrev Mix := List (Int × Int)

def mixErr (d x : Int) : Mix → Int
  | [] => 0
  | (lu, w) :: rest => w * best1 lu d x + mixErr d x rest

def linPen : Int := 10000 * sumW * alphaN * ampU

def pricedTail (ms : Mix) (d x : Int) : Int := mixErr d x ms + linPen * d * x
def pricedPeak (ms : Mix) (d x : Int) : Int := mixErr d x ms - 3 * linPen * d * x

def billErr (x : Int) : Mix → Nat → Int
  | [], _ => 0
  | (lu, w) :: rest, bits => w * err1 1 x (lu * digit (bits % 8)) + billErr x rest (bits / 8)

def billTail (ms : Mix) (x : Int) (bits : Nat) : Int := billErr x ms bits + linPen * x

theorem secant_err1 (x y l r d : Int) (hl : l * d ≤ x) (hr : x ≤ r * d) :
    (r * d - l * d) * err1 d x y ≤
    (r * d - x) * d^2 * err1 1 l y + (x - l * d) * d^2 * err1 1 r y := by
  have hp := Int.mul_nonneg (Int.mul_nonneg (Int.sub_nonneg.mpr hr)
    (Int.sub_nonneg.mpr hl)) (Int.sub_nonneg.mpr (Int.le_trans hl hr))
  unfold err1
  have had : 0 < alphaD := by decide
  have hm := Int.mul_nonneg (Int.le_of_lt had) hp
  grind

theorem chord_tail (ms : Mix) (bits : Nat) (x l r d : Int)
    (hw : ms.all (fun p => decide (0 ≤ p.2)) = true)
    (hl : l * d ≤ x) (hr : x ≤ r * d) :
    (r * d - l * d) * pricedTail ms d x ≤
    (r * d - x) * d^2 * billTail ms l bits + (x - l * d) * d^2 * billTail ms r bits := by
  have hmix : (r * d - l * d) * mixErr d x ms ≤
      (r * d - x) * d^2 * billErr l ms bits + (x - l * d) * d^2 * billErr r ms bits := by
    induction ms generalizing bits with
    | nil => simp [mixErr, billErr]
    | cons p rest ih =>
      obtain ⟨lu, w⟩ := p
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hw
      have hbl := Int.mul_le_mul_of_nonneg_left (best1_le lu _ (bits % 8) d x rfl)
        (Int.sub_nonneg.mpr (Int.le_trans hl hr))
      have hsc := Int.mul_le_mul_of_nonneg_left (Int.le_trans hbl (secant_err1 x _ l r d hl hr)) hw.1
      have hih := ih (bits / 8) hw.2
      simp only [mixErr, billErr]
      grind
  unfold pricedTail billTail
  grind

def coversTail (ms : Mix) (cap hi : Int) : Int → List (Int × Nat) → Bool
  | _, [] => false
  | lo, (r, bits) :: rest =>
    decide (lo < r ∧ billTail ms lo bits ≤ cap ∧ billTail ms r bits ≤ cap) &&
      (decide (r = hi) || coversTail ms cap hi r rest)

theorem interval_tail (ms : Mix) (ps : List (Int × Nat)) (d x cap lo hi : Int)
    (hd : 0 < d) (hw : ms.all (fun p => decide (0 ≤ p.2)) = true)
    (hl : lo * d ≤ x) (hh : x ≤ hi * d)
    (ok : coversTail ms cap hi lo ps = true) : pricedTail ms d x ≤ cap * d^2 := by
  induction ps generalizing lo with
  | nil => simp [coversTail] at ok
  | cons p rest ih =>
    obtain ⟨r, bits⟩ := p
    simp only [coversTail, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨lr, lc, rc⟩, next⟩ := ok
    by_cases hx : x ≤ r * d
    · have hch := chord_tail ms bits x lo r d hw hl hx
      have hl' := Int.mul_le_mul_of_nonneg_left lc
        (Int.mul_nonneg (Int.sub_nonneg.mpr hx) (Int.mul_nonneg (Int.le_of_lt hd) (Int.le_of_lt hd)))
      have hr' := Int.mul_le_mul_of_nonneg_left rc
        (Int.mul_nonneg (Int.sub_nonneg.mpr hl) (Int.mul_nonneg (Int.le_of_lt hd) (Int.le_of_lt hd)))
      have hpos : 0 < r * d - lo * d := Int.sub_pos_of_lt (Int.mul_lt_mul_of_pos_right lr hd)
      apply Int.le_of_mul_le_mul_left _ hpos
      grind
    · rcases next with eq | more
      · subst r; exact False.elim (hx hh)
      · exact ih r (by omega) more

def scalesMix : Mix :=
  [(110, 63), (112, 22), (114, 22), (116, 21), (118, 21), (120, 20), (122, 23), (130, 5), (132, 23), (134, 29), (136, 25), (138, 45), (140, 15), (178, 28), (180, 19), (182, 19), (184, 27), (202, 74)]

noncomputable def tailPieces : List (Int × Nat) :=
  [(55, 0), (56, 1), (57, 9), (58, 73), (59, 585), (60, 4681), (61, 37449), (65, 299593), (66, 2396745), (67, 19173961), (68, 153391689), (69, 1227133513), (70, 9817068105), (89, 78536544841), (90, 628292358729), (91, 5026338869833), (92, 40210710958665), (101, 321685687669321), (165, 2573485501354569), (168, 2573485501354570), (171, 2573485501354578), (174, 2573485501354642), (177, 2573485501355154), (180, 2573485501359250), (183, 2573485501392018), (195, 2573485501654162), (198, 2573485503751314), (201, 2573485520528530), (204, 2573485654746258), (207, 2573486728488082), (210, 2573495318422674), (267, 2573564037899410), (270, 2574113793713298), (273, 2578511840224402), (275, 2613696212313234), (276, 2613696212313235), (280, 2895171189023891), (285, 2895171189023899), (290, 2895171189023963), (295, 2895171189024475), (300, 2895171189028571), (303, 2895171189061339), (305, 5146971002746587), (325, 5146971003008731), (330, 5146971005105883), (335, 5146971021883099), (340, 5146971156100827), (345, 5146972229842651), (350, 5146980819777243), (385, 5147049539253979), (392, 5147049539253980), (399, 5147049539253988), (406, 5147049539254052), (413, 5147049539254564), (420, 5147049539258660), (427, 5147049539291428), (445, 5147049539553572), (450, 5147599295367460), (455, 5151997341878564), (460, 5187181716064548), (462, 5468656692775204), (469, 5468656709552420), (476, 5468656843770148), (483, 5468657917511972), (490, 5468666507446564), (505, 5468735226923300), (550, 7720535040608548), (560, 7720535040608549), (570, 7720535040608557), (580, 7720535040608621), (590, 7720535040609133), (600, 7720535040613229), (610, 7720535040645997), (623, 7720535040908141), (630, 7721084796722029), (637, 7725482843233133), (644, 7760667215321965), (650, 8042142192032621), (660, 8042142194129773), (670, 8042142210906989), (680, 8042142345124717), (690, 8042143418866541), (700, 8042152008801133), (707, 8042220728277869), (770, 10294020541963117), (784, 10294020541963118), (798, 10294020541963126), (812, 10294020541963190), (826, 10294020541963702), (840, 10294020541967798), (854, 10294020542000566), (890, 10294020542262710), (900, 10294570298076598), (910, 10298968344587702), (920, 10334152718773686), (924, 10615627695484342), (938, 10615627712261558), (952, 10615627846479286), (966, 10615628920221110), (980, 10615637510155702), (1010, 10615706229632438), (1100, 12867506043317686), (1120, 12867506043317687), (1140, 12867506043317695), (1160, 12867506043317759), (1180, 12867506043318271), (1200, 12867506043322367), (1220, 12867506043355135), (1246, 12867506043617279), (1260, 12868055799431167), (1274, 12872453845942271), (1288, 12907638218031103), (1300, 13189113194741759), (1320, 13189113196838911), (1340, 13189113213616127), (1360, 13189113347833855), (1380, 13189114421575679), (1400, 13189123011510271), (1414, 13189191730987007), (1536, 15440991544672255)]

def peakCodes : Nat := 15440991544672255

theorem cert_check :
    scalesMix.all (fun p => decide (0 < p.2)) = true ∧
    cPeak + 15 * cTail ≤ 0 ∧
    billErr peakU scalesMix peakCodes - 3 * linPen * peakU ≤ cPeak ∧
    coversTail scalesMix cTail peakU 0 tailPieces = true := by decide +kernel

private theorem row_sum_le_15 (xs : List Int) (d : Int)
    (h : ∀ x ∈ xs, pricedTail scalesMix d x ≤ cTail * d^2) :
    xs.foldl (fun acc x => acc + pricedTail scalesMix d x) 0 ≤ (xs.length : Int) * (cTail * d^2) := by
  have gen : ∀ (ys : List Int) (acc : Int),
      (∀ x ∈ ys, pricedTail scalesMix d x ≤ cTail * d^2) →
      ys.foldl (fun a x => a + pricedTail scalesMix d x) acc ≤ acc + (ys.length : Int) * (cTail * d^2) := by
    intro ys; induction ys with
    | nil => intro acc _; simp
    | cons y ys ih =>
      intro acc hy
      simp only [List.foldl_cons, List.length_cons, Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
      have h1 := hy y (by simp)
      have h2 := ih (acc + pricedTail scalesMix d y) (fun z hz => hy z (by simp [hz]))
      omega
  have := gen xs 0 h
  omega

/-- Homogeneous scaling of mixErr: peak at peakU * d equals d^2 * billErr peakU. -/
private theorem mixErr_scale_le (ms : Mix) (bits : Nat) (d x : Int)
    (hw : ms.all (fun p => decide (0 ≤ p.2)) = true) :
    mixErr d (x * d) ms ≤ d^2 * billErr x ms bits := by
  induction ms generalizing bits with
  | nil => simp [mixErr, billErr]
  | cons p rest ih =>
    obtain ⟨lu, w⟩ := p
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hw
    have h1 := best1_le lu _ (bits % 8) d (x * d) rfl
    have heq : err1 d (x * d) (lu * digit (bits % 8)) =
        d^2 * err1 1 x (lu * digit (bits % 8)) := by
      unfold err1; grind
    have hw1 := Int.mul_le_mul_of_nonneg_left (by rw [heq] at h1; exact h1 : best1 lu d (x * d) ≤ d^2 * err1 1 x _) hw.1
    have hih := ih (bits / 8) hw.2
    simp only [mixErr, billErr]; grind

/-- Main theorem (arbitrary positive common denominator d):
    for any 15 tail magnitudes in [0, 6] satisfying sum x_i >= 3 * 6 = 18,
    the weighted mixture (and hence some single common scale in scalesMix) achieves L <= 169/10000. -/
theorem adaptive_ih_free_upper (d : Int) (ts : List Int) (hd : 0 < d) (hlen : ts.length = 15)
    (hb : ∀ x ∈ ts, 0 ≤ x ∧ x ≤ peakU * d)
    (hl1 : 3 * (peakU * d) ≤ ts.foldl (· + ·) 0) :
    pricedPeak scalesMix d (peakU * d) +
      ts.foldl (fun acc x => acc + pricedTail scalesMix d x) 0 ≤ 0 ∧
    (∀ (s_raw : Int), s_raw = mixErr d (peakU * d) scalesMix +
      ts.foldl (fun acc x => acc + mixErr d x scalesMix) 0 → s_raw ≤ 0) := by
  have ⟨hw_pos, hbud, hpk, hcov⟩ := cert_check
  have hw_nn : scalesMix.all (fun p => decide (0 ≤ p.2)) = true := by
    rw [List.all_eq_true] at hw_pos ⊢
    intro p hp; have := hw_pos p hp; simp only [decide_eq_true_eq] at *; omega
  have hpk_d : pricedPeak scalesMix d (peakU * d) ≤ cPeak * d^2 := by
    unfold pricedPeak
    have hms := mixErr_scale_le scalesMix peakCodes d peakU hw_nn
    have hd2 : 0 ≤ d^2 := Int.sq_nonneg d
    have hmul := Int.mul_le_mul_of_nonneg_left hpk hd2
    grind
  have hts : ts.foldl (fun acc x => acc + pricedTail scalesMix d x) 0 ≤ 15 * (cTail * d^2) := by
    have := row_sum_le_15 ts d (fun x hx => interval_tail scalesMix tailPieces d x cTail 0 peakU
      hd hw_nn (by have := (hb x hx).1; omega) (hb x hx).2 hcov)
    rw [hlen] at this; exact this
  have hmain : pricedPeak scalesMix d (peakU * d) +
      ts.foldl (fun acc x => acc + pricedTail scalesMix d x) 0 ≤ 0 := by
    have hd2 : 0 ≤ d^2 := Int.sq_nonneg d
    have hbud_d := Int.mul_le_mul_of_nonneg_right hbud hd2
    grind
  refine ⟨hmain, ?_⟩
  intro s_raw hs_raw
  have hsplit : ∀ (ys : List Int) (a1 a2 : Int),
      ys.foldl (fun a x => a + pricedTail scalesMix d x) (a1 + linPen * d * a2) =
      ys.foldl (fun a x => a + mixErr d x scalesMix) a1 +
        linPen * d * ys.foldl (· + ·) a2 := by
    intro ys; induction ys with
    | nil => intro a1 a2; simp
    | cons y ys ih =>
      intro a1 a2
      rw [List.foldl_cons, List.foldl_cons, List.foldl_cons]
      have hrew : a1 + linPen * d * a2 + pricedTail scalesMix d y =
          (a1 + mixErr d y scalesMix) + linPen * d * (a2 + y) := by
        unfold pricedTail; grind
      rw [hrew, ih]
  have hlin := hsplit ts 0 0
  simp only [Int.mul_zero, Int.add_zero] at hlin
  have hlp_nn : 0 ≤ linPen * d := by
    have : 0 ≤ linPen := by decide
    exact Int.mul_nonneg this (Int.le_of_lt hd)
  have hpen_nn : 0 ≤ linPen * d * (ts.foldl (· + ·) 0 - 3 * (peakU * d)) :=
    Int.mul_nonneg hlp_nn (by omega)
  unfold pricedPeak at hmain
  rw [hlin] at hmain
  grind

#print axioms uncertainty_l1
#print axioms adaptive_ih_free_upper
end UncertaintyIH

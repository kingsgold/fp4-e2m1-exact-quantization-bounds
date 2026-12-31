import Init

namespace AdaptiveLower

def wVec : List Int := [-16, -12, 3, -3, 5, -12, -51, 15, 8, -20, -42, 4, -27, 28, -23, -64]
def uVec : List Int := [-64, -48, 12, -12, 20, -48, -204, 60, 32, -80, -168, 16, -108, 112, -92, -256]
def vVec : List Int := [-207, -79, 115, 51, 51, 47, -119, 77, 65, -15, -113, 95, -21, 55, 5, -263]
def xsU : List Int := [256, 204, 168, 112, 108, 92, 80, 64, 60, 48, 48, 32, 20, 16, 12, 12]
def xsV : List Int := [263, 207, 119, 115, 113, 95, 79, 77, 65, 55, 51, 51, 47, 21, 15, 5]
def energyUV : Int := 188720

def hadSignN (i j : Nat) : Int :=
  let z := i &&& j
  if (((z &&& 1) + ((z >>> 1) &&& 1) + ((z >>> 2) &&& 1) + ((z >>> 3) &&& 1)) % 2) = 0
  then 1 else -1

def h16List (w : List Int) : List Int :=
  (List.range 16).map fun i =>
    (List.range 16).foldl (fun acc j => acc + hadSignN i j * w.getD j 0) 0

theorem u_eq_4w : uVec = wVec.map (4 * ·) := by decide
theorem v_eq_h16w : vVec = h16List wVec := by decide
theorem energy_eq :
    uVec.foldl (fun a x => a + x * x) 0 = energyUV ∧
    vVec.foldl (fun a x => a + x * x) 0 = energyUV := by decide

/-- Check that on scale interval s in [lo/sden, hi/sden], code k is nearest to magnitude x
    among ALL valid codes {0,1,2,3,4,6,8,12} (via switching midpoints cut*s/4). -/
def nearestBounds (k : Int) : Int × Int :=
  match k with
  | 0 => (0, 1)
  | 1 => (1, 3)
  | 2 => (3, 5)
  | 3 => (5, 7)
  | 4 => (7, 10)
  | 6 => (10, 14)
  | 8 => (14, 20)
  | _ => (20, 0) -- 12 has no upper bound

def digit (j : Nat) : Int :=
  match j with
  | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 6 | 6 => 8 | 7 => 12
  | _ => 0

def dotBits : List Int → Nat → Int
  | [], _ => 0
  | x :: rs, bits => x * digit (bits % 8) + dotBits rs (bits / 8)

def denBits : Nat → Nat → Int
  | 0, _ => 0
  | n + 1, bits =>
    let k := digit (bits % 8)
    k * k + denBits n (bits / 8)

def checkCodeOptBits (lo hi sden : Int) : List Int → Nat → Bool
  | [], _ => true
  | x :: rs, bits =>
    let k := digit (bits % 8)
    let (cl, cr) := nearestBounds k
    decide (cl * hi ≤ 4 * x * sden ∧ (k = 12 ∨ 4 * x * sden ≤ cr * lo)) &&
    checkCodeOptBits lo hi sden rs (bits / 8)

/-- Check exact quadratic minimum of err(p) = E - 2*p*dot + p^2*den on p in [lo/(2*sden), hi/(2*sden)]
    satisfies 5000 * err(p) >= 57 * E. -/
def checkIntervalLB (xs : List Int) (lo hi sden : Int) (bits : Nat) : Bool :=
  let dot := dotBits xs bits
  let den := denBits 16 bits
  decide (xs.length = 16 ∧ 0 < sden ∧ lo < hi) &&
  checkCodeOptBits lo hi sden xs bits &&
  if den = 0 then
    decide (57 * energyUV ≤ 5000 * energyUV)
  else if 2 * dot * sden < lo * den then
    -- minimum attained at p = lo / (2*sden)
    let lhs := 4 * sden * sden * energyUV - 4 * sden * lo * dot + lo * lo * den
    decide (57 * energyUV * 4 * sden * sden ≤ 5000 * lhs)
  else if hi * den < 2 * dot * sden then
    -- minimum attained at p = hi / (2*sden)
    let lhs := 4 * sden * sden * energyUV - 4 * sden * hi * dot + hi * hi * den
    decide (57 * energyUV * 4 * sden * sden ≤ 5000 * lhs)
  else
    -- unconstrained minimum E - dot^2/den
    decide (57 * energyUV * den ≤ 5000 * (energyUV * den - dot * dot))

def checkCover (xs : List Int) (curN curD maxEnd : Int) :
    List (Int × Int × Int × Nat) → Bool
  | [] => decide (maxEnd * curD ≤ curN)
  | (lo, hi, sden, bits) :: rest =>
    decide (curN * sden = lo * curD) &&
    checkIntervalLB xs lo hi sden bits &&
    checkCover xs hi sden maxEnd rest

theorem checkIntervalLB_sound (xs : List Int) (lo hi sden : Int) (bits : Nat)
    (d p : Int) (hd : 0 < d) (hlo : lo * d ≤ 2 * p * sden) (hhi : 2 * p * sden ≤ hi * d)
    (ok : checkIntervalLB xs lo hi sden bits = true) :
    let dot := dotBits xs bits
    let den := denBits 16 bits
    57 * energyUV * d^2 ≤ 5000 * (energyUV * d^2 - 2 * p * d * dot + p^2 * den) := by
  dsimp only
  simp only [checkIntervalLB, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨hlen_xs, hsd, _⟩, _⟩, hcase⟩ := ok
  have hdig : ∀ j : Nat, 0 ≤ digit j := fun j => by
    unfold digit; split <;> decide
  have hgen_nn : ∀ n b : Nat, 0 ≤ denBits n b := by
    intro n; induction n with
    | zero => intro _; simp [denBits]
    | succ m ih =>
      intro b; simp only [denBits]
      have h1 := Int.mul_nonneg (hdig (b % 8)) (hdig (b % 8))
      have h2 := ih (b / 8)
      omega
  have hden_nn : 0 ≤ denBits 16 bits := hgen_nn 16 bits
  have hdot_zero : denBits 16 bits = 0 → dotBits xs bits = 0 := by
    have gen : ∀ (n b : Nat) (ys : List Int), ys.length = n → denBits n b = 0 → dotBits ys b = 0 := by
      intro n; induction n with
      | zero =>
        intro b ys hl _
        cases ys with
        | nil => rfl
        | cons _ _ => simp at hl
      | succ m ih =>
        intro b ys hl hden
        cases ys with
        | nil => simp at hl
        | cons x rs =>
          simp only [denBits] at hden
          have hsq : 0 ≤ digit (b % 8) * digit (b % 8) := Int.mul_nonneg (hdig _) (hdig _)
          have htail : 0 ≤ denBits m (b / 8) := hgen_nn m (b / 8)
          have h0 : digit (b % 8) * digit (b % 8) = 0 := by omega
          have hd0 : digit (b % 8) = 0 := (Int.mul_eq_zero.mp h0).elim id id
          have hr0 : denBits m (b / 8) = 0 := by omega
          simp only [dotBits, hd0, Int.mul_zero, Int.zero_add]
          exact ih (b / 8) rs (by simp at hl; omega) hr0
    exact fun hd0 => gen 16 bits xs hlen_xs hd0
  generalize hdot_eq : dotBits xs bits = dot at hcase hdot_zero ⊢
  generalize hden_eq : denBits 16 bits = den at hden_nn hcase hdot_zero ⊢
  by_cases hdz : den = 0
  · simp only [hdz, ↓reduceIte, decide_eq_true_eq] at hcase
    have hdot0 : dot = 0 := hdot_zero hdz
    rw [hdz, hdot0]
    have hd2 : 0 ≤ d^2 := Int.sq_nonneg d
    have hmul := Int.mul_le_mul_of_nonneg_right hcase hd2
    grind
  · simp only [hdz, ↓reduceIte] at hcase
    by_cases hleft : 2 * dot * sden < lo * den
    · simp only [hleft, ↓reduceIte, decide_eq_true_eq] at hcase
      have hdiff : (4 * sden^2) * (energyUV * d^2 - 2 * p * d * dot + p^2 * den) -
          d^2 * (4 * sden * sden * energyUV - 4 * sden * lo * dot + lo * lo * den) =
          (2 * p * sden - lo * d) * (den * (2 * p * sden + lo * d) - 4 * dot * sden * d) := by grind
      have hf1 : 0 ≤ 2 * p * sden - lo * d := by omega
      have hf2 : 0 ≤ den * (2 * p * sden + lo * d) - 4 * dot * sden * d := by
        have h1 : 2 * lo * d * den ≤ den * (2 * p * sden + lo * d) := by
          have := Int.mul_le_mul_of_nonneg_left (show 2 * lo * d ≤ 2 * p * sden + lo * d by grind) hden_nn
          grind
        have h2 : 4 * dot * sden * d < 2 * lo * d * den := by
          have := Int.mul_lt_mul_of_pos_right hleft (show 0 < 2 * d by omega)
          grind
        omega
      have hnn := Int.mul_nonneg hf1 hf2
      have hge := Int.mul_le_mul_of_nonneg_right hcase (Int.mul_nonneg (Int.le_of_lt hd) (Int.le_of_lt hd))
      have h4sd : 0 < 4 * sden^2 := by
        have := Int.mul_pos hsd hsd; grind
      apply Int.le_of_mul_le_mul_left _ h4sd
      grind
    · simp only [hleft, ↓reduceIte] at hcase
      by_cases hright : hi * den < 2 * dot * sden
      · simp only [hright, ↓reduceIte, decide_eq_true_eq] at hcase
        have hdiff : (4 * sden^2) * (energyUV * d^2 - 2 * p * d * dot + p^2 * den) -
            d^2 * (4 * sden * sden * energyUV - 4 * sden * hi * dot + hi * hi * den) =
            (hi * d - 2 * p * sden) * (4 * dot * sden * d - den * (hi * d + 2 * p * sden)) := by grind
        have hf1 : 0 ≤ hi * d - 2 * p * sden := by omega
        have hf2 : 0 ≤ 4 * dot * sden * d - den * (hi * d + 2 * p * sden) := by
          have h1 : den * (hi * d + 2 * p * sden) ≤ 2 * hi * d * den := by
            have := Int.mul_le_mul_of_nonneg_left (show hi * d + 2 * p * sden ≤ 2 * hi * d by grind) hden_nn
            grind
          have h2 : 2 * hi * d * den < 4 * dot * sden * d := by
            have := Int.mul_lt_mul_of_pos_right hright (show 0 < 2 * d by omega)
            grind
          omega
        have hnn := Int.mul_nonneg hf1 hf2
        have hge := Int.mul_le_mul_of_nonneg_right hcase (Int.mul_nonneg (Int.le_of_lt hd) (Int.le_of_lt hd))
        have h4sd : 0 < 4 * sden^2 := by
          have := Int.mul_pos hsd hsd; grind
        apply Int.le_of_mul_le_mul_left _ h4sd
        grind
      · simp only [hright, ↓reduceIte, decide_eq_true_eq] at hcase
        have hden_pos : 0 < den := by omega
        have hsq : 0 ≤ (p * den - d * dot)^2 := Int.sq_nonneg (p * den - d * dot)
        have hge := Int.mul_le_mul_of_nonneg_right hcase (Int.mul_nonneg (Int.le_of_lt hd) (Int.le_of_lt hd))
        apply Int.le_of_mul_le_mul_left _ hden_pos
        grind

noncomputable def intervalsU : List (Int × Int × Int × Nat) :=
  [(0, 12, 5, 281474976710655),
  (12, 16, 5, 241892558110719),
  (112, 120, 35, 241342802296831),
  (24, 28, 7, 201760383696895),
  (28, 32, 7, 201691664220159),
  (160, 168, 35, 201141908406271),
  (168, 200, 35, 161559489806335),
  (200, 224, 35, 161490770329599),
  (224, 240, 35, 160932424581119),
  (48, 56, 7, 121350005981183),
  (56, 64, 7, 121281286504447),
  (320, 336, 35, 120722940755967),
  (336, 400, 35, 81139314196479),
  (80, 84, 7, 81070594719743),
  (60, 64, 5, 81070577942527),
  (448, 480, 35, 80512230096895),
  (96, 112, 7, 80511022137343),
  (112, 120, 7, 40859883798527),
  (120, 128, 7, 40859867021311),
  (640, 644, 35, 40851274989567),
  (92, 96, 5, 40851274956799),
  (288, 320, 15, 40850066997247),
  (320, 324, 15, 40300311183359),
  (108, 112, 5, 40300311179263),
  (784, 800, 35, 40300311178751),
  (160, 168, 7, 40300310916607),
  (120, 128, 5, 40300294139391),
  (896, 920, 35, 40291702107647),
  (552, 560, 21, 40291702074879),
  (560, 576, 21, 40222982598143),
  (192, 216, 7, 40221774638591),
  (216, 224, 7, 40221774634495),
  (160, 168, 5, 40221774371839),
  (1176, 1200, 35, 40221774371775),
  (240, 256, 7, 40221757594559),
  (1280, 1288, 35, 40221755497407),
  (184, 192, 5, 40221755464639),
  (192, 204, 5, 40220547505087),
  (612, 640, 15, 40220547505079),
  (640, 648, 15, 40211957570487),
  (216, 224, 5, 40211957566391),
  (1568, 1600, 35, 40211957565879),
  (320, 336, 7, 40211957303735),
  (240, 256, 5, 629521926519),
  (1792, 1840, 35, 629519829366),
  (368, 408, 7, 629519796598),
  (408, 432, 7, 629519796590),
  (432, 448, 7, 629519792494),
  (320, 336, 5, 78555756398),
  (2352, 2560, 35, 78555756334),
  (2560, 2576, 35, 78555756333),
  (368, 400, 5, 78555723565),
  (400, 408, 5, 9819469613),
  (1224, 1280, 15, 9819469605),
  (1280, 1296, 15, 9817372453),
  (432, 448, 5, 9817368357),
  (448, 480, 5, 9817367845),
  (480, 512, 5, 9817367781),
  (1536, 1600, 15, 9817367780),
  (2240, 2448, 21, 9817105636),
  (2448, 2576, 21, 9817105628),
  (368, 384, 3, 9817072860),
  (640, 672, 5, 1227138268),
  (672, 720, 5, 1227138204),
  (1008, 1024, 7, 1227134108),
  (3072, 3136, 21, 1227134107),
  (2240, 2448, 15, 1227133595),
  (816, 960, 5, 1227133587),
  (960, 1024, 5, 19174035),
  (1024, 1120, 5, 19174034),
  (224, 240, 1, 19173970),
  (240, 256, 1, 2396754),
  (256, 272, 1, 299602),
  (272, 320, 1, 299594),
  (960, 1024, 3, 37450),
  (1024, 1104, 3, 37449),
  (368, 432, 1, 4681),
  (432, 448, 1, 585),
  (448, 672, 1, 73),
  (672, 816, 1, 9),
  (816, 1024, 1, 1)]

noncomputable def intervalsV : List (Int × Int × Int × Nat) :=
  [(0, 1, 1, 281474976710655),
  (7, 10, 7, 246290604621823),
  (10, 14, 7, 211106232532991),
  (14, 20, 7, 175921860444159),
  (20, 21, 7, 140737488355327),
  (3, 4, 1, 136339441844223),
  (20, 21, 5, 101155069755391),
  (147, 150, 35, 100605313941503),
  (30, 42, 7, 96207267430399),
  (18, 20, 3, 91259465105407),
  (100, 126, 15, 56075093016575),
  (294, 300, 35, 55525337202687),
  (300, 329, 35, 51127290691583),
  (47, 51, 5, 51058571214847),
  (51, 55, 5, 51048907538431),
  (11, 12, 1, 51048773320703),
  (12, 13, 1, 46100970995711),
  (91, 94, 7, 46100954218495),
  (94, 102, 7, 46032234741759),
  (510, 539, 35, 46022571065343),
  (539, 550, 35, 46022568968191),
  (550, 553, 35, 46022434750463),
  (79, 84, 5, 46022434488319),
  (588, 650, 35, 45472678674431),
  (650, 658, 35, 45472661897215),
  (94, 95, 5, 45403942420479),
  (19, 20, 1, 45403942387711),
  (100, 102, 5, 5821523787775),
  (102, 110, 5, 5811860111359),
  (154, 158, 7, 5811723796479),
  (790, 791, 35, 5811723534335),
  (113, 115, 5, 5811723530239),
  (115, 119, 5, 5811723529727),
  (119, 130, 5, 5811723529663),
  (182, 188, 7, 5811706752447),
  (188, 190, 7, 5742987275711),
  (190, 196, 7, 5742987242943),
  (196, 204, 7, 5193231429055),
  (1020, 1078, 35, 5183567752639),
  (1078, 1100, 35, 5183565655487),
  (1100, 1106, 35, 5183431437759),
  (1106, 1130, 35, 5183431175615),
  (226, 230, 7, 5183431171519),
  (230, 238, 7, 5183431171007),
  (238, 260, 7, 5183431170943),
  (1300, 1316, 35, 5183414393727),
  (188, 190, 5, 5114694916991),
  (190, 204, 5, 5114694884223),
  (204, 207, 5, 5105031207807),
  (207, 220, 5, 5105031207799),
  (308, 316, 7, 5104894892919),
  (1580, 1582, 35, 5104894630775),
  (226, 230, 5, 5104894626679),
  (230, 238, 5, 5104894626167),
  (238, 260, 5, 5104894626103),
  (260, 263, 5, 5104877848887),
  (1841, 1900, 35, 5104877848886),
  (380, 414, 7, 5104877816118),
  (414, 420, 7, 5104877816110),
  (300, 308, 5, 706831305006),
  (924, 940, 15, 706829207854),
  (940, 948, 15, 638109731118),
  (2212, 2260, 35, 638109468974),
  (452, 460, 7, 638109464878),
  (460, 476, 7, 638109464366),
  (204, 220, 3, 628445787886),
  (1540, 1578, 21, 628311570158),
  (526, 532, 7, 628311570157),
  (380, 414, 5, 628311537389),
  (414, 420, 5, 628311537381),
  (252, 260, 3, 78555723493),
  (1300, 1356, 15, 78538946277),
  (452, 460, 5, 78538942181),
  (460, 476, 5, 78538941669),
  (1428, 1540, 15, 78538941605),
  (1540, 1578, 15, 78536844453),
  (1578, 1580, 15, 78536844452),
  (2212, 2484, 21, 78536582308),
  (2484, 2660, 21, 78536582300),
  (2660, 3156, 21, 78536549532),
  (3156, 3164, 21, 78536549531),
  (452, 460, 3, 78536545435),
  (460, 476, 3, 78536544923),
  (2380, 2484, 15, 78536544859),
  (828, 940, 5, 78536544851),
  (188, 204, 1, 9817068115),
  (1020, 1052, 5, 153391699),
  (1052, 1100, 5, 153391698),
  (220, 260, 1, 19173970),
  (260, 276, 1, 2396754),
  (276, 308, 1, 2396746),
  (308, 316, 1, 299594),
  (948, 1052, 3, 37450),
  (1052, 1140, 3, 37449),
  (380, 452, 1, 4681),
  (452, 460, 1, 585),
  (460, 476, 1, 73),
  (476, 828, 1, 9),
  (828, 1052, 1, 1)]

theorem free_lower_U : checkCover xsU 0 1 1024 intervalsU = true := by decide +kernel
theorem free_lower_V : checkCover xsV 0 1 780 intervalsV = true := by decide +kernel

/-- Exact G=1 hardware lower bound over all 127 E4M3 bytes (after 2^-6 shift into [4, 8)). -/
def scale512 (b : Nat) : Nat :=
  if b < 8 then b else (8 + b % 8) * 2^(b / 8 - 1)

def rowErr1024 (b : Nat) (xs : List Int) : Int :=
  xs.foldl (fun acc x =>
    let f := fun (j : Nat) => (x - ((scale512 b * j : Nat) : Int))^2
    acc + min (min (min (f 0) (f 1)) (min (f 2) (f 3)))
              (min (min (f 4) (f 6)) (min (f 8) (f 12)))) 0

def hu1024 : List Int := [1024, 768, 192, 192, 320, 768, 3264, 960, 512, 1280, 2688, 256, 1728, 1792, 1472, 4096]
def hv1024 : List Int := [3312, 1264, 1840, 816, 816, 752, 1904, 1232, 1040, 240, 1808, 1520, 336, 880, 80, 4208]
def en1024 : Int := 48312320

theorem hw_lower_u :
    (List.range 127).all (fun b =>
      decide (109 * en1024 ≤ 9436 * rowErr1024 b hu1024 ∧
        (109 * en1024 = 9436 * rowErr1024 b hu1024 ↔ b = 55))) = true := by decide +kernel

theorem hw_lower_v :
    (List.range 127).all (fun b =>
      decide (27 * en1024 ≤ 2359 * rowErr1024 b hv1024 ∧
        (27 * en1024 = 2359 * rowErr1024 b hv1024 ↔ b = 56))) = true := by decide +kernel

#print axioms u_eq_4w
#print axioms v_eq_h16w
#print axioms energy_eq
#print axioms checkIntervalLB_sound
#print axioms free_lower_U
#print axioms free_lower_V
#print axioms hw_lower_u
#print axioms hw_lower_v
end AdaptiveLower

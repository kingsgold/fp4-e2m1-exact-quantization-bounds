import Init

namespace UncertaintyIH_HW

def scale512 (b : Nat) : Nat :=
  if b < 8 then b else (8 + b % 8) * 2^(b / 8 - 1)

def digit (k : Nat) : Int :=
  match k with
  | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 6 | 6 => 8 | 7 => 12
  | _ => 0

def level (b k : Nat) : Int := ↑(scale512 b) * digit k

def alphaD : Int := 2048

def err (d x y : Int) : Int := 1250 * alphaD * (x - d * y)^2 - 23 * alphaD * x^2

def best (b : Nat) (d x : Int) : Int :=
  let f := fun k => err d x (level b k)
  min (min (min (f 0) (f 1)) (min (f 2) (f 3)))
      (min (min (f 4) (f 5)) (min (f 6) (f 7)))

theorem best_le (b k : Nat) (d x : Int) : best b d x ≤ err d x (level b k) := by
  unfold best level digit
  match k with
  | 0 => exact Int.le_trans (Int.min_le_left _ _) (Int.le_trans (Int.min_le_left _ _) (Int.min_le_left _ _))
  | 1 => exact Int.le_trans (Int.min_le_left _ _) (Int.le_trans (Int.min_le_left _ _) (Int.min_le_right _ _))
  | 2 => exact Int.le_trans (Int.min_le_left _ _) (Int.le_trans (Int.min_le_right _ _) (Int.min_le_left _ _))
  | 3 => exact Int.le_trans (Int.min_le_left _ _) (Int.le_trans (Int.min_le_right _ _) (Int.min_le_right _ _))
  | 4 => exact Int.le_trans (Int.min_le_right _ _) (Int.le_trans (Int.min_le_left _ _) (Int.min_le_left _ _))
  | 5 => exact Int.le_trans (Int.min_le_right _ _) (Int.le_trans (Int.min_le_left _ _) (Int.min_le_right _ _))
  | 6 => exact Int.le_trans (Int.min_le_right _ _) (Int.le_trans (Int.min_le_right _ _) (Int.min_le_left _ _))
  | 7 => exact Int.le_trans (Int.min_le_right _ _) (Int.le_trans (Int.min_le_right _ _) (Int.min_le_right _ _))
  | _ + 8 => exact Int.le_trans (Int.min_le_left _ _) (Int.le_trans (Int.min_le_left _ _) (Int.min_le_left _ _))

abbrev Weights := List (Nat × Nat)

def mix (d x : Int) : Weights → Int
  | [] => 0
  | (b, w) :: ws => (w : Int) * best b d x + mix d x ws

def billMix (x : Int) : Weights → Nat → Int
  | [], _ => 0
  | (b, w) :: ws, bits => (w : Int) * err 1 x (level b (bits % 8)) + billMix x ws (bits / 8)

def priced (ws : Weights) (lp sgn d x : Int) : Int := mix d x ws + sgn * lp * d * x
def bill (ws : Weights) (lp sgn x : Int) (bits : Nat) : Int := billMix x ws bits + sgn * lp * x

theorem secant (x y l r d : Int) (hl : l * d ≤ x) (hr : x ≤ r * d) :
    (r * d - l * d) * err d x y ≤
    (r * d - x) * d^2 * err 1 l y + (x - l * d) * d^2 * err 1 r y := by
  have hp := Int.mul_nonneg (Int.mul_nonneg (Int.sub_nonneg.mpr hr)
    (Int.sub_nonneg.mpr hl)) (Int.sub_nonneg.mpr (Int.le_trans hl hr))
  unfold err
  have hm := Int.mul_nonneg (show (0 : Int) ≤ alphaD by decide) hp
  grind

theorem chord (ws : Weights) (bits : Nat) (lp sgn x l r d : Int)
    (hl : l * d ≤ x) (hr : x ≤ r * d) :
    (r * d - l * d) * priced ws lp sgn d x ≤
    (r * d - x) * d^2 * bill ws lp sgn l bits + (x - l * d) * d^2 * bill ws lp sgn r bits := by
  have hmix : (r * d - l * d) * mix d x ws ≤
      (r * d - x) * d^2 * billMix l ws bits + (x - l * d) * d^2 * billMix r ws bits := by
    induction ws generalizing bits with
    | nil => simp [mix, billMix]
    | cons bw rest ih =>
      obtain ⟨b, w⟩ := bw
      have h1 := Int.mul_le_mul_of_nonneg_left (best_le b (bits % 8) d x)
        (Int.sub_nonneg.mpr (Int.le_trans hl hr))
      have h2 := Int.mul_le_mul_of_nonneg_left (Int.le_trans h1 (secant x _ l r d hl hr))
        (Int.natCast_nonneg w)
      have hih := ih (bits / 8)
      simp only [mix, billMix]; grind
  unfold priced bill; grind

abbrev Pieces := List (Int × Nat)

def covers (ws : Weights) (lp sgn cap hi : Int) : Int → Pieces → Bool
  | _, [] => false
  | lo, (r, bits) :: rest =>
    decide (lo < r ∧ bill ws lp sgn lo bits ≤ cap ∧ bill ws lp sgn r bits ≤ cap) &&
      (decide (r = hi) || covers ws lp sgn cap hi r rest)

theorem interval (ws : Weights) (ps : Pieces) (lp sgn d x cap lo hi : Int)
    (hd : 0 < d) (hl : lo * d ≤ x) (hh : x ≤ hi * d)
    (ok : covers ws lp sgn cap hi lo ps = true) : priced ws lp sgn d x ≤ cap * d^2 := by
  induction ps generalizing lo with
  | nil => simp [covers] at ok
  | cons p rest ih =>
    obtain ⟨r, bits⟩ := p
    simp only [covers, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨lr, lc, rc⟩, next⟩ := ok
    by_cases hx : x ≤ r * d
    · have hch := chord ws bits lp sgn x lo r d hl hx
      have hd2 : 0 ≤ d^2 := Int.sq_nonneg d
      have hl' := Int.mul_le_mul_of_nonneg_left lc (Int.mul_nonneg (Int.sub_nonneg.mpr hx) hd2)
      have hr' := Int.mul_le_mul_of_nonneg_left rc (Int.mul_nonneg (Int.sub_nonneg.mpr hl) hd2)
      have hpos : 0 < r * d - lo * d := Int.sub_pos_of_lt (Int.mul_lt_mul_of_pos_right lr hd)
      apply Int.le_of_mul_le_mul_left _ hpos; grind
    · rcases next with eq | more
      · subst r; exact False.elim (hx hh)
      · exact ih r (by omega) more

structure Bin where
  lo : Int
  hi : Int
  sumW : Int
  alphaN : Int
  linPen : Int
  cp : Int
  ct : Int
  ws : Weights
  peakPs : Pieces
  tailPs : Pieces

def valid (ws : Weights) : Bool := ws.all fun (b, w) => decide (b < 127 ∧ 0 < w)

def checkBin (c : Bin) : Bool :=
  decide (c.ws ≠ [] ∧ 0 ≤ c.linPen ∧ c.cp + 15 * c.ct ≤ 0) &&
  valid c.ws &&
  covers c.ws c.linPen (-3) c.cp c.hi c.lo c.peakPs &&
  covers c.ws c.linPen 1 c.ct c.hi 0 c.tailPs

def sumErr (b : Nat) (d : Int) (xs : List Int) : Int :=
  xs.foldl (fun acc x => acc + best b d x) 0

private theorem mix_pick (ws : Weights) (d m : Int) (ts : List Int)
    (hne : ws ≠ []) (hv : valid ws = true)
    (hle : mix d m ws + ts.foldl (fun a x => a + mix d x ws) 0 ≤ 0) :
    ∃ b < 127, best b d m + sumErr b d ts ≤ 0 := by
  have hadd : ∀ (ys : List Int) (b w : Nat) (rest : Weights) (a1 a2 : Int),
      ys.foldl (fun a x => a + mix d x ((b, w) :: rest)) (a1 + (w : Int) * a2) =
      ys.foldl (fun a x => a + mix d x rest) a1 + (w : Int) * ys.foldl (fun a x => a + best b d x) a2 := by
    intro ys; induction ys with
    | nil => intro b w rest a1 a2; simp
    | cons y ys ih =>
      intro b w rest a1 a2
      rw [List.foldl_cons, List.foldl_cons, List.foldl_cons]
      have hrew : a1 + (w : Int) * a2 + mix d y ((b, w) :: rest) =
          (a1 + mix d y rest) + (w : Int) * (a2 + best b d y) := by
        simp only [mix]; grind
      rw [hrew, ih]
  induction ws with
  | nil => contradiction
  | cons bw rest ih =>
    obtain ⟨b, w⟩ := bw
    simp only [valid, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hv
    have hsp' := hadd ts b w rest 0 0
    simp only [Int.mul_zero, Int.add_zero] at hsp'
    rw [hsp'] at hle
    simp only [mix] at hle
    by_cases hb : best b d m + sumErr b d ts ≤ 0
    · exact ⟨b, hv.1.1, hb⟩
    · have hw_pos : (0 : Int) < w := by omega
      have hterm : 0 < (w : Int) * (best b d m + sumErr b d ts) :=
        Int.mul_pos hw_pos (by omega)
      by_cases he : rest = []
      · subst he
        have hz : ∀ (ys : List Int) (a : Int), ys.foldl (fun acc x => acc + mix d x []) a = a := by
          clear hle ih hterm hb hsp' hadd
          intro ys; induction ys with
          | nil => intro _; rfl
          | cons _ _ ih' => intro a; rw [List.foldl_cons]; dsimp only [mix]; rw [Int.add_zero]; exact ih' a
        have := hz ts 0
        unfold sumErr at hterm
        rw [this] at hle
        simp only [mix, Int.add_zero] at hle
        grind
      · exact ih he hv.2 (by unfold sumErr at hterm; grind)

theorem bin_sound (c : Bin) (ok : checkBin c = true) (d m : Int) (ts : List Int)
    (hd : 0 < d) (hlen : ts.length = 15)
    (ml : c.lo * d ≤ m) (mh : m ≤ c.hi * d)
    (tb : ∀ x ∈ ts, 0 ≤ x ∧ x ≤ m)
    (hl1 : 3 * m ≤ ts.foldl (· + ·) 0) :
    ∃ b < 127, best b d m + sumErr b d ts ≤ 0 := by
  simp only [checkBin, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨hne, hlp, hbud⟩, hval⟩, hpk⟩, htl⟩ := ok
  have hp := interval c.ws c.peakPs c.linPen (-3) d m c.cp c.lo c.hi hd ml mh hpk
  have ht_all : ∀ x ∈ ts, priced c.ws c.linPen 1 d x ≤ c.ct * d^2 :=
    fun x hx => interval c.ws c.tailPs c.linPen 1 d x c.ct 0 c.hi hd
      (by have := (tb x hx).1; omega) (Int.le_trans (tb x hx).2 mh) htl
  have hts : ts.foldl (fun a x => a + priced c.ws c.linPen 1 d x) 0 ≤ 15 * (c.ct * d^2) := by
    have gen : ∀ (ys : List Int) (acc : Int),
        (∀ x ∈ ys, priced c.ws c.linPen 1 d x ≤ c.ct * d^2) →
        ys.foldl (fun a x => a + priced c.ws c.linPen 1 d x) acc ≤ acc + (ys.length : Int) * (c.ct * d^2) := by
      intro ys; induction ys with
      | nil => intro acc _; simp
      | cons y ys ih =>
        intro acc hy
        simp only [List.foldl_cons, List.length_cons, Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
        have := hy y (by simp)
        have := ih (acc + priced c.ws c.linPen 1 d y) (fun z hz => hy z (by simp [hz]))
        omega
    have := gen ts 0 ht_all; rw [hlen] at this; omega
  have hsplit : ∀ (ys : List Int) (a1 a2 : Int),
      ys.foldl (fun a x => a + priced c.ws c.linPen 1 d x) (a1 + c.linPen * d * a2) =
      ys.foldl (fun a x => a + mix d x c.ws) a1 + c.linPen * d * ys.foldl (· + ·) a2 := by
    intro ys; induction ys with
    | nil => intro a1 a2; simp
    | cons y ys ih =>
      intro a1 a2
      rw [List.foldl_cons, List.foldl_cons, List.foldl_cons]
      have hrew : a1 + c.linPen * d * a2 + priced c.ws c.linPen 1 d y =
          (a1 + mix d y c.ws) + c.linPen * d * (a2 + y) := by
        unfold priced; grind
      rw [hrew, ih]
  have hlin := hsplit ts 0 0
  simp only [Int.mul_zero, Int.add_zero] at hlin
  have hpen : 0 ≤ c.linPen * d * (ts.foldl (· + ·) 0 - 3 * m) :=
    Int.mul_nonneg (Int.mul_nonneg hlp (Int.le_of_lt hd)) (by omega)
  have hd2 : 0 ≤ d^2 := Int.sq_nonneg d
  have hbud_d := Int.mul_le_mul_of_nonneg_right hbud hd2
  apply mix_pick c.ws d m ts hne hval
  unfold priced at hp
  rw [hlin] at hts
  grind

set_option maxRecDepth 4096 in
/-- Dyadic shift invariance on [1/16, 32] (bytes 24..96 <-> 8..112) and exclusions for 23/1250. -/
theorem shiftIn : ∀ b : Fin 73, ∀ j : Fin 5,
    8 ≤ 8 + b.val + 8 * j.val ∧ 8 + b.val + 8 * j.val ≤ 112 ∧
      4 * scale512 (8 + b.val + 8 * j.val) = 2^j.val * scale512 (24 + b.val) := by
  decide +kernel

set_option maxRecDepth 4096 in
theorem shiftOut : ∀ b : Fin 127, ∀ j : Fin 5,
    4 * scale512 b.val < 32 * 2^j.val ∨ 4 * scale512 b.val > 16384 * 2^j.val ∨
      (24 ≤ b.val + 16 - 8 * j.val ∧ b.val + 16 - 8 * j.val ≤ 96 ∧
       4 * scale512 b.val = 2^j.val * scale512 (b.val + 16 - 8 * j.val)) := by
  decide +kernel

theorem hw_exclusions : 1250 * 29^2 > 23 * 16 * 32^2 := by decide

noncomputable def b0 : Bin := ⟨4096, 4352, 1000, 56, 71680000000, -1282685272064000, 84835041280000,
  [(49, 116), (50, 202), (51, 112), (52, 230), (55, 112), (56, 125), (57, 75), (63, 28)],
  [(4352, 10186751)],
  [(144, 0), (160, 1), (176, 9), (192, 73), (240, 585), (256, 4681), (288, 37449), (432, 299593), (480, 299594), (528, 2396754), (576, 2396818), (720, 2397330), (768, 2401427), (800, 2434195), (864, 2434203), (880, 2696347), (960, 2696411), (1008, 2696923), (1120, 2696924), (1200, 2696932), (1232, 2701028), (1280, 2701092), (1344, 2733860), (1440, 2734372), (1600, 5093669), (1680, 5093677), (1760, 5097773), (1792, 5097837), (1920, 5130605), (2016, 5131117), (2240, 5393262), (2400, 5393270), (2464, 7494518), (2560, 7494582), (2688, 7527350), (2880, 7527862), (3200, 7790007), (3360, 7790015), (3520, 9891263), (3584, 9891327), (3840, 9924095), (4032, 9924607), (4352, 10186751)]⟩
noncomputable def b1 : Bin := ⟨4352, 4608, 1000, 52, 66560000000, -1383780581376000, 88380801024000,
  [(50, 238), (51, 158), (52, 202), (53, 114), (56, 111), (57, 177)],
  [(4608, 225279)],
  [(160, 0), (176, 1), (192, 9), (208, 73), (256, 585), (288, 4681), (480, 37449), (528, 37450), (576, 37458), (624, 37522), (768, 38034), (800, 42130), (864, 42131), (880, 74899), (960, 74907), (1040, 74971), (1120, 75483), (1232, 75484), (1280, 75492), (1344, 79588), (1440, 79652), (1456, 112420), (1600, 112932), (1760, 112933), (1792, 112941), (1920, 117037), (2016, 117101), (2080, 149869), (2240, 150381), (2464, 150382), (2560, 150390), (2688, 154486), (2880, 154550), (2912, 187318), (3200, 187830), (3520, 187831), (3584, 187839), (3840, 191935), (4032, 191999), (4160, 224767), (4608, 225279)]⟩
noncomputable def b2 : Bin := ⟨4608, 4864, 1000, 52, 66560000000, -1537164181504000, 100225777664000,
  [(50, 64), (51, 216), (52, 158), (53, 213), (54, 6), (56, 40), (57, 170), (58, 129), (61, 4)],
  [(4864, 98271231)],
  [(160, 0), (176, 1), (192, 9), (208, 73), (224, 585), (256, 4681), (288, 37449), (320, 299593), (416, 2396745), (480, 19173961), (528, 19173962), (576, 19173970), (624, 19174034), (672, 19174546), (768, 19178642), (800, 19211410), (864, 19211411), (880, 19473555), (960, 19473563), (1040, 21570779), (1120, 21571291), (1232, 21575388), (1248, 21575396), (1280, 38352612), (1344, 38385380), (1440, 38385444), (1456, 38647588), (1568, 38648100), (1600, 38652196), (1760, 40749349), (1792, 40749357), (1920, 40782125), (2016, 40782189), (2080, 41044333), (2240, 57822061), (2464, 59923310), (2560, 59923318), (2688, 59956086), (2880, 59956150), (2912, 60218294), (3136, 76996022), (3200, 77000118), (3520, 79097271), (3584, 79097279), (3840, 79130047), (4032, 79130111), (4160, 79392255), (4480, 96169983), (4864, 98271231)]⟩
noncomputable def b3 : Bin := ⟨4864, 5120, 1000, 63, 80640000000, -1767365935104000, 112283484160000,
  [(51, 196), (52, 164), (53, 142), (54, 155), (55, 62), (57, 136), (58, 138), (59, 7)],
  [(4928, 12287999), (5120, 14385151)],
  [(176, 0), (192, 1), (208, 9), (224, 73), (240, 585), (288, 4681), (320, 37449), (352, 299593), (528, 2396745), (576, 2396746), (624, 2396754), (672, 2396818), (720, 2397330), (864, 2401426), (880, 2434194), (960, 2434195), (1040, 2696347), (1056, 2696411), (1120, 4793563), (1200, 4794075), (1232, 4798171), (1344, 4798172), (1440, 4798180), (1456, 4830948), (1568, 4831012), (1600, 4831524), (1680, 5093668), (1760, 5097764), (1920, 7194917), (2016, 7194925), (2080, 7227693), (2240, 7227757), (2400, 7490413), (2464, 7494509), (2688, 9591662), (2880, 9591670), (2912, 9624438), (3136, 9624502), (3200, 9625014), (3360, 9887158), (3520, 9891254), (3840, 11988407), (4032, 11988415), (4160, 12021183), (4480, 12021247), (4800, 12283903), (4928, 12287999), (5120, 14385151)]⟩
noncomputable def b4 : Bin := ⟨5120, 5376, 1000, 67, 85760000000, -1997082722304000, 129652490240000,
  [(51, 54), (52, 178), (53, 149), (54, 131), (55, 141), (57, 95), (58, 113), (59, 126), (66, 13)],
  [(5376, 81494015)],
  [(176, 0), (192, 1), (208, 9), (224, 73), (240, 585), (288, 4681), (320, 37449), (352, 299593), (528, 2396745), (576, 2396746), (624, 2396754), (640, 2396818), (672, 19174034), (720, 19174546), (864, 19178642), (880, 19211410), (960, 19211411), (1040, 19473563), (1056, 19473627), (1120, 21570779), (1200, 21571291), (1232, 21575387), (1344, 21575388), (1440, 21575396), (1456, 21608164), (1568, 21608228), (1600, 21608740), (1680, 21870884), (1760, 21874980), (1920, 23972133), (2016, 40749357), (2080, 40782125), (2240, 40782189), (2400, 41044845), (2464, 41048941), (2688, 43146094), (2880, 43146102), (2912, 43178870), (3136, 43178934), (3200, 43179446), (3360, 60218806), (3520, 60222902), (3840, 62320055), (4032, 62320063), (4160, 62352831), (4480, 62352895), (4800, 79392767), (4928, 79396863), (5376, 81494015)]⟩
noncomputable def b5 : Bin := ⟨5376, 5632, 1000, 66, 84480000000, -2147985915904000, 137194373120000,
  [(52, 135), (53, 213), (54, 85), (55, 169), (56, 119), (58, 126), (59, 152), (60, 1)],
  [(5632, 14385151)],
  [(192, 0), (208, 1), (224, 9), (240, 73), (256, 585), (320, 4681), (352, 37449), (384, 299593), (576, 2396745), (624, 2396746), (672, 2396754), (720, 2396818), (768, 2397330), (960, 2401426), (1040, 2434195), (1056, 2434203), (1120, 2696347), (1152, 2696411), (1200, 4793563), (1280, 4794075), (1344, 4798171), (1456, 4798172), (1568, 4798180), (1600, 4798244), (1680, 4831012), (1760, 4831524), (1792, 5093668), (1920, 5097764), (2080, 7194917), (2240, 7194925), (2400, 7227757), (2464, 7228269), (2560, 7490413), (2688, 7494509), (2912, 9591662), (3136, 9591670), (3200, 9591734), (3360, 9624502), (3520, 9625014), (3584, 9887158), (3840, 9891254), (4160, 11988407), (4480, 11988415), (4800, 12021247), (4928, 12021759), (5120, 12283903), (5376, 12287999), (5632, 14385151)]⟩
noncomputable def b6 : Bin := ⟨5632, 5888, 999, 71, 90789120000, -2491271588347904, 154504946253824,
  [(53, 208), (54, 109), (55, 119), (56, 210), (58, 92), (59, 125), (60, 136)],
  [(5888, 1798143)],
  [(208, 0), (224, 1), (240, 9), (256, 73), (320, 585), (352, 4681), (384, 37449), (624, 299593), (672, 299594), (720, 299602), (768, 299666), (960, 300178), (1040, 304274), (1056, 304275), (1120, 337043), (1152, 337051), (1200, 599195), (1280, 599259), (1456, 599771), (1568, 599772), (1600, 599780), (1680, 603876), (1760, 603940), (1792, 636708), (1920, 637220), (2080, 899364), (2240, 899365), (2400, 903469), (2464, 903533), (2560, 936301), (2688, 936813), (2912, 1198957), (3136, 1198958), (3200, 1198966), (3360, 1203062), (3520, 1203126), (3584, 1235894), (3840, 1236406), (4160, 1498550), (4480, 1498551), (4800, 1502655), (4928, 1502719), (5120, 1535487), (5376, 1535999), (5888, 1798143)]⟩
noncomputable def b7 : Bin := ⟨5888, 6144, 1001, 73, 93533440000, -2470119932952576, 159359549440000,
  [(53, 129), (54, 184), (55, 115), (56, 184), (57, 130), (59, 115), (60, 144)],
  [(6144, 1802239)],
  [(208, 0), (224, 1), (240, 9), (256, 73), (288, 585), (352, 4681), (384, 37449), (624, 299593), (672, 299594), (720, 299602), (768, 299666), (864, 300178), (1040, 304274), (1056, 304275), (1120, 337043), (1152, 337051), (1200, 599195), (1280, 599259), (1440, 599771), (1456, 603867), (1568, 603868), (1680, 603876), (1760, 603940), (1792, 636708), (1920, 637220), (2016, 899364), (2080, 903460), (2240, 903461), (2400, 903469), (2464, 903533), (2560, 936301), (2688, 936813), (2880, 1198957), (2912, 1203053), (3136, 1203054), (3360, 1203062), (3520, 1203126), (3584, 1235894), (3840, 1236406), (4032, 1498550), (4160, 1502646), (4480, 1502647), (4800, 1502655), (4928, 1502719), (5120, 1535487), (5376, 1535999), (5760, 1798143), (6144, 1802239)]⟩
noncomputable def b8 : Bin := ⟨6144, 6400, 1000, 78, 99840000000, -2826986061824000, 176166928384000,
  [(54, 212), (55, 156), (56, 137), (57, 266), (59, 16), (60, 213)],
  [(6400, 225279)],
  [(224, 0), (240, 1), (256, 9), (288, 73), (352, 585), (384, 4681), (672, 37449), (720, 37450), (768, 37458), (864, 37522), (1056, 38034), (1120, 42130), (1152, 42131), (1200, 74899), (1280, 74907), (1440, 74971), (1568, 75483), (1680, 75484), (1760, 75492), (1792, 79588), (1920, 79652), (2016, 112420), (2240, 112932), (2400, 112933), (2464, 112941), (2560, 117037), (2688, 117101), (2880, 149869), (3136, 150381), (3360, 150382), (3520, 150390), (3584, 154486), (3840, 154550), (4032, 187318), (4480, 187830), (4800, 187831), (4928, 187839), (5120, 191935), (5376, 191999), (5760, 224767), (6400, 225279)]⟩
noncomputable def b9 : Bin := ⟨6400, 6656, 1000, 70, 89600000000, -3087295053824000, 193080590336000,
  [(55, 243), (56, 149), (57, 268), (60, 181), (61, 125), (62, 34)],
  [(6656, 224767)],
  [(240, 0), (256, 1), (288, 9), (384, 73), (416, 585), (448, 4681), (720, 37449), (768, 37450), (864, 37458), (1152, 37522), (1200, 38034), (1248, 38035), (1280, 42131), (1344, 42139), (1440, 74907), (1680, 74971), (1792, 74972), (1920, 74980), (2016, 75492), (2080, 75556), (2240, 79652), (2400, 112420), (2560, 112421), (2688, 112429), (2880, 112941), (2912, 113005), (3136, 117101), (3360, 149869), (3584, 149870), (3840, 149878), (4032, 150390), (4160, 150454), (4480, 154550), (4800, 187318), (5120, 187319), (5376, 187327), (5760, 187839), (5824, 187903), (6272, 191999), (6656, 224767)]⟩
noncomputable def b10 : Bin := ⟨6656, 6912, 1002, 85, 109017600000, -3294808220106752, 211697257676800,
  [(55, 164), (56, 176), (57, 211), (58, 120), (60, 120), (61, 102), (62, 109)],
  [(6912, 1798143)],
  [(240, 0), (256, 1), (288, 9), (320, 73), (384, 585), (416, 4681), (448, 37449), (720, 299593), (768, 299594), (864, 299602), (960, 299666), (1152, 300178), (1200, 304274), (1248, 304275), (1280, 337043), (1344, 337051), (1440, 599195), (1600, 599259), (1680, 599771), (1792, 599772), (1920, 599780), (2016, 603876), (2080, 603940), (2240, 636708), (2400, 899364), (2560, 899365), (2688, 899373), (2880, 903469), (2912, 903533), (3136, 936301), (3200, 1198445), (3360, 1198957), (3584, 1198958), (3840, 1198966), (4032, 1203062), (4160, 1203126), (4480, 1235894), (4800, 1498550), (5120, 1498551), (5376, 1498559), (5760, 1502655), (5824, 1502719), (6272, 1535487), (6400, 1797631), (6912, 1798143)]⟩
noncomputable def b11 : Bin := ⟨6912, 7168, 1000, 92, 117760000000, -3701605400576000, 243222446080000,
  [(56, 253), (57, 127), (58, 259), (60, 88), (61, 180), (62, 64), (63, 29)],
  [(7168, 1797631)],
  [(256, 0), (288, 1), (320, 9), (384, 73), (416, 585), (448, 4681), (480, 37449), (768, 299593), (864, 299594), (960, 299602), (1152, 299666), (1248, 300178), (1280, 304274), (1344, 304275), (1440, 337043), (1600, 599195), (1792, 599259), (1920, 599260), (2016, 599772), (2080, 599780), (2240, 603876), (2400, 636708), (2560, 898852), (2688, 898853), (2880, 899365), (2912, 899373), (3136, 903469), (3200, 936237), (3360, 936301), (3584, 1198445), (3840, 1198446), (4032, 1198958), (4160, 1198966), (4480, 1203062), (4800, 1235894), (5120, 1498038), (5376, 1498039), (5760, 1498551), (5824, 1498559), (6272, 1502655), (6400, 1535423), (6720, 1535487), (7168, 1797631)]⟩
noncomputable def b12 : Bin := ⟨7168, 7424, 1001, 88, 112752640000, -3685946390216704, 241104086630400,
  [(56, 212), (57, 180), (58, 230), (59, 53), (61, 133), (62, 50), (63, 143)],
  [(7424, 1798143)],
  [(256, 0), (288, 1), (320, 9), (352, 73), (416, 585), (448, 4681), (480, 37449), (768, 299593), (864, 299594), (960, 299602), (1056, 299666), (1248, 300178), (1280, 304274), (1344, 304275), (1440, 337043), (1600, 599195), (1760, 599259), (1792, 599771), (2016, 599772), (2080, 599780), (2240, 603876), (2400, 636708), (2464, 898852), (2560, 899364), (2880, 899365), (2912, 899373), (3136, 903469), (3200, 936237), (3360, 936301), (3520, 1198445), (3584, 1198957), (4032, 1198958), (4160, 1198966), (4480, 1203062), (4800, 1235894), (4928, 1498038), (5120, 1498550), (5760, 1498551), (5824, 1498559), (6272, 1502655), (6400, 1535423), (6720, 1535487), (7040, 1797631), (7424, 1798143)]⟩
noncomputable def b13 : Bin := ⟨7424, 7680, 9999, 89, 1139086080000, -38420809681207296, 2553397575680000,
  [(56, 1284), (57, 2619), (58, 1476), (59, 1862), (62, 1571), (63, 1145), (64, 42)],
  [(7680, 1798143)],
  [(256, 0), (288, 1), (320, 9), (352, 73), (448, 585), (480, 4681), (512, 37449), (768, 299593), (864, 299594), (960, 299602), (1056, 299666), (1280, 300178), (1344, 300179), (1440, 304275), (1536, 337051), (1600, 599195), (1760, 599259), (1792, 599771), (2016, 599772), (2240, 599780), (2400, 603940), (2464, 636708), (2560, 637220), (2880, 899365), (3136, 899373), (3200, 903469), (3360, 903533), (3520, 936301), (3584, 936813), (4032, 1198958), (4480, 1198966), (4800, 1203126), (4928, 1235894), (5120, 1236406), (5760, 1498551), (6272, 1498559), (6400, 1502655), (6720, 1502719), (7040, 1535487), (7168, 1535999), (7680, 1798143)]⟩
noncomputable def b14 : Bin := ⟨7680, 7936, 1001, 94, 120440320000, -4602413291929600, 292462434713600,
  [(57, 263), (58, 144), (59, 245), (62, 134), (63, 71), (64, 144)],
  [(7936, 224767)],
  [(288, 0), (320, 1), (352, 9), (448, 73), (480, 585), (512, 4681), (864, 37449), (960, 37450), (1056, 37458), (1344, 37522), (1440, 38034), (1536, 42131), (1600, 74899), (1760, 74907), (2016, 74971), (2240, 74972), (2400, 75492), (2464, 79588), (2560, 79652), (2880, 112420), (3136, 112421), (3200, 112933), (3360, 112941), (3520, 117037), (3584, 117101), (4032, 149869), (4480, 149870), (4800, 150390), (4928, 154486), (5120, 154550), (5760, 187318), (6272, 187319), (6400, 187831), (6720, 187839), (7040, 191935), (7168, 191999), (7936, 224767)]⟩
noncomputable def b15 : Bin := ⟨7936, 8192, 1000, 94, 120320000000, -4568872124416000, 287831490560000,
  [(57, 251), (58, 197), (59, 183), (60, 92), (63, 129), (64, 148)],
  [(8192, 225279)],
  [(288, 0), (320, 1), (352, 9), (384, 73), (480, 585), (512, 4681), (864, 37449), (960, 37450), (1056, 37458), (1152, 37522), (1440, 38034), (1536, 42131), (1600, 74899), (1760, 74907), (1920, 74971), (2016, 75483), (2240, 75484), (2400, 75492), (2464, 79588), (2560, 79652), (2688, 112420), (2880, 112932), (3200, 112933), (3360, 112941), (3520, 117037), (3584, 117101), (3840, 149869), (4032, 150381), (4480, 150382), (4800, 150390), (4928, 154486), (5120, 154550), (5376, 187318), (5760, 187830), (6400, 187831), (6720, 187839), (7040, 191935), (7168, 191999), (7680, 224767), (8192, 225279)]⟩

theorem chk0 : checkBin b0 = true := by decide +kernel
theorem chk1 : checkBin b1 = true := by decide +kernel
theorem chk2 : checkBin b2 = true := by decide +kernel
theorem chk3 : checkBin b3 = true := by decide +kernel
theorem chk4 : checkBin b4 = true := by decide +kernel
theorem chk5 : checkBin b5 = true := by decide +kernel
theorem chk6 : checkBin b6 = true := by decide +kernel
theorem chk7 : checkBin b7 = true := by decide +kernel
theorem chk8 : checkBin b8 = true := by decide +kernel
theorem chk9 : checkBin b9 = true := by decide +kernel
theorem chk10 : checkBin b10 = true := by decide +kernel
theorem chk11 : checkBin b11 = true := by decide +kernel
theorem chk12 : checkBin b12 = true := by decide +kernel
theorem chk13 : checkBin b13 = true := by decide +kernel
theorem chk14 : checkBin b14 = true := by decide +kernel
theorem chk15 : checkBin b15 = true := by decide +kernel

/-- Global G=1 hardware theorem for {I, H16}: for every peak in [4, 8) and 15 tails with
    sum >= 3 * peak (arbitrary common denominator d > 0), some byte b < 127 achieves L <= 23/1250. -/
theorem adaptive_ih_hw_upper (d m : Int) (ts : List Int) (hd : 0 < d) (hlen : ts.length = 15)
    (ml : 4096 * d ≤ m) (mh : m ≤ 8192 * d)
    (hb : ∀ x ∈ ts, 0 ≤ x ∧ x ≤ m)
    (hl1 : 3 * m ≤ ts.foldl (· + ·) 0) :
    ∃ b < 127, best b d m + sumErr b d ts ≤ 0 := by
  by_cases h0 : m ≤ 4352 * d
  · exact bin_sound b0 chk0 d m ts hd hlen (by dsimp only [b0]; omega) (by dsimp only [b0]; omega) hb hl1
  by_cases h1 : m ≤ 4608 * d
  · exact bin_sound b1 chk1 d m ts hd hlen (by dsimp only [b1]; omega) (by dsimp only [b1]; omega) hb hl1
  by_cases h2 : m ≤ 4864 * d
  · exact bin_sound b2 chk2 d m ts hd hlen (by dsimp only [b2]; omega) (by dsimp only [b2]; omega) hb hl1
  by_cases h3 : m ≤ 5120 * d
  · exact bin_sound b3 chk3 d m ts hd hlen (by dsimp only [b3]; omega) (by dsimp only [b3]; omega) hb hl1
  by_cases h4 : m ≤ 5376 * d
  · exact bin_sound b4 chk4 d m ts hd hlen (by dsimp only [b4]; omega) (by dsimp only [b4]; omega) hb hl1
  by_cases h5 : m ≤ 5632 * d
  · exact bin_sound b5 chk5 d m ts hd hlen (by dsimp only [b5]; omega) (by dsimp only [b5]; omega) hb hl1
  by_cases h6 : m ≤ 5888 * d
  · exact bin_sound b6 chk6 d m ts hd hlen (by dsimp only [b6]; omega) (by dsimp only [b6]; omega) hb hl1
  by_cases h7 : m ≤ 6144 * d
  · exact bin_sound b7 chk7 d m ts hd hlen (by dsimp only [b7]; omega) (by dsimp only [b7]; omega) hb hl1
  by_cases h8 : m ≤ 6400 * d
  · exact bin_sound b8 chk8 d m ts hd hlen (by dsimp only [b8]; omega) (by dsimp only [b8]; omega) hb hl1
  by_cases h9 : m ≤ 6656 * d
  · exact bin_sound b9 chk9 d m ts hd hlen (by dsimp only [b9]; omega) (by dsimp only [b9]; omega) hb hl1
  by_cases h10 : m ≤ 6912 * d
  · exact bin_sound b10 chk10 d m ts hd hlen (by dsimp only [b10]; omega) (by dsimp only [b10]; omega) hb hl1
  by_cases h11 : m ≤ 7168 * d
  · exact bin_sound b11 chk11 d m ts hd hlen (by dsimp only [b11]; omega) (by dsimp only [b11]; omega) hb hl1
  by_cases h12 : m ≤ 7424 * d
  · exact bin_sound b12 chk12 d m ts hd hlen (by dsimp only [b12]; omega) (by dsimp only [b12]; omega) hb hl1
  by_cases h13 : m ≤ 7680 * d
  · exact bin_sound b13 chk13 d m ts hd hlen (by dsimp only [b13]; omega) (by dsimp only [b13]; omega) hb hl1
  by_cases h14 : m ≤ 7936 * d
  · exact bin_sound b14 chk14 d m ts hd hlen (by dsimp only [b14]; omega) (by dsimp only [b14]; omega) hb hl1
  · exact bin_sound b15 chk15 d m ts hd hlen (by dsimp only [b15]; omega) (by dsimp only [b15]; omega) hb hl1

#print axioms shiftIn
#print axioms shiftOut
#print axioms hw_exclusions
#print axioms adaptive_ih_hw_upper
end UncertaintyIH_HW

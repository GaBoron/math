import BetterBound
/-!
# An arithmetic corollary with explicit geometric premises
See HybridLaws and hybrid-proof.md. This is a conditional strengthening.
The unconditional result Hundred.better_bound is in BetterBound.lean.
-/

noncomputable section
open Set MeasureTheory Metric Real
open scoped ENNReal BigOperators
namespace Hundred
set_option maxHeartbeats 1600000

def objective (a b c : ℝ) := (a-42)*(b-42)*(c-42)+14*(a*b+b*c+c*a)
lemma small_shape (a b c : ℝ) (ha : 200 ≤ a) (hb : 200 ≤ b) (hc : 200 ≤ c)
    (hs : a ≤ 230) (lo : (522.431284:ℝ)^3 < a*b*c) (hi : a*b*c ≤ (529.0808:ℝ)^3) :
    objective a b c < 123100000 := by
  have bp : 0 < b := by linarith
  have cp : 0 < c := by linarith
  have sub := mul_le_mul_of_nonneg_right hs (mul_nonneg bp.le cp.le)
  have bc : 619500 ≤ b*c := by linarith
  have sum : 1574 ≤ b+c := by nlinarith [sq_nonneg (b-c)]
  have x := mul_le_mul_of_nonneg_left sum (show 0 ≤ 28*a-1764 by linarith)
  have y := mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ 28*b*c-230*(28*1574-1764) by linarith)
  unfold objective
  linarith only [hi,x,y]

lemma shape_bound (a b c : ℝ) (ha : 200 ≤ a) (hb : 200 ≤ b) (hc : 200 ≤ c)
    (hi : a*b*c ≤ (529.0808:ℝ)^3) :
    objective a b c < 127315720 := by
  have d := shifted a b c 529.0808 63 (by linarith) (by linarith)
    (by linarith) (by norm_num) (by norm_num) hi
  unfold objective
  linarith only [d,hi]
end Hundred
end

noncomputable section
open Set MeasureTheory Metric Real
open scoped ENNReal BigOperators
namespace Hundred
set_option maxHeartbeats 1600000

open scoped Classical
set_option maxRecDepth 20000

def special (L : P 3) (p : ℕ → P 3) := K.filter fun j =>
  ∃ v : Vertex, ∀ i, along L (p j) v i ≤ 34+23/40*((j:ℝ)+34)

lemma special_card {L : P 3} {p : ℕ → P 3} (h : Packing L p) :
    (special L p).card ≤ 8 := by
  have chooseV : ∀ j, ∃ v : Vertex, j ∈ special L p →
      ∀ i, along L (p j) v i ≤ 34+23/40*((j:ℝ)+34) := by
    intro j
    by_cases hj : j ∈ special L p
    · obtain ⟨w,hw⟩ := (Finset.mem_filter.mp hj).2
      exact ⟨w,fun _ => hw⟩
    exact ⟨fun _ => false,fun hj' => (hj hj').elim⟩
  choose v hv using chooseV
  have inj : Set.InjOn v (↑(special L p)) := by
    intro j hj k hk eq
    by_contra ne
    have aj := memJ (inJ (Finset.mem_filter.mp hj).1)
    have ak := memJ (inJ (Finset.mem_filter.mp hk).1)
    have jr : (34:ℝ) ≤ j := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1
    have kr : (34:ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
    have bound (i : Fin 3) : (p j i-p k i)^2 ≤ (23/40*((j:ℝ)+k))^2 := by
      have x := (hv j hj i)
      have y := (hv k hk i)
      have x' := h.inside j aj i
      have y' := h.inside k ak i
      rw [sq_le_sq,abs_of_nonneg (show 0 ≤ 23/40*((j:ℝ)+k) by positivity),abs_le]
      unfold along at x y
      rw [eq] at x
      cases hvi : v k i <;> simp [hvi] at x y <;> constructor <;> linarith
    have lower := h.sep j aj k ak ne
    rw [sq,Fin.sum_univ_three] at lower
    have pos : 0 < ((j:ℝ)+k)^2 := pow_pos (by linarith) _
    linarith only [lower,pos,bound 0,bound 1,bound 2]
  have card := Finset.card_le_card_of_injOn v
    (fun _ _ => Finset.mem_univ _) inj
  simpa [Vertex,Fintype.card_fun] using card


def rows : List (ℤ × ℤ × ℤ) := [
  (57333, 37763, 19570),
  (79193, 37165, 42029),
  (102156, 36619, 65538),
  (126296, 36101, 90195),
  (151647, 35611, 116037),
  (178241, 35146, 143096),
  (206109, 34704, 171406),
  (235179, 34334, 200846),
  (265052, 34249, 230803),
  (296291, 34181, 262110),
  (328928, 34128, 294801),
  (362991, 34086, 328906),
  (398511, 34055, 364457),
  (435516, 34031, 401485),
  (474034, 34014, 440021),
  (514095, 34000, 480095),
  (555726, 33989, 521738),
  (598955, 33978, 564978),
  (643810, 33965, 609846),
  (690149, 34032, 656118),
  (738044, 34156, 703888),
  (787644, 34273, 753372),
  (838979, 34381, 804598),
  (892072, 34479, 857593),
  (946952, 34565, 912387),
  (1003643, 34638, 969005),
  (1062172, 34696, 1027477),
  (1122565, 34738, 1087828),
  (1184847, 34763, 1150085),
  (1249044, 34769, 1214276),
  (1315181, 34755, 1280426),
  (1383283, 34721, 1348563),
  (1453377, 34665, 1418712),
  (1525486, 34587, 1490899),
  (1599636, 34486, 1565151),
  (1675852, 34360, 1641492),
  (1754129, 34225, 1719905),
  (1834390, 34130, 1800260),
  (1916792, 34010, 1882783),
  (2001359, 33863, 1967496),
  (2088116, 33689, 2054427),
  (2177088, 33489, 2143599),
  (2268299, 33261, 2235038),
  (2361774, 33006, 2328768),
  (2457537, 32724, 2424814),
  (2555614, 32414, 2523201),
  (2656028, 32076, 2623953),
  (2758804, 31711, 2727094),
  (2863967, 31318, 2832649),
  (2971540, 30898, 2940642),
  (3081548, 30452, 3051096),
  (3194015, 29978, 3020043),
  (3308966, 29478, 3137514),
  (3426425, 28952, 3257636),
  (3546416, 28401, 3380429),
  (3668963, 27824, 3505916),
  (3794091, 27223, 3634118),
  (3921823, 26598, 3765056),
  (4052184, 25950, 3898751),
  (4185198, 25279, 4035223),
  (4320890, 24586, 4174493),
  (4459186, 23920, 4316294),
  (4600204, 23236, 4460922),
  (4743594, 22154, 4608408),
  (4889620, 20917, 4758770),
  (5038436, 19655, 4912029),
  (5190067, 18369, 5068203)]
def item (j : ℕ) := rows.getD (j-34) (0,0,0)
def baseMass (j : ℕ) := (item j).1 - max 0 ((item j).2.1-34763)
lemma sum_base : (∑ j ∈ K, baseMass j) - 8*34763+12*7*448 = 127315747 := by
  decide +kernel
lemma sum_short : (∑ j ∈ K, (item j).2.2) + 12*7*448 = 123456989 := by
  decide +kernel
end Hundred
end

noncomputable section
open Set MeasureTheory Metric Real
open scoped ENNReal BigOperators
namespace Hundred
set_option maxHeartbeats 1600000

open scoped Classical
/-- Unformalized geometric inputs from hybrid-proof.md. Each m j denotes the
    mass left after wall losses, overlap corrections and section credits. -/
structure HybridLaws (L : P 3) (p : ℕ → P 3) (m : ℕ → ℝ) : Prop where
  balance : (∑ j ∈ K, m j) + 12*7*448 ≤ objective (L 0) (L 1) (L 2)
  basic : ∀ j ∈ K, ((item j).2.2:ℝ) ≤ m j
  wide : (∀ i, 230 ≤ L i) → ∀ j ∈ K, ((item j).1:ℝ) -
    (if j ∈ special L p then ((item j).2.1:ℝ) else 0) ≤ m j

lemma requiredWide {L : P 3} {p : ℕ → P 3} {m : ℕ → ℝ}
    (h : Packing L p) (law : HybridLaws L p m) (w : ∀ i, 230 ≤ L i) :
    127315747 ≤ objective (L 0) (L 1) (L 2) := by
  have t : (∑ j ∈ K, (baseMass j:ℝ)) ≤
      ∑ j ∈ K, (m j + if j ∈ special L p then (34763:ℝ) else 0) := by
    apply Finset.sum_le_sum
    intro j hj
    have b := law.wide w j hj
    have x : (baseMass j : ℝ) ≤ (item j).1 := by
      exact_mod_cast (show baseMass j ≤ (item j).1 by unfold baseMass;omega)
    have y : (baseMass j : ℝ) ≤ ((item j).1:ℝ) - (item j).2.1 + 34763 := by
      exact_mod_cast (show baseMass j ≤ (item j).1 - (item j).2.1 + 34763 by unfold baseMass;omega)
    split at b <;> rename_i e <;> simp only [e,↓reduceIte] <;> linarith
  rw [← Int.cast_sum,Finset.sum_add_distrib,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul] at t
  have sub : K.filter (fun j => j ∈ special L p) ⊆ special L p :=
    fun _ hj => (Finset.mem_filter.mp hj).2
  have c : ((K.filter (fun j => j ∈ special L p)).card : ℝ) ≤ 8 := by
    exact_mod_cast (Finset.card_le_card sub).trans (special_card h)
  have s : (↑(∑ j ∈ K, baseMass j):ℝ) - 8*34763 +12*7*448 = 127315747 := by
    exact_mod_cast sum_base
  linarith only [t,c,s,law.balance]

theorem hybrid_conditional {L : P 3} {p : ℕ → P 3} {m : ℕ → ℝ}
    (h : Packing L p) (law : HybridLaws L p m) :
    (529.0808:ℝ)^3 < L 0*L 1*L 2 := by
  by_contra! hi
  have a := side h 0
  have b := side h 1
  have c := side h 2
  by_cases w : ∀ i, 230 ≤ L i
  · linarith only [shape_bound _ _ _ a b c hi,requiredWide h law w]
  have g := Finset.sum_le_sum law.basic
  rw [← Int.cast_sum] at g
  have s : (↑(∑ j ∈ K, (item j).2.2):ℝ) + 12*7*448 = 123456989 := by
    exact_mod_cast sum_short
  have n : 123456989 ≤ objective (L 0) (L 1) (L 2) := by linarith only [s,g,law.balance]
  have lo := better_bound h
  push_neg at w
  obtain ⟨i,he⟩ := w
  unfold objective at n
  fin_cases i
  · change L 0 < 230 at he
    have q := small_shape _ _ _ a b c he.le lo hi
    unfold objective at q
    linarith
  · change L 1 < 230 at he
    have q := small_shape _ _ _ b a c he.le (by linarith only [lo]) (by linarith only [hi])
    unfold objective at q
    linarith
  · change L 2 < 230 at he
    have q := small_shape _ _ _ c a b he.le (by linarith only [lo]) (by linarith only [hi])
    unfold objective at q
    linarith

#print axioms hybrid_conditional
end Hundred
end

noncomputable section
open Set MeasureTheory Metric Real
open scoped ENNReal BigOperators
namespace Hundred
set_option maxHeartbeats 1600000

def contact (r s a b : ℝ) :=
  12*r*s+2*(r+s)*(a+b)-6*(r-s)*(a-b)-3*(a-b)^2
def combined (r s t v c d g : ℝ) :=
  c*(s^2-(r+s+g-t)^2)+d*(r^2-(r+s+g-v)^2)

/-- Two endpoint checks suffice for every real gap up to separation. -/
lemma variable_pair (r s a b t v c d g : ℝ) (hr : 34 ≤ r) (hs : 34 ≤ s)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hg : 0 ≤ g) (hu : g ≤ a+b)
    (chordTest : (a+b)*(4*(r+s)+2*(a+b)) ≤ contact r s a b)
    (leftTest : (a+b)^2*contact r s a b/12 ≤ combined r s t v c d 0)
    (rightTest : 0 ≤ combined r s t v c d (a+b)) :
    lens (r+a) (s+b) (r+s+g)*π ≤
      c*max 0 (s^2-(r+s+g-t)^2)/(r+s+g)*π +
      d*max 0 (r^2-(r+s+g-v)^2)/(r+s+g)*π := by
  have pos : 0 < r+s+g := by linarith
  have h := sub_nonneg.mpr hu
  have h1 := mul_nonneg (mul_nonneg hg h)
    (show 0 ≤ contact r s a b-(a+b)*(4*(r+s)+2*(a+b))+
      (4*(r+s)+a+b)*g+g^2 from
      add_nonneg (add_nonneg (sub_nonneg.mpr chordTest)
        (mul_nonneg (by linarith) hg)) (sq_nonneg _))
  have x : lens (r+a) (s+b) (r+s+g)*(r+s+g) ≤
      (a+b-g)*(a+b)*contact r s a b/12 := by
    unfold lens
    rw [← div_div,div_mul_cancel₀ _ pos.ne']
    unfold contact at h1 ⊢
    linarith only [h1]
  have y : (a+b-g)*(a+b)*contact r s a b/12 ≤ combined r s t v c d g := by
    apply le_of_mul_le_mul_left _ (add_pos ha hb)
    have l := mul_le_mul_of_nonneg_left leftTest h
    have m := mul_nonneg hg rightTest
    have n := mul_nonneg (mul_nonneg (add_nonneg hc hd) (add_pos ha hb).le) (mul_nonneg hg h)
    unfold combined at l m ⊢
    linarith only [l,m,n]
  rw [← add_mul,← add_div]
  apply mul_le_mul_of_nonneg_right _ pi_pos.le
  rw [le_div_iff₀ pos]
  exact (x.trans y).trans (add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) hc)
    (mul_le_mul_of_nonneg_left (le_max_right _ _) hd))

#print axioms variable_pair
end Hundred
end

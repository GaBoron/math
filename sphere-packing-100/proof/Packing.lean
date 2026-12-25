import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-!
# 半径 1 到 100 的球装入长方体
Lean 4.24.0，Mathlib v4.24.0。入口为 Hundred.lower_bound。
Packing 的两个条件仅为球心到六面至少一个半径、球心距离平方至少为半径和的平方。
三边用 L 0、L 1、L 2 表示。球体取开球，因此允许相切。
-/

/-! ## 欧氏空间与截面 -/
noncomputable section
open Set MeasureTheory Metric Real
open scoped ENNReal BigOperators
namespace Hundred
abbrev P (n : ℕ) := Fin n → ℝ
def sq {n : ℕ} (x y : P n) := ∑ i, (x i-y i)^2
def disk {n : ℕ} (p : P n) (q : ℝ) := {x | sq x p < q}

def cut (p : P 3) (i : Fin 3) (r t : ℝ) :=
  disk (n:=2) (fun j => p (i.succAbove j)) (r^2-(t-p i)^2)

abbrev point {n : ℕ} (x : P n) : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x

lemma sq_dist {n : ℕ} (x y : P n) :
    dist (point x) (point y) ^ 2 = sq x y := by
  simp [EuclideanSpace.dist_sq_eq, Real.dist_eq, sq, point]

lemma disk_meas {n : ℕ} (p : P n) (q : ℝ) : MeasurableSet (disk p q) := by
  unfold disk sq
  apply measurableSet_lt _ measurable_const
  fun_prop

lemma disk_eq {n : ℕ} (p : P n) {r : ℝ} (hr : 0 ≤ r) :
    disk p (r^2) = point ⁻¹' ball (point p) r := by
  ext x
  change sq x p < r^2 ↔ dist (point x) (point p) < r
  rw [← sq_dist, sq_lt_sq, abs_of_nonneg dist_nonneg, abs_of_nonneg hr]

lemma vol3 (p : P 3) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (disk p (r^2)) = r^3 * (π*4/3) := by
  rw [measureReal_def, disk_eq p hr,
      (PiLp.volume_preserving_toLp (Fin 3)).measure_preimage measurableSet_ball.nullMeasurableSet,
      EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hr, ENNReal.toReal_ofReal (by positivity)]

lemma vol2 (p : P 2) (q : ℝ) :
    volume (disk p q) = ENNReal.ofReal (q * π) := by
  by_cases h : 0 ≤ q
  · conv_lhs => rw [← Real.sq_sqrt h, disk_eq p (Real.sqrt_nonneg q)]
    rw [(PiLp.volume_preserving_toLp (Fin 2)).measure_preimage measurableSet_ball.nullMeasurableSet,
      EuclideanSpace.volume_ball_fin_two, ← ENNReal.ofReal_pow (Real.sqrt_nonneg q),
      Real.sq_sqrt h, ENNReal.ofReal_mul h]
  · have z : disk p q = ∅ := by
      ext x
      have : 0 ≤ sq x p := Finset.sum_nonneg fun _ _ => sq_nonneg _
      simp [disk, show ¬sq x p < q by linarith]
    rw [z, measure_empty, ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg
      (le_of_not_ge h) Real.pi_pos.le)]

lemma cut_mem (p : P 3) (i : Fin 3) (r t : ℝ) (y : P 2) :
    y ∈ cut p i r t ↔
      (i.insertNth (α:=fun _ => ℝ) t y) ∈ disk p (r^2) := by
  unfold cut disk sq
  simp only [mem_setOf_eq]
  rw [Fin.sum_univ_succAbove _ i]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  constructor <;> intro ht <;> linarith

structure Packing (L : P 3) (p : ℕ → P 3) : Prop where
  inside : ∀ j ∈ Finset.Icc (1:ℕ) 100, ∀ i, (j:ℝ) ≤ p j i ∧ p j i + (j:ℝ) ≤ L i
  sep : ∀ j ∈ Finset.Icc (1:ℕ) 100, ∀ k ∈ Finset.Icc (1:ℕ) 100, j ≠ k →
    ((j:ℝ)+k)^2 ≤ sq (p j) (p k)

lemma coord {p x : P 3} {r : ℝ} (hr : 0 ≤ r) (h : x ∈ disk p (r^2)) (i : Fin 3) :
    p i-r < x i ∧ x i < p i+r := by
  rw [disk_eq p hr] at h
  have ht := lt_of_le_of_lt (PiLp.dist_apply_le (point x) (point p) i) (mem_ball.mp h)
  rw [Real.dist_eq, abs_lt] at ht
  change -r < x i - p i ∧ x i - p i < r at ht
  constructor <;> linarith

end Hundred
end

/-! ## 用 Fubini 和原函数计算球段体积 -/
noncomputable section
open Set MeasureTheory Metric Real
open scoped ENNReal BigOperators
namespace Hundred
set_option maxHeartbeats 1600000

def slab (p : P 3) (i : Fin 3) (r a b : ℝ) :=
  disk p (r^2) ∩ {x | x i ∈ Set.Ioc a b}

lemma slab_eq (p : P 3) (i : Fin 3) (r a b : ℝ) (hab : a ≤ b)
    (ha : p i-r ≤ a) (hb : b ≤ p i + r) :
    volume (slab p i r a b) =
    ENNReal.ofReal (((b-a)*r^2 - ((b-p i)^3-(a-p i)^3)/3)*π) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i
  have hmp : MeasurePreserving e.symm volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) i).symm
  have meas : MeasurableSet (slab p i r a b) :=
    (disk_meas _ _).inter (measurableSet_Ioc.preimage (measurable_pi_apply i))
  let f : ℝ → ℝ := fun t => (r^2 - (t-p i)^2)*π
  have fc : Continuous f := by unfold f; fun_prop
  have nn : ∀ t ∈ Ioc a b, 0 ≤ f t := by
    intro t ht
    apply mul_nonneg _ pi_pos.le
    exact sub_nonneg.mpr (by nlinarith [ht.1,ht.2])
  have intF : (∫ t in a..b, f t) =
      ((b-a)*r^2 - ((b-p i)^3-(a-p i)^3)/3)*π := by
    let F : ℝ → ℝ := fun t => (t*r^2-(t-p i)^3/3)*π
    have der (x : ℝ) (_ : x ∈ uIcc a b) : HasDerivAt F (f x) x := by
      unfold F f
      convert (((hasDerivAt_id' x).mul_const (r^2)).sub
        ((((hasDerivAt_id' x).sub_const (p i)).pow 3).div_const 3)).mul_const π using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt der (fc.intervalIntegrable a b)]
    unfold F
    ring
  rw [← intF, intervalIntegral.integral_of_le hab,
      ofReal_integral_eq_lintegral_ofReal (fc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
       (Filter.eventually_of_mem (ae_restrict_mem measurableSet_Ioc) nn),
      ← hmp.measure_preimage meas.nullMeasurableSet, ← lintegral_indicator measurableSet_Ioc]
  change (volume.prod volume) _ = _
  rw [Measure.prod_apply (meas.preimage e.symm.measurable)]
  apply lintegral_congr
  intro t
  by_cases ht : t ∈ Ioc a b
  · rw [indicator_of_mem ht]
    have hset : Prod.mk t ⁻¹' (e.symm ⁻¹' slab p i r a b) = cut p i r t := by
      ext y
      rw [cut_mem]
      change (i.insertNth (α:=fun _ => ℝ) t y ∈ disk p (r^2) ∧
        i.insertNth (α:=fun _ => ℝ) t y i ∈ Ioc a b) ↔ _
      simp [ht]
    rw [hset]
    exact vol2 _ _
  · rw [indicator_of_notMem ht]
    have hset : Prod.mk t ⁻¹' (e.symm ⁻¹' slab p i r a b) = ∅ := by
      ext y
      change (i.insertNth (α:=fun _ => ℝ) t y ∈ disk p (r^2) ∧
        i.insertNth (α:=fun _ => ℝ) t y i ∈ Ioc a b) ↔ _
      simp [ht]
    rw [hset,measure_empty]

end Hundred
end

/-! ## 用深度 58 处的切面控制两侧球冠 -/
noncomputable section
open Set MeasureTheory Metric Real
open scoped ENNReal BigOperators
namespace Hundred
set_option maxHeartbeats 1600000

def cap (r u : ℝ) := u^2*(r-u/3)
def err (r : ℝ) := (1024:ℝ)/3*max 0 (84-r)
def price : ℝ := 1024/87

lemma est (r u : ℝ) (hr : 32 ≤ r) (hu : u ≤ 32) :
    cap r (max 0 u) ≤ price * max 0 (r^2-(r-26-u)^2) + err r := by
  have ep : 0 ≤ err r := by unfold err; positivity
  have kp : 0 < price := by unfold price; norm_num
  by_cases he : u ≤ 0
  · rw [max_eq_left he]
    simp only [cap, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
    exact add_nonneg (mul_nonneg kp.le (le_max_left _ _)) ep
  have hp := le_of_not_ge he
  rw [max_eq_right hp]
  have e1 : 1024/3*(84-r) ≤ err r :=
    mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)
  have e0 : -(1024/87)*(r^2-(r-26)^2) ≤ err r := by nlinarith
  have l1 := mul_le_mul_of_nonneg_left e1 hp
  have l0 := mul_le_mul_of_nonneg_left e0 (sub_nonneg.mpr hu)
  have chord := mul_nonneg (mul_nonneg hp (sub_nonneg.mpr hu))
    (show 0 ≤ r+(1024:ℝ)/87-(u+32)/3 by linarith)
  have hl := mul_le_mul_of_nonneg_left (le_max_right (0:ℝ) (r^2-(r-26-u)^2)) kp.le
  unfold price at hl ⊢
  unfold cap
  linarith only [l1,l0,chord,hl]

lemma far_est (r u : ℝ) (hr : 32 ≤ r) (hu : u ≤ 18) :
    cap r (max 0 u) ≤ price * max 0 (r^2-(r-26-u)^2) := by
  have kp : 0 < price := by unfold price; norm_num
  by_cases he : u ≤ 0
  · rw [max_eq_left he, show cap r 0 = 0 by simp [cap]]
    exact mul_nonneg kp.le (le_max_left _ _)
  have hp := le_of_not_ge he
  rw [max_eq_right hp]
  have e1 : cap r 18 ≤ price*(r^2-(r-26-18)^2) := by unfold cap price; nlinarith
  have e0 : -(1024/87)*(r^2-(r-26)^2) ≤ 0 := by nlinarith
  have l1 := mul_le_mul_of_nonneg_left e1 hp
  have l0 := mul_le_mul_of_nonneg_left e0 (sub_nonneg.mpr hu)
  have chord := mul_nonneg (mul_nonneg hp (sub_nonneg.mpr hu))
    (show 0 ≤ r+(1024:ℝ)/87-(u+18)/3 by linarith)
  have hl := mul_le_mul_of_nonneg_left (le_max_right (0:ℝ) (r^2-(r-26-u)^2)) kp.le
  unfold price at hl l1 ⊢
  unfold cap at l1 ⊢
  linarith only [l1,l0,chord,hl]

def charge (x L r : ℝ) := if x ≤ r+14 ∨ L-x ≤ r+14 then err r else 0

lemma cut_value (p : P 3) (i : Fin 3) (r t : ℝ) :
    volume.real (cut p i r t) = max 0 (r^2-(t-p i)^2)*π := by
  rw [measureReal_def, cut, vol2]
  by_cases h : 0 ≤ r^2-(t-p i)^2
  · rw [max_eq_right h, ENNReal.toReal_ofReal (mul_nonneg h pi_pos.le)]
  · rw [max_eq_left (le_of_not_ge h), zero_mul, ENNReal.ofReal_of_nonpos
      (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) pi_pos.le), ENNReal.toReal_zero]

def low (p : P 3) (i : Fin 3) (r : ℝ) :=
  slab p i r (p i-r) (p i-r+max 0 (32+r-p i))
def high (p : P 3) (i : Fin 3) (r L : ℝ) :=
  slab p i r (p i+r-max 0 (32+r-(L-p i))) (p i+r)

lemma cap_price (p : P 3) (i : Fin 3) (r L : ℝ) (hr : 32 ≤ r) (hL : 200 ≤ L)
    (hx : r ≤ p i) (hy : p i+r ≤ L) :
    volume.real (low p i r) + volume.real (high p i r L) ≤
      price * (volume.real (cut p i r 58) + volume.real (cut p i r (L-58))) + charge (p i) L r*π := by
  let u := 32+r-p i
  let v := 32+r-(L-p i)
  have hu : u ≤ 32 := by unfold u; linarith
  have hv : v ≤ 32 := by unfold v; linarith
  have up : 0 ≤ max 0 u := le_max_left _ _
  have vp : 0 ≤ max 0 v := le_max_left _ _
  have ut : max 0 u ≤ 32 := max_le (by norm_num) hu
  have vt : max 0 v ≤ 32 := max_le (by norm_num) hv
  have hc (w : ℝ) (hw : w ≤ 32) : 0 ≤ cap r w*π :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) pi_pos.le
  have cl : volume.real (low p i r) = cap r (max 0 u)*π := by
    change (volume (slab p i r (p i-r) (p i-r+max 0 u))).toReal = _
    rw [slab_eq p i r _ _ (by linarith) le_rfl (by linarith)]
    convert ENNReal.toReal_ofReal (hc _ ut) using 3
    unfold cap
    ring
  have ch : volume.real (high p i r L) = cap r (max 0 v)*π := by
    change (volume (slab p i r (p i+r-max 0 v) (p i+r))).toReal = _
    rw [slab_eq p i r _ _ (by linarith) (by linarith) le_rfl]
    convert ENNReal.toReal_ofReal (hc _ vt) using 3
    unfold cap
    ring
  rw [cl,ch,cut_value,cut_value, ← add_mul, ← add_mul, ← mul_assoc, ← add_mul]
  apply mul_le_mul_of_nonneg_right _ pi_pos.le
  rw [show (58-p i)^2 = (r-26-u)^2 by unfold u; ring,
      show (L-58-p i)^2 = (r-26-v)^2 by unfold v; ring]
  have a := est r u hr hu
  have b := est r v hr hv
  have kp : 0 < price := by unfold price; norm_num
  unfold charge
  split
  next near =>
    by_cases big : 84 ≤ r
    · have ez : err r = 0 := by simp [err,max_eq_left (sub_nonpos.mpr big)]
      rw [ez] at a b ⊢
      linarith
    have alt : u ≤ 18 ∨ v ≤ 18 := by unfold u v; by_contra! h; linarith
    rcases alt with f|f
    · linarith [far_est r u hr f]
    · linarith [far_est r v hr f]
  next far =>
    push_neg at far
    have f : u ≤ 18 := by unfold u; linarith
    have g : v ≤ 18 := by unfold v; linarith
    linarith [far_est r u hr f,far_est r v hr g]

end Hundred
end

/-! ## 内核、平行截面与不相交性 -/
noncomputable section
open Set MeasureTheory Metric Real
open scoped ENNReal BigOperators
namespace Hundred
set_option maxHeartbeats 1640000

abbrev J := Finset.Icc (32:ℕ) 100
def core (L : P 3) : Set (P 3) := Icc (fun _ => 32) (fun i => L i-32)
def face (L : P 3) (i : Fin 3) : ℝ := ∏ j : Fin 2, L (i.succAbove j)
def body (p : ℕ → P 3) (j : ℕ) := disk (p j) ((j:ℝ)^2)

variable {L : P 3} {p : ℕ → P 3}

lemma memJ {j : ℕ} (hj : j ∈ J) : j ∈ Finset.Icc (1:ℕ) 100 := by
  simp only [J,Finset.mem_Icc] at *
  omega

lemma side (h : Packing L p) (i : Fin 3) : 200 ≤ L i := by
  have a := h.inside 100 (by decide) i
  norm_num at a
  linarith

lemma apart (h : Packing L p) (j k : ℕ) (hj : j ∈ J) (hk : k ∈ J) (ne : j ≠ k) :
    Disjoint (body p j) (body p k) := by
  have he := h.sep j (memJ hj) k (memJ hk) ne
  rw [← sq_dist] at he
  have hd : (j:ℝ)+k ≤ dist (point (p j)) (point (p k)) := by
    rw [sq_le_sq, abs_of_nonneg (by positivity : (0:ℝ) ≤ j+(k:ℝ)),
      abs_of_nonneg dist_nonneg] at he
    exact he
  unfold body
  rw [disk_eq _ (Nat.cast_nonneg j), disk_eq _ (Nat.cast_nonneg k)]
  exact disjoint_left.mpr fun _ hx hy => disjoint_left.mp (ball_disjoint_ball hd) hx hy

lemma section_bound (h : Packing L p) (i : Fin 3) (t : ℝ) :
    (∑ j ∈ J, volume.real (cut (p j) i j t)) ≤ face L i := by
  let f := fun j : ℕ => cut (p j) i j t
  have hd : (↑J : Set ℕ).PairwiseDisjoint f := by
    intro j hj k hk ne
    apply disjoint_left.mpr
    intro y hy hz
    exact disjoint_left.mp (apart h j k hj hk ne)
      ((cut_mem _ _ _ _ _).mp hy) ((cut_mem _ _ _ _ _).mp hz)
  let b : P 2 := fun k => L (i.succAbove k)
  have hb : (0 : P 2) ≤ b := by
    intro k
    exact le_trans (by norm_num : (0:ℝ) ≤ 200) (side h _)
  have sub : (⋃ j ∈ J, f j) ⊆ Icc (0 : P 2) b := by
    intro y hy
    obtain ⟨j,hj,hy⟩ := mem_iUnion₂.mp hy
    have g := (cut_mem _ _ _ _ _).mp hy
    have both (k : Fin 2) : 0 ≤ y k ∧ y k ≤ b k := by
      have u := coord (Nat.cast_nonneg j) g (i.succAbove k)
      rw [Fin.insertNth_apply_succAbove] at u
      have a := h.inside j (memJ hj) (i.succAbove k)
      unfold b
      constructor <;> linarith
    exact ⟨fun k => (both k).1, fun k => (both k).2⟩
  have hm : ∀ j ∈ J, MeasurableSet (f j) := fun j _ => disk_meas _ _
  have fin : ∀ j ∈ J, volume (f j) ≠ ⊤ := by
    intro j hj
    unfold f cut
    rw [vol2]
    exact ENNReal.ofReal_ne_top
  rw [← measureReal_biUnion_finset hd hm fin]
  refine (measureReal_mono sub isCompact_Icc.measure_lt_top.ne).trans ?_
  rw [measureReal_def,Real.volume_Icc_pi_toReal hb]
  simp [face,b]

def inner (L : P 3) (p : ℕ → P 3) (j : ℕ) := body p j ∩ core L

lemma core_bound (h : Packing L p) :
    (∑ j ∈ J, volume.real (inner L p j)) ≤ ∏ i, (L i-64) := by
  have hd : (↑J : Set ℕ).PairwiseDisjoint (inner L p) := by
    intro j hj k hk ne
    exact (apart h j k hj hk ne).mono inter_subset_left inter_subset_left
  have hm : ∀ j ∈ J, MeasurableSet (inner L p j) :=
    fun j _ => (disk_meas _ _).inter measurableSet_Icc
  have hf : volume (core L) ≠ ⊤ := isCompact_Icc.measure_lt_top.ne
  have fin : ∀ j ∈ J, volume (inner L p j) ≠ ⊤ :=
    fun _ _ => ne_top_of_le_ne_top hf (measure_mono inter_subset_right)
  have sub : (⋃ j ∈ J, inner L p j) ⊆ core L :=
    iUnion₂_subset fun _ _ => inter_subset_right
  rw [← measureReal_biUnion_finset hd hm fin]
  refine (measureReal_mono sub hf).trans ?_
  have hl : (fun _ : Fin 3 => (32:ℝ)) ≤ (fun i => L i-32) :=
    fun i => by change 32 ≤ L i-32; linarith [side h i]
  rw [measureReal_def, core, Real.volume_Icc_pi_toReal hl]
  exact le_of_eq (Finset.prod_congr rfl (fun _ _ => by ring))

def ends (L : P 3) (p : P 3) (r : ℝ) (i : Fin 3) :=
  low p i r ∪ high p i r (L i)

lemma cover (L : P 3) (p : ℕ → P 3) (j : ℕ) :
    body p j ⊆ inner L p j ∪ ⋃ i, ends L (p j) j i := by
  intro x hx
  by_cases hcore : x ∈ core L
  · exact Or.inl ⟨hx,hcore⟩
  right
  by_contra bad
  apply hcore
  have hi (i : Fin 3) : 32 ≤ x i ∧ x i ≤ L i-32 := by
    have u := coord (Nat.cast_nonneg j) hx i
    have v : x ∉ ends L (p j) j i := fun h => bad (mem_iUnion.mpr ⟨i,h⟩)
    constructor
    · by_contra! hh
      exact v (Or.inl ⟨hx,u.1,by linarith [le_max_right (0:ℝ) (32+j-p j i)]⟩)
    · by_contra! hh
      have b := le_max_right (0:ℝ) (32+j-(L i-p j i))
      have b' := le_max_left (0:ℝ) (32+j-(L i-p j i))
      exact v (Or.inr ⟨hx,by rw [max_def]; split <;> linarith, u.2.le⟩)
  exact ⟨fun i => (hi i).1,fun i => (hi i).2⟩

end Hundred
end

/-! ## 每个箱角最多对应一个额外计费的球 -/
noncomputable section
open Set MeasureTheory Metric Real
open scoped ENNReal BigOperators
namespace Hundred
set_option maxHeartbeats 1600000

abbrev Vertex := Fin 3 → Bool

def along (L x : P 3) (v : Vertex) (i : Fin 3) :=
  if v i then L i - x i else x i

def Near (L : P 3) (p : ℕ → P 3) (j : ℕ) :=
  ∃ v : Vertex, ∀ i, along L (p j) v i ≤ min 98 ((j:ℝ)+15)

open scoped Classical

def corners (L : P 3) (p : ℕ → P 3) := J.filter (Near L p)

lemma corner_card {L : P 3} {p : ℕ → P 3} (h : Packing L p) :
    (corners L p).card ≤ 8 := by
  have chooseV : ∀ j, ∃ v : Vertex, j ∈ corners L p →
      ∀ i, along L (p j) v i ≤ min 98 ((j:ℝ)+15) := by
    intro j
    by_cases hj : j ∈ corners L p
    · obtain ⟨w,hw⟩ := (Finset.mem_filter.mp hj).2
      exact ⟨w,fun _ => hw⟩
    exact ⟨fun _ => false,fun hj' => (hj hj').elim⟩
  choose v hv using chooseV
  have inj : Set.InjOn v (↑(corners L p)) := by
    intro j hj k hk eq
    by_contra ne
    have aj := memJ (Finset.mem_filter.mp hj).1
    have ak := memJ (Finset.mem_filter.mp hk).1
    have jr : (32:ℝ) ≤ j := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1
    have kr : (32:ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
    have bound (i : Fin 3) : (p j i-p k i)^2 ≤ (23/40*((j:ℝ)+k))^2 := by
      have x := le_min_iff.mp (hv j hj i)
      have y := le_min_iff.mp (hv k hk i)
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

end Hundred
end

/-! ## 合并六个箱壁的估计 -/
noncomputable section
open Set MeasureTheory Metric Real
open scoped ENNReal BigOperators
namespace Hundred
set_option maxHeartbeats 1640000

variable {L : P 3} {p : ℕ → P 3}
def pairArea (L : P 3) (p : ℕ → P 3) (i : Fin 3) (j : ℕ) :=
  volume.real (cut (p j) i j 58) + volume.real (cut (p j) i j (L i-58))

def mass (j : ℕ) := (j:ℝ)^3*(π*4/3) - 2*(err j*π)

open scoped Classical
def bonus (L : P 3) (p : ℕ → P 3) (j : ℕ) :=
  if j ∈ corners L p then (1024:ℝ)/3*52*π else 0

lemma bonus_sum (h : Packing L p) :
    (∑ j ∈ J, bonus L p j) ≤ 8*(1024/3*52*π) := by
  unfold bonus
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have eq : J.filter (fun j => j ∈ corners L p) = corners L p := by
    ext j
    simp [corners,and_assoc]; tauto
  rw [eq]
  exact_mod_cast corner_card h

lemma fee_bound (L : P 3) (p : ℕ → P 3) (j : ℕ) (hj : j ∈ J) :
    (∑ i, charge (p j i) (L i) j * π) ≤ 2*(err j*π) + bonus L p j := by
  have ep : 0 ≤ err j := by unfold err; positivity
  have bon : 0 ≤ bonus L p j := by unfold bonus; split <;> positivity
  have le (i : Fin 3) : charge (p j i) (L i) j * π ≤ err j * π := by
    unfold charge
    split <;> simp [mul_nonneg ep pi_pos.le]
  rw [Fin.sum_univ_three]
  by_cases big : 84 ≤ (j:ℝ)
  · have zero : err j = 0 := by simp [err,max_eq_left (sub_nonpos.mpr big)]
    linarith [le 0,le 1,le 2,congrArg (fun z => z*π) zero]
  by_cases allnear : ∀ i, p j i ≤ (j:ℝ)+14 ∨ L i - p j i ≤ (j:ℝ)+14
  · have mem : j ∈ corners L p := by
      refine Finset.mem_filter.mpr ⟨hj, ?_⟩
      refine ⟨fun i => decide (L i - p j i ≤ (j:ℝ)+14),?_⟩
      intro i
      have near := allnear i
      by_cases hh : L i - p j i ≤ (j:ℝ)+14
      · simp [along,hh]; constructor <;> linarith
      · have hh' := near.resolve_right hh
        simp [along,hh]; constructor <;> linarith
    have jr : (32:ℝ) ≤ j := by exact_mod_cast (Finset.mem_Icc.mp hj).1
    have em : err j ≤ 1024/3*52 := by
      unfold err
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact max_le (by norm_num) (by linarith)
    unfold bonus
    rw [if_pos mem]
    linarith [le 0,le 1,le 2,mul_le_mul_of_nonneg_right em pi_pos.le]
  obtain ⟨i,hi⟩ := not_forall.mp allnear
  have z : charge (p j i) (L i) j * π = 0 := by rw [charge,if_neg hi,zero_mul]
  have x := le 0
  have y := le 1
  have w := le 2
  fin_cases i <;> linarith!

lemma one (h : Packing L p) (j : ℕ) (hj : j ∈ J) :
    mass j ≤ volume.real (inner L p j) + price * (∑ i, pairArea L p i j) + bonus L p j := by
  let E := ends L (p j) j
  have hr : (32:ℝ) ≤ j := by exact_mod_cast (Finset.mem_Icc.mp hj).1
  have hf : volume (body p j) ≠ ⊤ := by
    unfold body
    rw [disk_eq _ (Nat.cast_nonneg j), (PiLp.volume_preserving_toLp (Fin 3)).measure_preimage
      measurableSet_ball.nullMeasurableSet, EuclideanSpace.volume_ball_fin_three]
    finiteness
  have sub : inner L p j ∪ (⋃ i, E i) ⊆ body p j :=
    union_subset inter_subset_left (iUnion_subset fun i =>
      union_subset inter_subset_left inter_subset_left)
  have a := measureReal_mono (cover L p j) (ne_top_of_le_ne_top hf (measure_mono sub))
  have b := measureReal_union_le (μ:=volume) (inner L p j) (⋃ i, E i)
  have c := measureReal_iUnion_fintype_le (μ:=volume) E
  have d : (∑ i, volume.real (E i)) ≤
      ∑ i, (price * pairArea L p i j + charge (p j i) (L i) j*π) := by
    apply Finset.sum_le_sum
    intro i _
    exact (measureReal_union_le _ _).trans
      (cap_price (p j) i j (L i) hr (side h i) (h.inside j (memJ hj) i).1
        (h.inside j (memJ hj) i).2)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at d
  unfold body at a
  rw [vol3 _ (Nat.cast_nonneg j)] at a
  unfold mass
  change _ ≤ volume.real (inner L p j ∪ ⋃ i, E i) at a
  linarith only [a,b,c,d,fee_bound L p j hj]

lemma face_sum (L : P 3) :
    (∑ i, face L i) = L 0*L 1 + L 1*L 2 + L 2*L 0 := by
  rw [Fin.sum_univ_three]
  unfold face
  simp only [Fin.prod_univ_two]
  change L 1*L 2 + L 0*L 2 + L 0*L 1 = _
  ring

lemma balance (h : Packing L p) :
    (∑ j ∈ J, mass j) ≤
    (L 0-64)*(L 1-64)*(L 2-64) +
      (2048:ℝ)/87*(L 0*L 1 + L 1*L 2 + L 2*L 0) + 8*(1024/3*52*π) := by
  have a := Finset.sum_le_sum (one h)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm (s:=J)] at a
  have b : (∑ i, ∑ j ∈ J, pairArea L p i j) ≤ ∑ i, (2*face L i) := by
    apply Finset.sum_le_sum
    intro i _
    unfold pairArea
    rw [Finset.sum_add_distrib, two_mul]
    exact add_le_add (section_bound h i 58) (section_bound h i _)
  rw [← Finset.mul_sum, face_sum] at b
  have c := core_bound h
  rw [Fin.prod_univ_three] at c
  unfold price at a
  linarith only [a,b,c,bonus_sum h]

end Hundred
end

/-! ## 固定体积时的长方体比较 -/
noncomputable section
open Set MeasureTheory Metric Real
open scoped ENNReal BigOperators
namespace Hundred
set_option maxHeartbeats 1640000

lemma tripleAM (x y z t : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : t^3 ≤ x*y*z) : 3*t ≤ x+y+z := by
  have w : (3*t)^3 ≤ (x+y+z)^3 := by
    have e := mul_nonneg (show 0 ≤ x+y+z by positivity)
      (show 0 ≤ (x-y)^2+(y-z)^2+(z-x)^2 by positivity)
    linarith only [h,e,mul_nonneg hx (sq_nonneg (y-z)),mul_nonneg hy (sq_nonneg (z-x)),
      mul_nonneg hz (sq_nonneg (x-y))]
  exact le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity) w

lemma shifted (a b c s k : ℝ) (ha : k ≤ a) (hb : k ≤ b) (hc : k ≤ c)
    (hs : k ≤ s) (hk : 0 ≤ k) (hv : a*b*c ≤ s^3) :
    (a-k)*(b-k)*(c-k) ≤ (s-k)^3 := by
  by_contra! bad
  set x := a-k
  set y := b-k
  set z := c-k
  set t := s-k
  have hx : 0 ≤ x := sub_nonneg.mpr ha
  have hy : 0 ≤ y := sub_nonneg.mpr hb
  have hz : 0 ≤ z := sub_nonneg.mpr hc
  have ht : 0 ≤ t := sub_nonneg.mpr hs
  have first := tripleAM x y z t hx hy hz bad.le
  have w : (t^2)^3 ≤ (x*y)*(y*z)*(z*x) := by
    rw [show (t^2)^3 = (t^3)^2 by ring,
        show (x*y)*(y*z)*(z*x) = (x*y*z)^2 by ring]
    gcongr
  have second := tripleAM (x*y) (y*z) (z*x) (t^2) (by positivity)
    (by positivity) (by positivity) w
  have inv : (x+k)*(y+k)*(z+k) ≤ (t+k)^3 := by
    simpa [x,y,z,t] using hv
  linarith only [bad,inv,mul_le_mul_of_nonneg_left first (sq_nonneg k),
    mul_le_mul_of_nonneg_left second hk]

lemma compareBox (a b c s : ℝ) (ha : 200 ≤ a) (hb : 200 ≤ b) (hc : 200 ≤ c)
    (hv : a*b*c ≤ s^3) (hs : 200 ≤ s) :
    (a-64)*(b-64)*(c-64) + (2048:ℝ)/87*(a*b+b*c+c*a) ≤
    (s-64)^3 + (6144:ℝ)/87*s^2 := by
  have g := shifted a b c s (5568/55) (by linarith) (by linarith)
    (by linarith) (by linarith) (by norm_num) hv
  linarith only [g,hv]

end Hundred
end

/-! ## 精确求和与结论 -/
noncomputable section
open Set MeasureTheory Metric Real
open scoped ENNReal BigOperators
namespace Hundred
set_option maxHeartbeats 1600000

lemma cubes (n : ℕ) :
    (∑ j ∈ Finset.range n, (j:ℝ)^3) = ((n:ℝ)*(n-1)/2)^2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ,ih, Nat.cast_succ]; ring

lemma ramp (n : ℕ) (hn : n ≤ 84) :
    (∑ j ∈ Finset.range n, err j) = 1024/3*((n:ℝ)*84-n*(n-1)/2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : (n:ℝ) ≤ 84 := by exact_mod_cast (show n ≤ 84 by omega)
    rw [Finset.sum_range_succ,ih (by omega), err, max_eq_right (sub_nonneg.mpr h),
      Nat.cast_succ]
    ring

lemma sum_mass :
    (∑ j ∈ J, mass j) = 98203792/3*π := by
  have he : (∑ j ∈ Finset.range 101, err j) = ∑ j ∈ Finset.range 84, err j := by
    symm
    apply Finset.sum_subset (Finset.range_mono (by decide : 84 ≤ 101))
    intro j _ hj
    have h : (84:ℝ) ≤ j := by
      exact_mod_cast (show 84 ≤ j by simpa [Finset.mem_range] using hj)
    simp [err,max_eq_left (sub_nonpos.mpr h)]
  unfold mass J
  have I : Finset.Icc 32 100 = Finset.Ico (32:ℕ) 101 := by
    ext i; simp; omega
  rw [I, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      ← Finset.sum_mul, Finset.sum_Ico_eq_sub _ (by decide), Finset.sum_Ico_eq_sub _ (by decide),
      cubes, cubes, he, ramp 84 (by decide), ramp 32 (by decide)]
  norm_num
  ring

theorem lower_bound {L : P 3} {p : ℕ → P 3} (h : Packing L p) :
    (502.877:ℝ)^3 < L 0*L 1*L 2 := by
  by_contra! bad
  have e := compareBox _ _ _ 502.877 (side h 0) (side h 1) (side h 2) bad (by norm_num)
  have q := balance h
  rw [sum_mass] at q
  linarith only [q,e,Real.pi_gt_d6]

#print axioms lower_bound

end Hundred
end

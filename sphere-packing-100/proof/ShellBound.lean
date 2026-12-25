import Packing
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# 不同半径的球在长方体内的体积下界
主结论 Hundred.shell_lower_bound 仅假设 Hundred.Packing。
中间结论 Hundred.box_certificate 还保留了长宽比信息。
Lean 和 Mathlib 均为 v4.24.0。配套文档 shell-proof.md。
-/

/-! ## 两球交集的体积 -/
noncomputable section
open Set MeasureTheory Metric Real
open scoped ENNReal BigOperators
namespace Hundred
set_option maxHeartbeats 1600000

def axis (d : ℝ) : P 3 := ![d,0,0]
def sepD (p q : P 3) := dist (point q) (point p)

lemma rotate_lens (p q : P 3) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    volume.real (disk p (a^2) ∩ disk q (b^2)) =
    volume.real (disk (0 : P 3) (a^2) ∩ disk (axis (sepD p q)) (b^2)) := by
  let v := point q - point p
  let w := point (axis (sepD p q))
  have hn : ‖v‖ = ‖w‖ := by
    have hw : ‖w‖^2 = sepD p q ^ 2 := by
      have e := sq_dist (axis (sepD p q)) (0 : P 3)
      change dist w 0 ^ 2 = _ at e
      rw [dist_zero_right] at e
      simpa [sq,Fin.sum_univ_succ,axis] using e
    rw [show ‖v‖ = sepD p q from (dist_eq_norm _ _).symm]
    nlinarith [norm_nonneg w, show 0 ≤ sepD p q from dist_nonneg]
  let f := (Submodule.span ℝ {v - w})ᗮ.reflection
  have fw : f v = w := Submodule.reflection_sub hn
  let S := ball (0 : EuclideanSpace ℝ (Fin 3)) a ∩ ball w b
  have hs : MeasurableSet S := measurableSet_ball.inter measurableSet_ball
  have h := f.measurePreserving.comp ((measurePreserving_sub_right volume (point p)).comp
    (PiLp.volume_preserving_toLp (Fin 3)))
  rw [disk_eq p ha,disk_eq q hb,disk_eq _ ha,disk_eq _ hb,← preimage_inter]
  change _ = volume.real (point ⁻¹' S)
  rw [(PiLp.volume_preserving_toLp (Fin 3)).measureReal_preimage hs.nullMeasurableSet,
    ← h.measureReal_preimage hs.nullMeasurableSet]
  congr 1
  ext x
  change (dist (point x) (point p) < a ∧ dist (point x) (point q) < b) ↔
    (dist (f (point x-point p)) 0 < a ∧ dist (f (point x-point p)) w < b)
  rw [← fw, dist_zero_right, f.norm_map, ← dist_eq_norm, f.isometry.dist_eq, show v = point q - point p from rfl,
    dist_sub_right]

lemma finite_ball (p : P 3) {a : ℝ} (ha : 0 ≤ a) : volume (disk p (a^2)) ≠ ⊤ := by
  rw [disk_eq p ha,(PiLp.volume_preserving_toLp (Fin 3)).measure_preimage
    measurableSet_ball.nullMeasurableSet]
  exact measure_ball_ne_top

lemma slab_val (p : P 3) (i : Fin 3) (a b c : ℝ)
    (h : b ≤ c) (hb : p i-a ≤ b) (hc : c ≤ p i+a)
    (he : b = p i-a ∨ c = p i+a) :
    volume.real (slab p i a b c) = cap a (c-b)*π := by
  rw [measureReal_def,slab_eq p i a b c h hb hc]
  have hp : 0 ≤ cap a (c-b)*π :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) pi_pos.le
  convert ENNReal.toReal_ofReal hp using 3
  unfold cap
  rcases he with he | he <;> rw [he] <;> ring

def lens (a b d : ℝ) :=
  (a+b-d)^2*(d^2+2*d*(a+b)-3*(a-b)^2)/(12*d)

lemma lens_cap (a b d m : ℝ) (hd : 0 < d) (hm : 2*d*m = d^2+a^2-b^2) :
    cap a (a-m) + cap b (m-(d-b)) = lens a b d := by
  unfold cap lens
  rw [eq_div_iff (by positivity : 12*d ≠ 0)]
  linear_combination 3 * (2*d*m - d^2 - a^2 + b^2) * hm

lemma lens_vol (p q : P 3) (a b d : ℝ) (hd : 0 < d) (he : sepD p q = d)
    (ha : a-b ≤ d) (hb : b-a ≤ d) (ht : d ≤ a+b) :
    volume.real (disk p (a^2) ∩ disk q (b^2)) = lens a b d * π := by
  have pa : 0 ≤ a := by linarith
  have pb : 0 ≤ b := by linarith
  rw [rotate_lens p q a b pa pb, he]
  let m := (d^2+a^2-b^2)/(2*d)
  have hm : 2*d*m = d^2+a^2-b^2 := mul_div_cancel₀ _ (by positivity)
  have ma : m ≤ a := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*d)
    nlinarith [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr ha)]
  have mb : d-b ≤ m := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*d)
    nlinarith [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hb)]
  let A := slab (0 : P 3) 0 a m a
  let B := slab (axis d) 0 b (d-b) m
  have z : (0 : P 3) 0 = 0 := rfl
  have w : axis d 0 = d := rfl
  have hu : disk (0 : P 3) (a^2) ∩ disk (axis d) (b^2) = A ∪ B := by
    ext x
    have e : sq x (axis d) = sq x 0 + d^2 - 2*d*x 0 := by
      simp [sq,Fin.sum_univ_succ,axis]
      ring
    constructor
    · rintro ⟨h,k⟩
      rcases le_or_gt (x 0) m with h0|h0
      · exact Or.inr ⟨k,(coord pb k 0).1,h0⟩
      · have hx := (coord pa h 0).2
        rw [z] at hx
        exact Or.inl ⟨h,h0,by linarith⟩
    · rintro (⟨h,hx⟩|⟨h,hx⟩)
      · refine ⟨h,?_⟩
        change sq x 0 < a^2 at h
        change sq x (axis d) < b^2
        nlinarith [show m < x 0 from hx.1]
      · refine ⟨?_,h⟩
        change sq x (axis d) < b^2 at h
        change sq x 0 < a^2
        nlinarith [show x 0 ≤ m from hx.2]
  have dis : Disjoint A B := Set.disjoint_left.mpr fun _ h k => not_lt.mpr k.2.2 h.2.1
  have meas : MeasurableSet B :=
    (disk_meas _ _).inter (measurable_pi_apply 0 measurableSet_Ioc)
  have fa : volume A ≠ ⊤ := measure_ne_top_of_subset inter_subset_left (finite_ball _ pa)
  have fb : volume B ≠ ⊤ := measure_ne_top_of_subset inter_subset_left (finite_ball _ pb)
  rw [hu,measureReal_union dis meas fa fb,
    slab_val _ _ _ _ _ ma (by rw [z]; linarith) (by rw [z];linarith) (Or.inr (by rw [z];ring)),
    slab_val _ _ _ _ _ mb (by rw [w]) (by rw [w];linarith) (Or.inl rfl),
    ← add_mul,lens_cap a b d m hd hm]

end Hundred
end

/-! ## 对体积求导 -/
noncomputable section
open Set MeasureTheory Metric Real
open scoped ENNReal BigOperators
namespace Hundred
set_option maxHeartbeats 1600000

open Filter Topology
def patch (p : P 3) (S : Set (P 3)) (t : ℝ) := volume.real (disk p (t^2) ∩ S)

lemma lens_der (p q : P 3) (t b d : ℝ) (hd : 0 < d) (he : sepD p q = d)
    (ha : t-b < d) (hb : b-t < d) (ht : d < t+b) :
    HasDerivAt (patch p (disk q (b^2))) (t * (b^2-(d-t)^2)/d * π) t := by
  have h := hasDerivAt_id' t
  have g := (((((h.add_const b).sub_const d).pow 2).mul
    (((h.add_const b).const_mul (2*d) |>.const_add (d^2)).sub
      (((h.sub_const b).pow 2).const_mul 3))).div_const (12*d)).mul_const π
  have main : HasDerivAt (fun x => lens x b d * π) (t * (b^2-(d-t)^2)/d * π) t := by
    convert g using 1
    simp only [Pi.pow_apply,Pi.sub_apply]
    push_cast
    ring
  apply main.congr_of_eventuallyEq
  filter_upwards [eventually_lt_nhds (show t < d+b by linarith),
    eventually_gt_nhds (show b-d < t by linarith),
    eventually_gt_nhds (show d-b < t by linarith)] with x h1 h2 h3
  exact lens_vol p q x b d hd he (by linarith) (by linarith) (by linarith)

abbrev Wall := Fin 3 × Bool
def beyond (p : P 3) (d : ℝ) (w : Wall) : Set (P 3) :=
  if w.2 then {x | p w.1+d < x w.1} else {x | x w.1 ≤ p w.1-d}

lemma beyond_meas (p : P 3) (d : ℝ) (w : Wall) : MeasurableSet (beyond p d w) := by
  unfold beyond
  split
  · exact measurable_pi_apply _ measurableSet_Ioi
  · exact measurable_pi_apply _ measurableSet_Iic

lemma beyond_vol (p : P 3) (d t : ℝ) (w : Wall) (hd : 0 ≤ d) (ht : d ≤ t) :
    patch p (beyond p d w) t = cap t (t-d)*π := by
  have pos : 0 ≤ t := hd.trans ht
  unfold patch beyond
  split
  · have e : disk p (t^2) ∩ {x | p w.1+d < x w.1} =
        slab p w.1 t (p w.1+d) (p w.1+t) := by
      ext x
      exact ⟨fun h => ⟨h.1,h.2,(coord pos h.1 w.1).2.le⟩,fun h => ⟨h.1,h.2.1⟩⟩
    rw [e,slab_val _ _ _ _ _ (by linarith) (by linarith) le_rfl (Or.inr rfl),
        show p w.1+t-(p w.1+d) = t-d by ring]
  · have e : disk p (t^2) ∩ {x | x w.1 ≤ p w.1-d} =
        slab p w.1 t (p w.1-t) (p w.1-d) := by
      ext x
      exact ⟨fun h => ⟨h.1,(coord pos h.1 w.1).1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩
    rw [e,slab_val _ _ _ _ _ (by linarith) le_rfl (by linarith) (Or.inl rfl),
        show p w.1-d-(p w.1-t) = t-d by ring]

lemma beyond_der (p : P 3) (d t : ℝ) (w : Wall) (hd : 0 ≤ d) (ht : d < t) :
    HasDerivAt (patch p (beyond p d w)) (2*t*(t-d)*π) t := by
  have h := hasDerivAt_id' t
  have g := (((h.sub_const d).pow 2).mul (h.sub ((h.sub_const d).div_const 3))).mul_const π
  have main : HasDerivAt (fun x => cap x (x-d)*π) (2*t*(t-d)*π) t := by
    convert g using 1
    simp only [Pi.pow_apply,Pi.sub_apply]
    push_cast
    ring
  apply main.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds ht] with x hx
  exact beyond_vol p d x w hd hx.le

end Hundred
end

/-! ## 球面面积预算 -/
noncomputable section
open Set MeasureTheory Metric Real
open scoped ENNReal BigOperators
namespace Hundred
set_option maxHeartbeats 1600000

open Filter Topology
lemma shell_budget {ι : Type} (u : Finset ι) (p : P 3) (t M : ℝ)
    (ht : 0 < t) (hm : t < M) (S : ι → Set (P 3)) (v : ι → ℝ)
    (ms : ∀ i ∈ u, MeasurableSet (S i))
    (ds : (↑u : Set ι).PairwiseDisjoint (fun i => disk p (M^2) ∩ S i))
    (hd : ∀ i ∈ u, HasDerivAt (patch p (S i)) (v i) t) :
    ∑ i ∈ u, v i ≤ 4*t^2*π := by
  let U := ⋃ i ∈ u, S i
  let F := fun x : ℝ => volume.real (disk p ((max 0 x)^2) \ U)
  have mF : Monotone F := by
    intro x y h
    apply measureReal_mono _ (measure_ne_top_of_subset diff_subset (finite_ball p (le_max_left 0 y)))
    exact fun z hz => ⟨lt_of_lt_of_le hz.1
      (pow_le_pow_left₀ (le_max_left 0 x) (max_le_max le_rfl h) 2),hz.2⟩
  have der : HasDerivAt (fun x : ℝ => x^3*(π*4/3)) (4*t^2*π) t := by
    convert ((hasDerivAt_id' t).pow 3).mul_const (π*4/3) using 1
    push_cast
    ring
  have gd := der.sub (HasDerivAt.fun_sum (A := fun i => patch p (S i)) hd)
  have eq : F =ᶠ[𝓝 t] (fun x : ℝ => x^3*(π*4/3)) - (fun x => ∑ i ∈ u, patch p (S i) x) := by
    filter_upwards [eventually_gt_nhds ht,eventually_lt_nhds hm] with x hx hy
    have sub : disk p (x^2) ⊆ disk p (M^2) :=
      fun _ hz => lt_trans hz (by nlinarith : x^2 < M^2)
    have dis : (↑u : Set ι).PairwiseDisjoint (fun i => disk p (x^2) ∩ S i) :=
      fun i hi j hj ne => (ds hi hj ne).mono (inter_subset_inter sub Subset.rfl)
        (inter_subset_inter sub Subset.rfl)
    have meas : ∀ i ∈ u, MeasurableSet (disk p (x^2) ∩ S i) :=
      fun i hi => (disk_meas _ _).inter (ms i hi)
    have fin := finite_ball p hx.le
    have e : disk p (x^2) \ U = disk p (x^2) \ (disk p (x^2) ∩ U) := by
      ext z
      simp only [mem_diff,mem_inter_iff]
      tauto
    have mu : MeasurableSet U := MeasurableSet.biUnion u.countable_toSet ms
    simp only [F,max_eq_right hx.le,e,Pi.sub_apply]
    rw [measureReal_diff inter_subset_left ((disk_meas _ _).inter mu) fin,vol3 p hx.le]
    unfold U
    rw [inter_iUnion₂,measureReal_biUnion_finset dis meas
      (fun _ _ => measure_ne_top_of_subset inter_subset_left fin)]
    rfl
  exact sub_nonneg.mp ((gd.congr_of_eventuallyEq eq).nonneg_of_monotone mF)

end Hundred
end

/-! ## 辅助球面与墙面 -/
noncomputable section
open Set MeasureTheory Metric Real
open scoped ENNReal BigOperators
namespace Hundred
set_option maxHeartbeats 1600000

abbrev K := Finset.Icc (34:ℕ) 100
lemma inJ {i : ℕ} (h : i ∈ K) : i ∈ J := by
  simp only [K,J,Finset.mem_Icc] at *
  omega
lemma boundsK {i : ℕ} (h : i ∈ K) : (34:ℝ) ≤ i ∧ (i:ℝ) ≤ 100 := by
  exact_mod_cast Finset.mem_Icc.mp h
def T (r : ℝ) := r + 90*r/(r+51)
def C (r : ℝ) := 9*(r+51)^2/(10*r)
def W (r : ℝ) := 18/5*(r+51)^2+324*(r+51)
lemma wt (r : ℝ) (hr : 34 ≤ r) : 4*T r*C r = W r := by
  have : 0 < r := by linarith
  unfold T C W
  field_simp
  ring
lemma tmin (r : ℝ) (hr : 34 ≤ r) (hu : r ≤ 100) : r+15 ≤ 29/40*T r := by
  unfold T
  rw [mul_add,← mul_div_assoc,← sub_le_iff_le_add',le_div_iff₀ (by linarith : 0 < r+51)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hu)]
def wallDist (L x : P 3) (w : Wall) := if w.2 then L w.1-x w.1 else x w.1
def closeWalls (L x : P 3) (r : ℝ) : Finset Wall :=
  Finset.univ.filter fun w => wallDist L x w ≤ r+15
lemma wall_sq (p x : P 3) (d : ℝ) (w : Wall) (hx : x ∈ beyond p d w) (hd : 0 ≤ d) :
    d^2 ≤ (x w.1-p w.1)^2 := by
  rw [sq_le_sq,abs_of_nonneg hd,le_abs]
  unfold beyond at hx
  split at hx <;> simp only [mem_setOf_eq] at hx <;> first | left;linarith | right;linarith

lemma walls_disjoint (p : P 3) (t : ℝ) (ht : 0 < t) (u v : Wall) (ne : u ≠ v) :
    Disjoint (disk p ((101/100*t)^2) ∩ beyond p (29/40*t) u)
      (disk p ((101/100*t)^2) ∩ beyond p (29/40*t) v) := by
  apply disjoint_left.mpr
  rintro x ⟨hx,hu⟩ ⟨_,hv⟩
  by_cases he : u.1 = v.1
  · have diff : u.2 ≠ v.2 := fun e => ne (Prod.ext he e)
    unfold beyond at hu hv
    rw [he] at hu
    cases eu : u.2 <;> cases ev : v.2 <;> simp [eu,ev] at hu hv diff <;> linarith
  have h1 := wall_sq p x _ u hu (by positivity)
  have h2 := wall_sq p x _ v hv (by positivity)
  have hl := Finset.sum_le_sum_of_subset_of_nonneg
    (f:=fun i => (x i-p i)^2) (Finset.subset_univ ({u.1,v.1} : Finset (Fin 3)))
    (fun _ _ _ => sq_nonneg _)
  rw [Finset.sum_pair he] at hl
  change sq x p < _ at hx
  unfold sq at hx
  nlinarith [sq_pos_of_pos ht]

lemma wall_body {L : P 3} {p : ℕ → P 3} (h : Packing L p)
    (j k : ℕ) (hj : j ∈ K) (hk : k ∈ K) (w : Wall) (hw : w ∈ closeWalls L (p j) j) :
    Disjoint (body p k) (beyond (p j) (29/40*T j) w) := by
  have g := (Finset.mem_filter.mp hw).2
  have x := h.inside k (memJ (inJ hk)) w.1
  have y := tmin j (boundsK hj).1 (boundsK hj).2
  apply disjoint_left.mpr
  intro z hz hw'
  have a := coord (Nat.cast_nonneg k) hz w.1
  unfold wallDist at g
  unfold beyond at hw'
  cases e : w.2 <;> simp [e] at g hw' <;> linarith

end Hundred
end

/-! ## 邻球与墙面联合计数 -/
noncomputable section
open Set MeasureTheory Metric Real
open scoped ENNReal BigOperators
namespace Hundred
set_option maxHeartbeats 1600000

def raw (r s d : ℝ) := s^2-(d-T r)^2
def Q (r s d : ℝ) := C r * max 0 (raw r s d) / d * π
def credit (r : ℝ) := (11/80)*W r*π
lemma positiveC (r : ℝ) (hr : 34 ≤ r) : 0 < C r := by
  have : 0 < r := by linarith
  unfold C
  positivity
lemma distK {L : P 3} {p : ℕ → P 3} (h : Packing L p)
    (j k : ℕ) (hj : j ∈ K) (hk : k ∈ K) (ne : j ≠ k) :
    (j:ℝ)+k ≤ sepD (p j) (p k) := by
  have g := h.sep k (memJ (inJ hk)) j (memJ (inJ hj)) ne.symm
  rw [← sq_dist, sq_le_sq,abs_of_nonneg (by positivity : (0:ℝ) ≤ k+(j:ℝ)),
    abs_of_nonneg dist_nonneg,add_comm] at g
  exact g

lemma shell_cost {L : P 3} {p : ℕ → P 3} (h : Packing L p)
    (j : ℕ) (hj : j ∈ K) :
    (∑ k ∈ K, Q j k (sepD (p j) (p k))) +
      (∑ _w ∈ closeWalls L (p j) j, credit j) ≤ W j*π := by
  let t := T j
  have r := (boundsK hj).1
  have tr : (j:ℝ) < t := by
    have jp : (0:ℝ) < j := by linarith
    exact lt_add_of_pos_right _ (by positivity : 0 < 90*(j:ℝ)/(j+51))
  have pt : 0 < t := by linarith
  let d := fun k => sepD (p j) (p k)
  let N := K.filter (fun k : ℕ => 0 < raw j k (d k))
  let F := closeWalls L (p j) j
  let S : ℕ ⊕ Wall → Set (P 3) := Sum.elim (body p) (beyond (p j) (29/40*t))
  let v : ℕ ⊕ Wall → ℝ := Sum.elim (fun k => t*raw j k (d k)/d k*π)
    (fun _ => 2*t*(t-29/40*t)*π)
  have ms : ∀ i ∈ N.disjSum F, MeasurableSet (S i) := by
    rintro (k|w) _
    · exact disk_meas _ _
    · exact beyond_meas _ _ _
  have nk : ∀ {k}, k ∈ N → k ∈ K := fun hk => (Finset.mem_filter.mp hk).1
  have ds : (↑(N.disjSum F) : Set (ℕ ⊕ Wall)).PairwiseDisjoint
      (fun i => disk (p j) ((101/100*t)^2) ∩ S i) := by
    rintro (k|u) hk (l|w) hl ne
    · exact (apart h k l (inJ (nk (Finset.inl_mem_disjSum.mp hk)))
        (inJ (nk (Finset.inl_mem_disjSum.mp hl))) (fun e => ne (congrArg Sum.inl e))).mono
          inter_subset_right inter_subset_right
    · exact (wall_body h j k hj (nk (Finset.inl_mem_disjSum.mp hk)) w
        (Finset.inr_mem_disjSum.mp hl)).mono inter_subset_right inter_subset_right
    · exact (wall_body h j l hj (nk (Finset.inl_mem_disjSum.mp hl)) u
        (Finset.inr_mem_disjSum.mp hk)).symm.mono inter_subset_right inter_subset_right
    · exact walls_disjoint (p j) t pt u w (fun e => ne (congrArg Sum.inr e))
  have hd : ∀ i ∈ N.disjSum F, HasDerivAt (patch (p j) (S i)) (v i) t := by
    rintro (k|w) hk
    · obtain ⟨a,b⟩ := Finset.mem_filter.mp (Finset.inl_mem_disjSum.mp hk)
      change 0 < (k:ℝ)^2-(d k-t)^2 at b
      have ne : j ≠ k := by
        rintro rfl
        have e : d j = 0 := dist_self _
        rw [e] at b
        nlinarith
      have g : (j:ℝ)+k ≤ d k := distK h j k hj a ne
      have z := (boundsK a).1
      apply lens_der (p j) (p k) t k (d k) (by linarith) rfl
      · nlinarith
      · linarith
      · nlinarith
    · exact beyond_der (p j) (29/40*t) t w (by positivity : 0 ≤ 29/40*t) (by linarith)
  have b := shell_budget _ _ _ _ pt (by linarith : t < 101/100*t) S v ms ds hd
  rw [Finset.sum_disjSum] at b
  have cp := positiveC j r
  have z := mul_le_mul_of_nonneg_left b (div_nonneg cp.le pt.le)
  rw [mul_add,Finset.mul_sum,Finset.mul_sum] at z
  have e : (∑ k ∈ N, Q j k (d k)) = ∑ k ∈ K, Q j k (d k) := by
    apply Finset.sum_filter_of_ne
    intro k _ hn
    by_contra! bad
    simp [Q,max_eq_left bad] at hn
  change (∑ k ∈ K, Q j k (d k)) + _ ≤ _
  rw [← e]
  have tw : 4*t*C j = W j := wt j r
  refine le_trans ?_ (z.trans ?_)
  · apply add_le_add
    · apply Finset.sum_le_sum
      intro k hk
      change Q j k (d k) ≤ C j/t*(t*raw j k (d k)/d k*π)
      rw [Q,max_eq_right (Finset.mem_filter.mp hk).2.le,← mul_assoc,← mul_div_assoc,
        ← mul_assoc,div_mul_cancel₀ _ pt.ne']
    · apply Finset.sum_le_sum
      intro w _
      change credit j ≤ C j/t*(2*t*(t-29/40*t)*π)
      rw [credit,← tw]
      field_simp
      exact le_of_eq (by ring)
  · rw [← tw]
    field_simp
    exact le_of_eq (by ring)

end Hundred
end

/-! ## 每对球的交体积上界 -/
noncomputable section
open Set MeasureTheory Metric Real
open scoped ENNReal BigOperators
namespace Hundred
set_option maxHeartbeats 1600000

lemma raw_loss (r s g : ℝ) (hr : 34 ≤ r) (hu : r ≤ 100) (hs : 34 ≤ s)
    (hg : 0 ≤ g) (hg' : g ≤ 18) :
    162*(r+51)*s - 7290*r - 412*g*(s-27) ≤ C r * max 0 (raw r s (r+s+g)) := by
  have pr : 0 < r := by linarith
  have pc := positiveC r hr
  have c : C r ≤ 206 := by
    rw [C,div_le_iff₀ (by positivity : 0 < 10*r)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hu)]
  have a : r+36 ≤ T r := by
    unfold T
    rw [add_le_add_iff_left,le_div_iff₀ (by positivity : 0 < r+51)]
    linarith
  have x : C r*raw r s (r+s) = 162*(r+51)*s - 7290*r := by
    unfold raw C T
    field_simp
    ring
  have b : 2*(r+s-T r)+g ≤ 2*(s-27) := by linarith
  have l := mul_le_mul_of_nonneg_left b (mul_nonneg pc.le hg)
  have u := mul_le_mul_of_nonneg_right c (show 0 ≤ g*(s-27) from
    mul_nonneg hg (by linarith))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right _ _) pc.le)
  unfold raw at x ⊢
  linarith only [x,l,u]

lemma lens_line (r s g : ℝ) (hr : 34 ≤ r) (hs : 34 ≤ s)
    (hg : 0 ≤ g) (hg' : g ≤ 18) :
    lens (r+9) (s+9) (r+s+g) * (r+s+g) ≤
      (18-g)*(18*r*s+54*(r+s)) := by
  have h : 36*(r+s)+648 ≤ 12*r*s := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hs)]
  have h1 : 0 ≤ (4*(r+s)+18)*g := mul_nonneg (by linarith) hg
  have h2 : 0 ≤ g*(18-g) := mul_nonneg hg (by linarith)
  have h3 := mul_nonneg h2 (show 0 ≤ 12*r*s-36*(r+s)-648+(4*(r+s)+18)*g+g^2
    by linarith [sq_nonneg g])
  unfold lens
  rw [← div_div, div_mul_cancel₀ _ (by linarith : r+s+g ≠ 0)]
  linarith only [h3]

lemma pair_pay (r s g : ℝ) (hr : 34 ≤ r) (hu : r ≤ 100) (hs : 34 ≤ s) (hv : s ≤ 100)
    (hg : 0 ≤ g) (hg' : g ≤ 18) :
    lens (r+9) (s+9) (r+s+g)*π ≤ Q r s (r+s+g) + Q s r (r+s+g) := by
  have dp : 0 < r+s+g := by linarith
  have a := raw_loss r s g hr hu hs hg hg'
  have b := raw_loss s r g hs hv hr hg hg'
  rw [show s+r+g = r+s+g by ring] at b
  have c : 412*(r+s-54) ≤ 18*r*s+54*(r+s) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hs)]
  unfold Q
  rw [← add_mul,← add_div]
  apply mul_le_mul_of_nonneg_right _ pi_pos.le
  rw [le_div_iff₀ dp]
  linarith only [lens_line r s g hr hs hg hg',a,b,mul_le_mul_of_nonneg_left c hg]

def grown (p : ℕ → P 3) (j : ℕ) := disk (p j) (((j:ℝ)+9)^2)
def debit (p : ℕ → P 3) (j k : ℕ) := Q j k (sepD (p j) (p k))
lemma debit_pos (p : ℕ → P 3) (j k : ℕ) (hj : j ∈ K) : 0 ≤ debit p j k := by
  have c := positiveC j (boundsK hj).1
  unfold debit Q sepD
  exact mul_nonneg (div_nonneg (mul_nonneg c.le (le_max_left _ _)) dist_nonneg) pi_pos.le

lemma pair_bound {L : P 3} {p : ℕ → P 3} (h : Packing L p) (j k : ℕ)
    (hj : j ∈ K) (hk : k ∈ K) (ne : j ≠ k) :
    volume.real (grown p j ∩ grown p k) ≤ debit p j k + debit p k j := by
  have a := distK h j k hj hk ne
  obtain ⟨r,u⟩ := boundsK hj
  obtain ⟨s,v⟩ := boundsK hk
  let g := sepD (p j) (p k) - (j+k:ℝ)
  have e : sepD (p j) (p k) = (j:ℝ)+k+g := by unfold g;ring
  by_cases b : g ≤ 18
  · unfold grown debit
    rw [show sepD (p k) (p j) = sepD (p j) (p k) from dist_comm _ _,e,
      lens_vol _ _ _ _ _ (by linarith) e (by linarith) (by linarith) (by linarith)]
    exact pair_pay _ _ _ r u s v (sub_nonneg.mpr a) b
  · have far : (k:ℝ)+9+(j+9) ≤ dist (point (p k)) (point (p j)) := by
      change _ ≤ sepD (p j) (p k)
      linarith
    have dis : Disjoint (grown p j) (grown p k) := by
      unfold grown
      rw [disk_eq _ (by positivity : 0 ≤ (j:ℝ)+9),disk_eq _ (by positivity : 0 ≤ (k:ℝ)+9)]
      exact disjoint_left.mpr fun _ hx hy => disjoint_left.mp (ball_disjoint_ball far) hy hx
    rw [disjoint_iff_inter_eq_empty.mp dis,measureReal_empty]
    exact add_nonneg (debit_pos _ _ _ hj) (debit_pos _ _ _ hk)

end Hundred
end

/-! ## 多重交集的保守计数 -/
noncomputable section
open Set MeasureTheory Metric Real
open scoped ENNReal BigOperators
namespace Hundred
set_option maxHeartbeats 1600000

def centerBox (L : P 3) : Set (P 3) := Icc (fun _ => 20) (fun i => L i-20)
def piece (L : P 3) (p : ℕ → P 3) (j : ℕ) := grown p j ∩ centerBox L
lemma finite_center (L : P 3) : volume (centerBox L) ≠ ⊤ := isCompact_Icc.measure_lt_top.ne

lemma bonf {L : P 3} {p : ℕ → P 3} (h : Packing L p) (u : Finset ℕ) (hs : u ⊆ K) :
    (∑ j ∈ u, volume.real (piece L p j)) ≤ volume.real (⋃ j ∈ u, piece L p j) +
      ∑ j ∈ u, ∑ k ∈ u, debit p j k := by
  induction u using Finset.induction_on with
  | empty => simp
  | @insert i u hi ih =>
    have a := hs (Finset.mem_insert_self i u)
    have b : u ⊆ K := Finset.Subset.trans (Finset.subset_insert i u) hs
    specialize ih b
    let A := piece L p i
    let B := ⋃ j ∈ u, piece L p j
    have fa : volume A ≠ ⊤ := measure_ne_top_of_subset inter_subset_right (finite_center L)
    have fb : volume B ≠ ⊤ := measure_ne_top_of_subset
      (iUnion₂_subset fun _ _ => inter_subset_right) (finite_center L)
    have mb : MeasurableSet B := MeasurableSet.biUnion u.countable_toSet
      (fun _ _ => (disk_meas _ _).inter measurableSet_Icc)
    have gain := measureReal_union_add_inter mb fa fb
    have overlap : volume.real (A ∩ B) ≤ (∑ j ∈ u, debit p i j) + ∑ j ∈ u, debit p j i := by
      unfold B
      rw [inter_iUnion₂,← Finset.sum_add_distrib]
      refine (measureReal_biUnion_finset_le u _).trans (Finset.sum_le_sum ?_)
      intro j hj
      have sub : A ∩ piece L p j ⊆ grown p i ∩ grown p j :=
        inter_subset_inter inter_subset_left inter_subset_left
      have fin : volume (grown p i ∩ grown p j) ≠ ⊤ :=
        measure_ne_top_of_subset inter_subset_left (finite_ball _ (by positivity : 0 ≤ (i:ℝ)+9))
      exact (measureReal_mono sub fin).trans (pair_bound h i j a (b hj) (by rintro rfl;contradiction))
    have union_eq : (⋃ j ∈ insert i u, piece L p j) = A ∪ B := by simp [A,B]
    rw [union_eq,Finset.sum_insert hi,Finset.sum_insert hi,Finset.sum_insert hi]
    simp_rw [Finset.sum_insert hi]
    rw [Finset.sum_add_distrib]
    change volume.real A + _ ≤ _
    change _ ≤ volume.real B + _ at ih
    linarith only [gain,overlap,ih,debit_pos p i i a]

lemma center_total {L : P 3} {p : ℕ → P 3} (h : Packing L p) :
    (∑ j ∈ K, volume.real (piece L p j)) ≤ (∏ i, (L i-40)) +
      ∑ j ∈ K, ∑ k ∈ K, debit p j k := by
  refine (bonf h K Subset.rfl).trans (add_le_add_right ?_ _)
  have sub : (⋃ j ∈ K, piece L p j) ⊆ centerBox L :=
    iUnion₂_subset fun _ _ => inter_subset_right
  refine (measureReal_mono sub (finite_center L)).trans ?_
  have hl : (fun _ : Fin 3 => (20:ℝ)) ≤ (fun i => L i-20) :=
    fun i => by change 20 ≤ L i-20; linarith [side h i]
  rw [measureReal_def, centerBox, Real.volume_Icc_pi_toReal hl]
  exact le_of_eq (Finset.prod_congr rfl (fun _ _ => by ring))

end Hundred
end

/-! ## 球冠损失与截面面积 -/
noncomputable section
open Set MeasureTheory Metric Real
open scoped ENNReal BigOperators
namespace Hundred
set_option maxHeartbeats 1600000

def gapCost (r u : ℝ) := cap (r+9) u - 8*(33+u)*(2*r-33-u)
def toll (r : ℝ) := gapCost r 29 - 11/80*W r
def E (r : ℝ) := max 0 (toll r)

lemma toll_dec {a b : ℝ} (ha : 34 ≤ a) (h : a ≤ b) : toll b ≤ toll a := by
  unfold toll gapCost cap W
  nlinarith
lemma E_dec {a b : ℝ} (ha : 34 ≤ a) (h : a ≤ b) : E b ≤ E a :=
  max_le_max le_rfl (toll_dec ha h)

lemma chord (r u a b m : ℝ) (hr : 34 ≤ r) (ha : a ≤ u) (hb : u ≤ b)
    (h : a < b) (ht : b ≤ 29) (x : gapCost r a ≤ m) (y : gapCost r b ≤ m) :
    gapCost r u ≤ m := by
  have g := mul_nonneg (mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb))
    (show 0 ≤ (b-a)*(r+17-(a+b+u)/3) from mul_nonneg (by linarith) (by linarith))
  apply le_of_mul_le_mul_left _ (sub_pos.mpr h)
  have v := mul_le_mul_of_nonneg_left x (sub_nonneg.mpr hb)
  have w := mul_le_mul_of_nonneg_left y (sub_nonneg.mpr ha)
  unfold gapCost cap at v w ⊢
  linarith only [v,w,g]

lemma wall_price (r d : ℝ) (hr : 34 ≤ r) (hd : r ≤ d) :
    cap (r+9) (max 0 (29+r-d)) ≤ 8*max 0 (r^2-(62-d)^2) +
      (if d ≤ r+15 then 11/80*W r else 0) +
      (if d ≤ min 98 (r+15) then E r else 0) := by
  have ep : 0 ≤ E r := le_max_left _ _
  have wp : 0 ≤ 11/80*W r := by
    have : 0 < r := by linarith
    unfold W
    positivity
  have u0 : gapCost r 0 ≤ 0 := by unfold gapCost cap;linarith
  have u14 : gapCost r 14 ≤ 0 := by unfold gapCost cap;linarith
  by_cases neg : 29+r-d ≤ 0
  · rw [max_eq_left neg,cap]
    split <;> split <;> linarith [le_max_left (0:ℝ) (r^2-(62-d)^2)]
  rw [max_eq_right (le_of_not_ge neg)]
  let u := 29+r-d
  have red (m : ℝ) (a : gapCost r u ≤ m) :
      cap (r+9) u ≤ 8*max 0 (r^2-(62-d)^2)+m := by
    unfold gapCost u at a
    unfold u
    linarith only [a,le_max_right (0:ℝ) (r^2-(62-d)^2)]
  by_cases far : d ≤ r+15
  · rw [if_pos far]
    have a := chord r u 14 29 (11/80*W r+E r) hr (by unfold u;linarith)
      (by unfold u;linarith) (by norm_num) le_rfl (by linarith) (by
        have g : toll r ≤ E r := le_max_right _ _
        unfold toll at g
        linarith)
    split
    · rw [add_assoc]
      exact red _ a
    next n =>
      rw [add_zero]
      by_cases big : 92 ≤ r
      · have ez : E r = 0 := max_eq_left ((toll_dec (by norm_num : (34:ℝ) ≤ 92) big).trans
          (by norm_num [toll,gapCost,cap,W]))
        rw [ez,add_zero] at a
        exact red _ a
      have v : 98 < d := lt_of_not_ge (fun k => n (le_min k far))
      have r0 : 83 < r := by linarith
      exact red _ (chord r u 14 25 _ hr (by unfold u;linarith) (by unfold u;linarith)
        (by norm_num) (by norm_num) (by linarith) (by unfold gapCost cap W;nlinarith))
  · rw [if_neg far,if_neg (show ¬ d ≤ min 98 (r+15) from fun h => far (le_min_iff.mp h).2),
      add_zero,add_zero]
    simpa only [add_zero] using red _ (chord r u 0 14 0 hr (by unfold u;linarith)
      (by unfold u;linarith) (by norm_num) (by norm_num) u0 u14)

end Hundred
end

/-! ## 核心箱与六面覆盖 -/
noncomputable section
open Set MeasureTheory Metric Real
open scoped ENNReal BigOperators
namespace Hundred
set_option maxHeartbeats 1600000

def shadow (L x : P 3) (r : ℝ) (w : Wall) :=
  disk x ((r+9)^2) ∩ beyond x (wallDist L x w - 20) w
def sect (L x : P 3) (r : ℝ) (w : Wall) :=
  cut x w.1 r (if w.2 then L w.1 - 62 else 62)
def extra (r d : ℝ) := if d ≤ min 98 (r+15) then E r*π else 0

lemma wall_vol (L x : P 3) (r : ℝ) (w : Wall) (hr : 34 ≤ r) (hd : r ≤ wallDist L x w) :
    volume.real (shadow L x r w) ≤ 8*volume.real (sect L x r w) +
      (if wallDist L x w ≤ r+15 then credit r else 0) + extra r (wallDist L x w) := by
  let d := wallDist L x w
  have g : volume.real (shadow L x r w) = cap (r+9) (max 0 (29+r-d))*π := by
    by_cases z : d-20 ≤ r+9
    · rw [max_eq_right (by linarith : 0 ≤ 29+r-d),show 29+r-d = r+9-(d-20) by ring]
      exact beyond_vol x (d-20) (r+9) w (by unfold d;linarith) z
    · have emp : shadow L x r w = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        rintro y ⟨hy,hz⟩
        have hh := coord (by linarith : 0 ≤ r+9) hy w.1
        change y ∈ beyond x (d-20) w at hz
        unfold beyond at hz
        split at hz <;> simp only [mem_setOf_eq] at hz <;> linarith
      rw [emp,measureReal_empty,max_eq_left (by linarith : 29+r-d ≤ 0)]
      simp [cap]
  have q : volume.real (sect L x r w) = max 0 (r^2-(62-d)^2)*π := by
    rw [sect,cut_value]
    unfold d wallDist
    cases e : w.2 <;> simp only [Bool.false_eq_true,↓reduceIte]
    · rw [show L w.1 - 62 - x w.1 = -(62 - (L w.1 - x w.1)) by ring,neg_sq]
  rw [g,q]
  have a := mul_le_mul_of_nonneg_right (wall_price r d hr hd) pi_pos.le
  simp only [add_mul, mul_assoc,ite_mul,zero_mul] at a
  simpa only [extra,credit,d,mul_assoc] using a

lemma outer_cover (L : P 3) (p : ℕ → P 3) (j : ℕ) :
    grown p j ⊆ piece L p j ∪ ⋃ w, shadow L (p j) j w := by
  intro y hy
  by_cases b : y ∈ centerBox L
  · exact Or.inl ⟨hy,b⟩
  right
  by_contra bad
  apply b
  constructor
  · intro i
    change 20 ≤ y i
    by_contra! z
    apply bad
    refine mem_iUnion.mpr ⟨(i,false),hy,?_⟩
    simp [beyond,wallDist]
    linarith
  · intro i
    change y i ≤ L i - 20
    by_contra! z
    apply bad
    refine mem_iUnion.mpr ⟨(i,true),hy,?_⟩
    simp [beyond,wallDist]
    linarith

lemma outer_vol (L : P 3) (p : ℕ → P 3) (j : ℕ) :
    ((j:ℝ)+9)^3*(π*4/3) ≤ volume.real (piece L p j) +
      ∑ w, volume.real (shadow L (p j) j w) := by
  have sub : piece L p j ∪ (⋃ w, shadow L (p j) j w) ⊆ grown p j :=
    union_subset inter_subset_left (iUnion_subset fun _ => inter_subset_left)
  have fin : volume (grown p j) ≠ ⊤ := finite_ball _ (by positivity : 0 ≤ (j:ℝ)+9)
  rw [← vol3 (p j) (by positivity : 0 ≤ (j:ℝ)+9)]
  exact (measureReal_mono (outer_cover L p j) (measure_ne_top_of_subset sub fin)).trans
    ((measureReal_union_le _ _).trans (add_le_add_left (measureReal_iUnion_fintype_le _) _))

end Hundred
end

/-! ## 八角及单球估计 -/
noncomputable section
open Set MeasureTheory Metric Real
open scoped ENNReal BigOperators
namespace Hundred
set_option maxHeartbeats 1600000

open scoped Classical
def allowance (r : ℝ) := max 0 (E r-E 41)
def eighth (L : P 3) (p : ℕ → P 3) (j : ℕ) :=
  if j ∈ corners L p then E 41 * π else 0

lemma eighth_sum {L : P 3} {p : ℕ → P 3} (h : Packing L p) :
    (∑ j ∈ K, eighth L p j) ≤ 8*(E 41*π) := by
  unfold eighth
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg (le_max_left _ _) pi_pos.le)
  have s : K.filter (fun j => j ∈ corners L p) ⊆ corners L p :=
    fun _ hj => (Finset.mem_filter.mp hj).2
  exact_mod_cast (Finset.card_le_card s).trans (corner_card h)

lemma extra_sum {L : P 3} {p : ℕ → P 3} (h : Packing L p) (j : ℕ) (hj : j ∈ K) :
    (∑ w : Wall, extra j (wallDist L (p j) w)) ≤
      (2*E j+allowance j)*π + eighth L p j := by
  let m := min 98 ((j:ℝ)+15)
  let f := fun i : Fin 3 => extra j (L i-p j i) + extra j (p j i)
  have e : (∑ w : Wall, extra j (wallDist L (p j) w)) = ∑ i, f i := by
    rw [Fintype.sum_prod_type]
    simp [f,wallDist]
  rw [e,Fin.sum_univ_three]
  have ep : 0 ≤ E j*π := mul_nonneg (le_max_left _ _) pi_pos.le
  have ap : 0 ≤ allowance j*π := mul_nonneg (le_max_left _ _) pi_pos.le
  have bp : 0 ≤ eighth L p j := by
    unfold eighth
    split
    · exact mul_nonneg (le_max_left _ _) pi_pos.le
    · exact le_rfl
  have le (i : Fin 3) : f i ≤ E j*π := by
    have g := side h i
    have t : min 98 ((j:ℝ)+15) ≤ 98 := min_le_left _ _
    unfold f extra
    split <;> split <;> linarith
  have a := le 0
  have b := le 1
  have c := le 2
  by_cases allnear : ∀ i, p j i ≤ m ∨ L i - p j i ≤ m
  · have mem : j ∈ corners L p := by
      refine Finset.mem_filter.mpr ⟨inJ hj, ?_⟩
      refine ⟨fun i => decide (L i - p j i ≤ m),?_⟩
      intro i
      by_cases hh : L i - p j i ≤ m
      · simp only [along,decide_eq_true_eq,if_pos hh]
        exact hh
      · simp only [along,decide_eq_true_eq,if_neg hh]
        exact (allnear i).resolve_right hh
    rw [eighth,if_pos mem]
    have g : E j-E 41 ≤ allowance j := le_max_right _ _
    linarith only [a,b,c,mul_le_mul_of_nonneg_right g pi_pos.le]
  obtain ⟨i,hi⟩ := not_forall.mp allnear
  have z : f i = 0 := by
    unfold f extra
    rw [if_neg (not_or.mp hi).2,if_neg (not_or.mp hi).1,add_zero]
  fin_cases i
  · change f 0 = 0 at z
    linarith
  · change f 1 = 0 at z
    linarith
  · change f 2 = 0 at z
    linarith

def net (r : ℝ) := (r+9)^3*(4/3) - W r - (2*E r+allowance r)

lemma local_account {L : P 3} {p : ℕ → P 3} (h : Packing L p) (j : ℕ) (hj : j ∈ K) :
    net j*π + (∑ k ∈ K, debit p j k) ≤ volume.real (piece L p j) +
      8*(∑ w : Wall, volume.real (sect L (p j) j w)) + eighth L p j := by
  have g := outer_vol L p j
  have c := shell_cost h j hj
  change (∑ k ∈ K, debit p j k) + _ ≤ _ at c
  have u := extra_sum h j hj
  have b := Finset.sum_le_sum (s:=Finset.univ) (fun w _ =>
    wall_vol L (p j) j w (boundsK hj).1 (by
      have a := h.inside j (memJ (inJ hj)) w.1
      unfold wallDist
      split <;> linarith))
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_filter] at b
  unfold closeWalls at c
  unfold net
  linarith only [b,c,u,g]

end Hundred
end

/-! ## 全部球的总和 -/
noncomputable section
open Set MeasureTheory Metric Real
open scoped ENNReal BigOperators
namespace Hundred
set_option maxHeartbeats 1600000

lemma area_total {L : P 3} {p : ℕ → P 3} (h : Packing L p) :
    (∑ j ∈ K, ∑ w : Wall, volume.real (sect L (p j) j w)) ≤
      2*(L 0*L 1+L 1*L 2+L 2*L 0) := by
  rw [Finset.sum_comm]
  have a : ∀ w : Wall, (∑ j ∈ K, volume.real (sect L (p j) j w)) ≤ face L w.1 := by
    intro w
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg
      (show K ⊆ J from fun _ hj => inJ hj) (fun _ _ _ => measureReal_nonneg)) ?_
    exact section_bound h w.1 _
  refine (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => a i)).trans ?_
  rw [Fintype.sum_prod_type,← face_sum,Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ => by simp [two_mul])

lemma full_balance {L : P 3} {p : ℕ → P 3} (h : Packing L p) :
    ((∑ j ∈ K, net j)-8*E 41)*π ≤
      (L 0-40)*(L 1-40)*(L 2-40) + 16*(L 0*L 1+L 1*L 2+L 2*L 0) := by
  have a := Finset.sum_le_sum (local_account h)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
    ← Finset.sum_mul,← Finset.mul_sum] at a
  have g := center_total h
  rw [Fin.prod_univ_three] at g
  linarith only [a,g,area_total h,eighth_sum h]

end Hundred
end

/-! ## 多项式求和与最终结论 -/
noncomputable section
open Set MeasureTheory Metric Real
open scoped ENNReal BigOperators
namespace Hundred
set_option maxHeartbeats 1600000

def pA (x : ℝ) := -(4/3)*x*(x-1)*(x-2)+x^4/3+7177/600*x^3+197821/1200*x^2-35710423/400*x
def pB (x : ℝ) := -(4/3)*x*(x-1)*(x-2)+x^4/3+3539/300*x^3+25247/600*x^2-15646677/200*x
def pC (x : ℝ) := -(4/3)*x*(x-1)*(x-2)+x^4/3+172/15*x^3-3052/15*x^2-370859/15*x
lemma increment (a b : ℕ) (h : a ≤ b) (f : ℝ → ℝ)
    (he : ∀ r : ℝ, (a:ℝ) ≤ r → r+1 ≤ b → net r = f (r+1)-f r) :
    (∑ j ∈ Finset.Ico a b, net j) = f b - f a := by
  rw [← Finset.sum_Ico_sub (fun i => f i) h]
  refine Finset.sum_congr rfl ?_
  intro i hi
  obtain ⟨x,y⟩ := Finset.mem_Ico.mp hi
  push_cast
  exact he _ (by exact_mod_cast x) (by exact_mod_cast (show i+1 ≤ b by omega))

lemma e_eq (r : ℝ) (h : 34 ≤ r) (u : r ≤ 91) : E r = toll r :=
  max_eq_right ((show 0 ≤ toll 91 by norm_num [toll,gapCost,cap,W]).trans (toll_dec h u))

lemma net_sum : (∑ j ∈ K, net j)-8*E 41 = 792476767/20 := by
  have a := increment 34 41 (by decide) pA (by
    intro r hr hu
    norm_num at hr hu
    have h := E_dec hr (show r ≤ 41 by linarith)
    rw [net,allowance,max_eq_right (sub_nonneg.mpr h),e_eq r hr (by linarith),
      e_eq 41 (by norm_num) (by norm_num)]
    unfold toll gapCost cap W pA
    ring)
  have b := increment 41 92 (by decide) pB (by
    intro r hr hu
    norm_num at hr hu
    have h := E_dec (by norm_num : (34:ℝ) ≤ 41) hr
    rw [net,allowance,max_eq_left (sub_nonpos.mpr h),e_eq r (by linarith) (by linarith)]
    unfold toll gapCost cap W pB
    ring)
  have c := increment 92 101 (by decide) pC (by
    intro r hr hu
    norm_num at hr hu
    have h := E_dec (by norm_num : (34:ℝ) ≤ 41) (by linarith : 41 ≤ r)
    have ez : E r = 0 := max_eq_left ((toll_dec (by norm_num : (34:ℝ) ≤ 92) hr).trans
      (by norm_num [toll,gapCost,cap,W]))
    rw [net,allowance,max_eq_left (sub_nonpos.mpr h),ez]
    unfold W pC
    ring)
  have k : K = Finset.Ico (34:ℕ) 101 := by ext i; simp [K];omega
  rw [k,← Finset.sum_Ico_consecutive _ (by decide : 34 ≤ 41) (by decide : 41 ≤ 101),
      ← Finset.sum_Ico_consecutive _ (by decide : 41 ≤ 92) (by decide : 92 ≤ 101),
      a,b,c,e_eq 41 (by norm_num) (by norm_num)]
  norm_num [pA,pB,pC,toll,gapCost,cap,W]

theorem box_certificate {L : P 3} {p : ℕ → P 3} (h : Packing L p) :
    (792476767/20)*π ≤ (L 0-40)*(L 1-40)*(L 2-40) +
      16*(L 0*L 1+L 1*L 2+L 2*L 0) := by
  simpa only [net_sum] using full_balance h

theorem shell_lower_bound {L : P 3} {p : ℕ → P 3} (h : Packing L p) :
    (521.225876:ℝ)^3 < L 0*L 1*L 2 := by
  by_contra! hv
  have e := shifted _ _ _ _ (200/3)
    (by linarith [side h 0]) (by linarith [side h 1]) (by linarith [side h 2])
    (by norm_num) (by norm_num) hv
  linarith only [box_certificate h,hv,e,Real.pi_gt_d20]

#print axioms shell_lower_bound

end Hundred
end

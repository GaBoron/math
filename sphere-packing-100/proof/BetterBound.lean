import ShellBound

/-!
# 利用两片墙面帽的交集改进球壳估计
主定理 Hundred.better_bound。中间定理 Hundred.better_box。
-/

/-! ## 坐标交换与反射 -/
noncomputable section
open Set MeasureTheory Metric Real
open scoped ENNReal BigOperators
namespace Hundred
set_option maxHeartbeats 1600000

def ann (p : P 3) (x y : ℝ) := disk p (y^2) \ disk p (x^2)
def strip (p : P 3) (x y a b : ℝ) (u : Wall) :=
  ann p x y ∩ (beyond p a u \ beyond p b u)
def arm (p : P 3) (a : ℝ) (w : Wall) : Set (P 3) :=
  {x | a ≤ (if w.2 then x w.1-p w.1 else p w.1-x w.1)}
lemma ann_meas (p : P 3) (x y : ℝ) : MeasurableSet (ann p x y) :=
  (disk_meas _ _).diff (disk_meas _ _)
lemma strip_meas (p : P 3) (x y a b : ℝ) (u : Wall) : MeasurableSet (strip p x y a b u) :=
  (ann_meas _ _ _).inter ((beyond_meas _ _ _).diff (beyond_meas _ _ _))
lemma arm_meas (p : P 3) (a : ℝ) (u : Wall) : MeasurableSet (arm p a u) := by
  unfold arm
  cases e : u.2 <;> simp only [Bool.false_eq_true,↓reduceIte] <;>
    apply measurableSet_le measurable_const <;> fun_prop

def turning (p : P 3) (v w : Wall) (z : P 3) : P 3 :=
  fun i => p i + if i = v.1 ∧ v.2 ≠ w.2 then -(z (Equiv.swap v.1 w.1 i)-p (Equiv.swap v.1 w.1 i))
    else z (Equiv.swap v.1 w.1 i)-p (Equiv.swap v.1 w.1 i)

lemma turn_pres (p : P 3) (v w : Wall) : MeasurePreserving (turning p v w) := by
  let f : Fin 3 → ℝ → ℝ := fun i x => if i = v.1 ∧ v.2 ≠ w.2 then -x else x
  have h : ∀ i, MeasurePreserving (f i) := by
    intro i
    by_cases e : i = v.1 ∧ v.2 ≠ w.2
    · simpa [f,e] using (Measure.measurePreserving_neg (volume : Measure ℝ))
    · simpa [f,e] using (MeasurePreserving.id (volume : Measure ℝ))
  have g := (measurePreserving_add_left volume p).comp ((volume_preserving_pi h).comp
    ((volume_measurePreserving_piCongrLeft (fun _ : Fin 3 => ℝ) (Equiv.swap v.1 w.1)).comp
      (measurePreserving_sub_right volume p)))
  convert g using 1
  funext z i
  simp [turning, f, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]

lemma turn_sq (p : P 3) (v w : Wall) (z : P 3) :
    sq (turning p v w z) p = sq z p := by
  unfold sq
  rw [← Equiv.sum_comp (Equiv.swap v.1 w.1) (fun i => (z i-p i)^2)]
  apply Finset.sum_congr rfl
  intro i _
  unfold turning
  split <;> ring

lemma turns (p : P 3) (x y a b : ℝ) (u v w : Wall) (hv : u.1 ≠ v.1) (hw : u.1 ≠ w.1) :
    volume.real (strip p x y a b u ∩ arm p a w) =
    volume.real (strip p x y a b u ∩ arm p a v) := by
  symm
  rw [← (turn_pres p v w).measureReal_preimage
    ((strip_meas _ _ _ _ _ _).inter (arm_meas _ _ _)).nullMeasurableSet]
  congr 1
  ext z
  have e : turning p v w z u.1 = z u.1 := by
    simp [turning,hv,Equiv.swap_apply_of_ne_of_ne hv hw]
  have eu : ∀ c, turning p v w z ∈ beyond p c u ↔ z ∈ beyond p c u := by
    intro c
    unfold beyond
    split <;> simp [e]
  have ev : turning p v w z ∈ arm p a v ↔ z ∈ arm p a w := by
    cases he : v.2 <;> cases hf : w.2 <;> simp [arm,turning,he,hf]
  simp only [mem_inter_iff,strip,ann,mem_diff,mem_preimage,disk,mem_setOf_eq,turn_sq,eu,ev]

end Hundred
end

/-! ## 球壳窄带内的四份交集 -/
noncomputable section
open Set MeasureTheory Metric Real
open scoped ENNReal BigOperators
namespace Hundred
set_option maxHeartbeats 1600000

def transverse (u : Wall) := Finset.univ.filter fun w : Wall => u.1 ≠ w.1
lemma trans_card (u : Wall) : (transverse u).card = 4 := by
  rcases u with ⟨i,b⟩
  fin_cases i <;> cases b <;> decide
lemma arm_sq (p z : P 3) (a : ℝ) (u : Wall) (h : z ∈ arm p a u) (ha : 0 ≤ a) :
    a^2 ≤ (z u.1-p u.1)^2 := by
  rw [sq_le_sq,abs_of_nonneg ha,le_abs]
  simp only [arm,mem_setOf_eq] at h
  split at h <;> first | left;linarith | right;linarith
lemma disjoint_strip (p : P 3) (x y a b : ℝ) (u : Wall)
    (ha : 0 < a) (hy : y^2 < 3*a^2) :
    (↑(transverse u) : Set Wall).PairwiseDisjoint
      (fun w => strip p x y a b u ∩ arm p a w) := by
  intro v hv w hw ne
  have s := (Finset.mem_filter.mp hv).2
  have t := (Finset.mem_filter.mp hw).2
  apply disjoint_left.mpr
  rintro z ⟨⟨hz,h⟩,gv⟩ ⟨_,gw⟩
  by_cases e : v.1 = w.1
  · have diff : v.2 ≠ w.2 := fun f => ne (Prod.ext e f)
    simp only [arm,mem_setOf_eq,e] at gv gw
    cases ev : v.2 <;> cases ew : w.2 <;> simp [ev,ew] at gv gw diff <;> linarith
  have g := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun i => (z i-p i)^2)
    (Finset.subset_univ ({u.1,v.1,w.1} : Finset (Fin 3))) (fun _ _ _ => sq_nonneg _)
  rw [Finset.sum_insert (by simp [s,t]),Finset.sum_pair e] at g
  have r : sq z p < y^2 := hz.1
  unfold sq at r
  linarith only [r,hy,g,arm_sq _ _ _ _ gv ha.le,arm_sq _ _ _ _ gw ha.le,
    wall_sq _ _ _ _ h.1 ha.le]

lemma strip_four (p : P 3) (x y a b : ℝ) (u v : Wall)
    (hv : u.1 ≠ v.1) (ha : 0 < a) (hy : y^2 < 3*a^2) (py : 0 ≤ y) :
    4*volume.real (strip p x y a b u ∩ arm p a v) ≤ volume.real (strip p x y a b u) := by
  let B := strip p x y a b u
  have fin : volume B ≠ ⊤ := measure_ne_top_of_subset (fun _ h => h.1.1) (finite_ball p py)
  have sub : (⋃ w ∈ transverse u, B ∩ arm p a w) ⊆ B :=
    iUnion₂_subset fun _ _ => inter_subset_left
  have g := measureReal_mono sub fin
  rw [measureReal_biUnion_finset (disjoint_strip p x y a b u ha hy)
    (fun _ _ => (strip_meas _ _ _ _ _ _).inter (arm_meas _ _ _))
    (fun _ _ => measure_ne_top_of_subset inter_subset_left fin)] at g
  have eq := Finset.sum_congr (s₁:=transverse u) rfl
    (fun w hw => turns p x y a b u v w hv (Finset.mem_filter.mp hw).2)
  rw [eq,Finset.sum_const,trans_card,nsmul_eq_mul,Nat.cast_ofNat] at g
  exact g

lemma strip_overlap (p : P 3) (x y a b d e : ℝ) (u v : Wall)
    (hv : u.1 ≠ v.1) (ha : 0 < a) (hb : 0 < b) (hy : y^2 < 3*a^2) (py : 0 ≤ y)
    (h : y^2 < a^2+b^2) (hd : a ≤ d) (he : a ≤ e) :
    4*volume.real (ann p x y ∩ (beyond p d u ∩ beyond p e v)) ≤
      volume.real (strip p x y a b u) := by
  refine le_trans ?_ (strip_four p x y a b u v hv ha hy py)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have fin : volume (strip p x y a b u ∩ arm p a v) ≠ ⊤ :=
    measure_ne_top_of_subset (fun _ g => g.1.1.1) (finite_ball p py)
  apply measureReal_mono _ fin
  rintro z ⟨hz,hu,hw⟩
  refine ⟨⟨hz,?_,?_⟩,?_⟩
  · unfold beyond at hu ⊢
    cases f : u.2 <;> simp [f] at hu ⊢ <;> linarith
  · intro g
    have f := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun i => (z i-p i)^2)
      (Finset.subset_univ ({u.1,v.1} : Finset (Fin 3))) (fun _ _ _ => sq_nonneg _)
    rw [Finset.sum_pair hv] at f
    have r : sq z p < y^2 := hz.1
    unfold sq at r
    nlinarith [wall_sq _ _ _ _ g hb.le,wall_sq _ _ _ _ hw (ha.le.trans he)]
  · unfold beyond at hw
    cases f : v.2 <;> simp [arm,f] at hw ⊢ <;> linarith

end Hundred
end

/-! ## 球壳的有限可加性 -/
noncomputable section
open Set MeasureTheory Metric Real
open scoped ENNReal BigOperators
namespace Hundred
set_option maxHeartbeats 1600000

open Topology Filter

lemma pos_der {f : ℝ → ℝ} {t M v : ℝ} (ht : 0 < t) (hm : t < M)
    (hd : HasDerivAt f v t) (h : MonotoneOn f (Ioo 0 M)) : 0 ≤ v := by
  apply HasDerivWithinAt.nonneg_of_monotoneOn _ hd.hasDerivWithinAt h
  rw [accPt_principal_iff_nhdsWithin,diff_eq,nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds ht hm))]
  infer_instance

lemma ann_sub (p : P 3) (x y : ℝ) (hx : 0 ≤ x) (hy : x ≤ y) :
    disk p (x^2) ⊆ disk p (y^2) := fun _ g =>
  lt_of_lt_of_le g (pow_le_pow_left₀ hx hy 2)
lemma finite_ann (p : P 3) (x y : ℝ) (hy : 0 ≤ y) : volume (ann p x y) ≠ ⊤ :=
  measure_ne_top_of_subset diff_subset (finite_ball p hy)
lemma ann_patch (p : P 3) (x y : ℝ) (hx : 0 ≤ x) (hy : x ≤ y)
    (S : Set (P 3)) (hs : MeasurableSet S) :
    volume.real (ann p x y ∩ S) = patch p S y - patch p S x := by
  have sub := inter_subset_inter (ann_sub p x y hx hy) (Subset.rfl (s:=S))
  have f := measure_ne_top_of_subset (inter_subset_left (t:=S)) (finite_ball p (hx.trans hy))
  rw [patch,patch,← measureReal_diff sub ((disk_meas _ _).inter hs) f]
  congr 1
  ext z
  simp only [ann,mem_diff,mem_inter_iff]
  tauto

lemma ann_strip (p : P 3) (x y a b : ℝ) (u : Wall) (hx : 0 ≤ x) (hy : x ≤ y) (hb : a ≤ b) :
    volume.real (strip p x y a b u) =
    (patch p (beyond p a u) y-patch p (beyond p a u) x) -
    (patch p (beyond p b u) y-patch p (beyond p b u) x) := by
  have sub : beyond p b u ⊆ beyond p a u := by
    intro z hz
    unfold beyond at hz ⊢
    cases e : u.2 <;> simp [e] at hz ⊢ <;> linarith
  rw [strip,inter_diff_distrib_left,measureReal_diff (inter_subset_inter Subset.rfl sub)
    ((ann_meas _ _ _).inter (beyond_meas _ _ _))
    (measure_ne_top_of_subset inter_subset_left (finite_ann p x y (hx.trans hy))),
    ann_patch _ _ _ hx hy _ (beyond_meas _ _ _),ann_patch _ _ _ hx hy _ (beyond_meas _ _ _)]

lemma ann_pay (p : P 3) (x y : ℝ) (hx : 0 ≤ x) (hy : x ≤ y)
    (N : Finset ℕ) (S : ℕ → Set (P 3)) (ms : ∀ i ∈ N, MeasurableSet (S i))
    (ds : (↑N : Set ℕ).PairwiseDisjoint S) (A B : Set (P 3))
    (ma : MeasurableSet A) (mb : MeasurableSet B)
    (d : ∀ i ∈ N, Disjoint (S i) A ∧ Disjoint (S i) B) :
    ((∑ i ∈ N, patch p (S i) y) - ∑ i ∈ N, patch p (S i) x) +
      (patch p A y - patch p A x) + (patch p B y - patch p B x) ≤
      (y^3*(π*4/3)-x^3*(π*4/3)) + volume.real (ann p x y ∩ (A ∩ B)) := by
  let R := ann p x y
  let U := ⋃ i ∈ N, R ∩ S i
  have fi := finite_ann p x y (hx.trans hy)
  have sub : U ⊆ R := iUnion₂_subset (fun _ _ => inter_subset_left)
  have f := measure_ne_top_of_subset sub fi
  have md : (↑N : Set ℕ).PairwiseDisjoint (fun i => R ∩ S i) :=
    fun _ h _ k ne => (ds h k ne).mono inter_subset_right inter_subset_right
  have z : volume.real U = (∑ i ∈ N, patch p (S i) y) - ∑ i ∈ N, patch p (S i) x := by
    unfold U
    rw [measureReal_biUnion_finset md (fun i hi => (ann_meas _ _ _).inter (ms i hi))
      (fun _ _ => measure_ne_top_of_subset inter_subset_left fi), ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i hi => ann_patch _ _ _ hx hy _ (ms i hi)
  have g : Disjoint U (R ∩ (A ∪ B)) := by
    apply disjoint_left.mpr
    intro z hz h
    obtain ⟨i,hi,hz⟩ := mem_iUnion₂.mp hz
    exact h.2.elim (fun k => disjoint_left.mp (d i hi).1 hz.2 k)
      (fun k => disjoint_left.mp (d i hi).2 hz.2 k)
  have m := measureReal_mono (union_subset sub (inter_subset_left (t:=A ∪ B))) fi
  rw [measureReal_union g ((ann_meas _ _ _).inter (ma.union mb)) f
    (measure_ne_top_of_subset inter_subset_left fi),inter_union_distrib_left] at m
  have n := measureReal_union_add_inter ((ann_meas p x y).inter mb)
    (measure_ne_top_of_subset (inter_subset_left (t:=A)) fi)
    (measure_ne_top_of_subset inter_subset_left fi)
  rw [show (R ∩ A) ∩ (R ∩ B) = R ∩ (A ∩ B) by ext; simp;tauto] at n
  have e : volume.real R = y^3*(π*4/3)-x^3*(π*4/3) := by
    unfold R
    rw [ann,measureReal_diff (ann_sub p x y hx hy) (disk_meas _ _)
      (finite_ball p (hx.trans hy)),vol3 _ (hx.trans hy),vol3 _ hx]
  rw [← z,← e,← ann_patch _ _ _ hx hy A ma,← ann_patch _ _ _ hx hy B mb]
  unfold R at *
  linarith only [m,n]

end Hundred
end

/-! ## 一面及两面的导数估计 -/
noncomputable section
open Set MeasureTheory Metric Real
open scoped ENNReal BigOperators
namespace Hundred
set_option maxHeartbeats 1600000

lemma corrected (p : P 3) (t d e : ℝ) (u v : Wall) (hv : u.1 ≠ v.1)
    (ht : 0 < t) (hd : 0.58*t ≤ d) (he : 0.58*t ≤ e) (du : d < t) (eu : e < t)
    (N : Finset ℕ) (S : ℕ → Set (P 3)) (ms : ∀ i ∈ N, MeasurableSet (S i))
    (ds : (↑N : Set ℕ).PairwiseDisjoint S)
    (sep : ∀ i ∈ N, Disjoint (S i) (beyond p d u) ∧ Disjoint (S i) (beyond p e v))
    (val : ℕ → ℝ) (dr : ∀ i ∈ N, HasDerivAt (patch p (S i)) (val i) t) :
    (∑ i ∈ N, val i) + 2*t*(t-d)*π + 2*t*(t-e)*π ≤ 4*t^2*π + 0.03*(4*t^2*π) := by
  have der : HasDerivAt (fun x : ℝ => x^3*(π*4/3)) (4*t^2*π) t := by
    convert ((hasDerivAt_id' t).pow 3).mul_const (π*4/3) using 1
    push_cast
    ring
  have a := beyond_der p (0.58*t) t u (by linarith) (by linarith)
  have b := beyond_der p (0.82*t) t u (by linarith) (by linarith)
  have f := beyond_der p d t u (by linarith) du
  have g := beyond_der p e t v (by linarith) eu
  have z := (der.fun_add ((a.fun_sub b).div_const 4)).fun_sub
    (((HasDerivAt.fun_sum (A:=fun i => patch p (S i)) dr).fun_add f).fun_add g)
  suffices 0 ≤ 4*t^2*π + (2*t*(t-0.58*t)*π-2*t*(t-0.82*t)*π)/4 -
      ((∑ i ∈ N, val i) + 2*t*(t-d)*π + 2*t*(t-e)*π) by linarith
  apply pos_der ht (by linarith : t < 1.001*t) z
  intro x hx y hy h
  have sx := hx.1.le
  have sy := hy.1.le
  have yt : y^2 < (1.001*t)^2 := pow_lt_pow_left₀ hy.2 sy (by decide)
  have k := strip_overlap p x y (0.58*t) (0.82*t) d e u v hv (by linarith)
    (by linarith) (by nlinarith) sy (by nlinarith) hd he
  rw [ann_strip p x y _ _ u sx h (by linarith)] at k
  have m := ann_pay p x y sx h N S ms ds _ _ (beyond_meas _ _ _) (beyond_meas _ _ _) sep
  linarith only [k,m]

lemma solo (p : P 3) (t d : ℝ) (u : Wall) (ht : 0 < t) (hd : 0 ≤ d) (du : d < t)
    (N : Finset ℕ) (S : ℕ → Set (P 3)) (ms : ∀ i ∈ N, MeasurableSet (S i))
    (ds : (↑N : Set ℕ).PairwiseDisjoint S)
    (sep : ∀ i ∈ N, Disjoint (S i) (beyond p d u))
    (val : ℕ → ℝ) (dr : ∀ i ∈ N, HasDerivAt (patch p (S i)) (val i) t) :
    (∑ i ∈ N, val i) + 2*t*(t-d)*π ≤ 4*t^2*π := by
  have der : HasDerivAt (fun x : ℝ => x^3*(π*4/3)) (4*t^2*π) t := by
    convert ((hasDerivAt_id' t).pow 3).mul_const (π*4/3) using 1
    push_cast
    ring
  have z := der.fun_sub ((HasDerivAt.fun_sum (A:=fun i => patch p (S i)) dr).fun_add
    (beyond_der p d t u hd du))
  apply sub_nonneg.mp
  apply pos_der ht (by linarith : t < t+1) z
  intro x hx y _ h
  have m := ann_pay p x y hx.1.le h N S ms ds _ ∅ (beyond_meas _ _ _) MeasurableSet.empty
    (fun i hi => ⟨sep i hi,disjoint_empty _⟩)
  simp only [patch,inter_empty,measureReal_empty] at m
  unfold patch
  linarith only [m]

end Hundred
end

/-! ## 可变阈值的墙面帽计费 -/
noncomputable section
open Set MeasureTheory Metric Real
open scoped ENNReal BigOperators
namespace Hundred
set_option maxHeartbeats 1600000

def stretch (r d : ℝ) := (0.58+0.01*(d-r))*T r
def pay (r d : ℝ) := (0.21-0.005*(d-r))*W r*π
lemma stretch_bounds (r d : ℝ) (hr : 34 ≤ r) (hu : r ≤ 73) (hd : r ≤ d) (hv : d ≤ r+15) :
    d ≤ stretch r d ∧ 0.58*T r ≤ stretch r d ∧ stretch r d < T r := by
  have p : 0 < r := by linarith
  have pt : 0 < T r := by unfold T;positivity
  have a : r ≤ 0.58*T r := by
    rw [T,mul_add,← mul_div_assoc,← sub_le_iff_le_add',le_div_iff₀ (by linarith : 0 < r+51)]
    nlinarith
  have b : r+15 ≤ 0.73*T r := by linarith [tmin r hr (by linarith)]
  unfold stretch
  refine ⟨?_,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_right a (show 0 ≤ r+15-d by linarith),
      mul_le_mul_of_nonneg_right b (sub_nonneg.mpr hd)]
  · nlinarith
  · nlinarith
lemma pay_eq (r d : ℝ) (hr : 34 ≤ r) :
    C r/T r * (2*T r*(T r-stretch r d)*π) = pay r d := by
  have p : 0 < r := by linarith
  have pt : 0 < T r := by unfold T;positivity
  rw [pay,stretch,← wt r hr]
  field_simp
  ring

def Nbr (p : ℕ → P 3) (j : ℕ) := K.filter (fun k : ℕ => 0 < raw j k (sepD (p j) (p k)))
def speed (p : ℕ → P 3) (j k : ℕ) :=
  T j * raw j k (sepD (p j) (p k))/sepD (p j) (p k)*π

variable {L : P 3} {p : ℕ → P 3}
lemma speed_der (h : Packing L p) (j : ℕ) (hj : j ∈ K) (k : ℕ) (hk : k ∈ Nbr p j) :
    HasDerivAt (patch (p j) (body p k)) (speed p j k) (T j) := by
  have r := (boundsK hj).1
  have jp : (0:ℝ) < j := by linarith
  have tr : (j:ℝ) < T j := lt_add_of_pos_right _ (by positivity : 0 < 90*(j:ℝ)/(j+51))
  obtain ⟨a,b⟩ := Finset.mem_filter.mp hk
  unfold raw at b
  have ne : j ≠ k := by
    rintro rfl
    rw [sepD,dist_self] at b
    nlinarith
  have g := distK h j k hj a ne
  have z := (boundsK a).1
  apply lens_der (p j) (p k) (T j) k (sepD (p j) (p k)) (by linarith) rfl
  · nlinarith
  · linarith
  · nlinarith

lemma speed_sum (p : ℕ → P 3) (j : ℕ) (hj : j ∈ K) :
    C j/T j*(∑ k ∈ Nbr p j, speed p j k) = ∑ k ∈ K, debit p j k := by
  have r := (boundsK hj).1
  have jp : (0:ℝ) < j := by linarith
  have pt : 0 < T j := by unfold T;positivity
  have e : (∑ k ∈ Nbr p j, debit p j k) = ∑ k ∈ K, debit p j k := by
    apply Finset.sum_filter_of_ne
    intro k _ hn
    by_contra! bad
    simp [debit,Q,max_eq_left bad] at hn
  rw [← e,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [speed,debit,Q,max_eq_right (Finset.mem_filter.mp hk).2.le,← mul_assoc,← mul_div_assoc,
    ← mul_assoc,div_mul_cancel₀ _ pt.ne']

lemma wall_dim (h : Packing L p) (j : ℕ) (hj : j ∈ K) (w : Wall) :
    (j:ℝ) ≤ wallDist L (p j) w := by
  have a := h.inside j (memJ (inJ hj)) w.1
  unfold wallDist
  split <;> linarith

lemma free_wall (h : Packing L p) (j : ℕ) (hj : j ∈ K) (hu : (j:ℝ) ≤ 73)
    (w : Wall) (hw : w ∈ closeWalls L (p j) j) (k : ℕ) (hk : k ∈ Nbr p j) :
    Disjoint (body p k) (beyond (p j) (stretch j (wallDist L (p j) w)) w) := by
  have x := h.inside k (memJ (inJ (Finset.mem_filter.mp hk).1)) w.1
  have y := (stretch_bounds j _ (boundsK hj).1 hu (wall_dim h j hj w) (Finset.mem_filter.mp hw).2).1
  apply disjoint_left.mpr
  intro z hz hw'
  have a := coord (Nat.cast_nonneg k) hz w.1
  unfold wallDist at y hw'
  unfold beyond at hw'
  cases e : w.2 <;> simp [e] at y hw' <;> linarith

end Hundred
end

/-! ## 非角球至多计两面 -/
noncomputable section
open Set MeasureTheory Metric Real
open scoped ENNReal BigOperators
namespace Hundred
set_option maxHeartbeats 1600000

open scoped Classical
variable {L : P 3} {p : ℕ → P 3}
lemma axis_inj (h : Packing L p) (j : ℕ) (hu : (j:ℝ) ≤ 73)
    {u v : Wall} (a : u ∈ closeWalls L (p j) j) (b : v ∈ closeWalls L (p j) j)
    (he : u.1 = v.1) : u = v := by
  have c := (Finset.mem_filter.mp a).2
  have d := (Finset.mem_filter.mp b).2
  unfold wallDist at c d
  rw [he] at c
  apply Prod.ext he
  have g := side h v.1
  cases eu : u.2 <;> cases ev : v.2 <;> simp [eu,ev] at c d ⊢ <;> linarith

lemma two_faces (h : Packing L p) (j : ℕ) (hj : j ∈ K) (hu : (j:ℝ) ≤ 73)
    (hn : j ∉ corners L p) : (closeWalls L (p j) j).card ≤ 2 := by
  have f : ∃ i, ¬ (p j i ≤ (j:ℝ)+15 ∨ L i-p j i ≤ (j:ℝ)+15) := by
    by_contra! q
    apply hn
    refine Finset.mem_filter.mpr ⟨inJ hj,fun i => decide (L i-p j i ≤ (j:ℝ)+15),?_⟩
    intro i
    have e := q i
    by_cases g : L i-p j i ≤ (j:ℝ)+15
    · simp [along,g]; try constructor
      all_goals linarith
    · have a := e.resolve_right g
      simp [along,g]; try constructor
      all_goals linarith
  obtain ⟨i,hi⟩ := f
  have a : ∀ w ∈ closeWalls L (p j) j, w.1 ∈ Finset.univ.erase i := by
    intro w hw
    apply Finset.mem_erase.mpr
    refine ⟨?_,Finset.mem_univ _⟩
    intro e
    have b := (Finset.mem_filter.mp hw).2
    unfold wallDist at b
    rw [e] at b
    split at b <;> tauto
  have g := Finset.card_le_card_of_injOn (fun w : Wall => w.1) a
    (fun _ x _ y e => axis_inj h j hu x y e)
  simpa using g

lemma new_cost (h : Packing L p) (j : ℕ) (hj : j ∈ K) (hu : (j:ℝ) ≤ 73)
    (hn : j ∉ corners L p) :
    (∑ k ∈ K, debit p j k) + (∑ w ∈ closeWalls L (p j) j, pay j (wallDist L (p j) w)) ≤
      W j*π + ∑ _w ∈ closeWalls L (p j) j, 0.015*(W j*π) := by
  have r := (boundsK hj).1
  have jp : (0:ℝ) < j := by linarith
  have pt : 0 < T j := by unfold T;positivity
  have cp := div_nonneg (positiveC j r).le pt.le
  have wp : 0 ≤ W j*π := by unfold W;positivity
  have e : C j/T j * (4*T j^2*π) = W j*π := by
    rw [← wt j r]
    field_simp
  have ms : ∀ k ∈ Nbr p j, MeasurableSet (body p k) := fun _ _ => disk_meas _ _
  have ds : (↑(Nbr p j) : Set ℕ).PairwiseDisjoint (body p) :=
    fun k a l b n => apart h k l (inJ (Finset.mem_filter.mp a).1) (inJ (Finset.mem_filter.mp b).1) n
  have db (w : Wall) (hw : w ∈ closeWalls L (p j) j) :=
    (stretch_bounds j _ r hu (wall_dim h j hj w) (Finset.mem_filter.mp hw).2).2
  have card := two_faces h j hj hu hn
  rcases show (closeWalls L (p j) j).card = 0 ∨ (closeWalls L (p j) j).card = 1 ∨
      (closeWalls L (p j) j).card = 2 by omega with x|x|x
  · have z := shell_cost h j hj
    rw [Finset.card_eq_zero.mp x,Finset.sum_empty] at z ⊢
    simpa using z
  · obtain ⟨u,y⟩ := Finset.card_eq_one.mp x
    have a : u ∈ closeWalls L (p j) j := by simp [y]
    have b := solo (p j) (T j) (stretch j (wallDist L (p j) u)) u pt (by linarith [(db u a).1]) (db u a).2 _ _ ms ds
      (free_wall h j hj hu u a) _ (speed_der h j hj)
    have g := mul_le_mul_of_nonneg_left b cp
    rw [mul_add,speed_sum p j hj,pay_eq _ _ r,e] at g
    simp only [y,Finset.sum_singleton]
    exact g.trans (le_add_of_nonneg_right (by positivity))
  · obtain ⟨u,v,ne,y⟩ := Finset.card_eq_two.mp x
    have a : u ∈ closeWalls L (p j) j := by simp [y]
    have b : v ∈ closeWalls L (p j) j := by simp [y]
    have neq : u.1 ≠ v.1 := fun f => ne (axis_inj h j hu a b f)
    have z := corrected (p j) _ _ _ u v neq pt (db u a).1 (db v b).1 (db u a).2
      (db v b).2 _ _ ms ds (fun k hk => ⟨free_wall h j hj hu u a k hk,
        free_wall h j hj hu v b k hk⟩) _ (speed_der h j hj)
    have g := mul_le_mul_of_nonneg_left z cp
    rw [mul_add,mul_add,mul_add,speed_sum p j hj,pay_eq _ _ r,pay_eq _ _ r,
      mul_left_comm (C j/T j) 0.03,e] at g
    rw [y,Finset.sum_pair ne,Finset.sum_pair ne]
    linarith only [g]

end Hundred
end

/-! ## 墙面冠体积的修正估计 -/
noncomputable section
open Set MeasureTheory Metric Real
open scoped ENNReal BigOperators
namespace Hundred
set_option maxHeartbeats 1600000

lemma adjusted_price (r d : ℝ) (hr : 34 ≤ r) (_hu : r ≤ 73) (hd : r ≤ d) :
    cap (r+9) (max 0 (29+r-d)) ≤ 8*max 0 (r^2-(62-d)^2) +
      (if d ≤ r+15 then (0.21-0.005*(d-r))*W r + (E r-0.0725*W r) else 0) := by
  by_cases v : d ≤ r+15
  · rw [if_pos v,max_eq_right (by linarith : 0 ≤ 29+r-d)]
    let u := 29+r-d
    have a : 14 ≤ u := by unfold u;linarith
    have b : u ≤ 29 := by unfold u;linarith
    have w : 0 ≤ W r := by
      have : 0 < r := by linarith
      unfold W
      positivity
    have e : 0 ≤ E r := le_max_left _ _
    have p : gapCost r 14 ≤ E r+0.0625*W r := by unfold gapCost cap;linarith
    have q : gapCost r 29 ≤ E r+0.1375*W r := by
      have t : toll r ≤ E r := le_max_right _ _
      unfold toll at t
      linarith
    have g := mul_nonneg (mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b))
      (show 0 ≤ 15*(r+17-(14+29+u)/3) by linarith)
    have x := mul_le_mul_of_nonneg_right p (sub_nonneg.mpr b)
    have y := mul_le_mul_of_nonneg_right q (sub_nonneg.mpr a)
    unfold gapCost cap u at x y
    unfold u at g
    unfold cap
    linarith only [x,y,g,le_max_right (0:ℝ) (r^2-(62-d)^2)]
  · have g := wall_price r d hr hd
    rw [if_neg v,if_neg (show ¬ d ≤ min 98 (r+15) from fun e => v (le_min_iff.mp e).2),
      add_zero] at g
    rw [if_neg v]
    exact g

lemma adjusted_vol (L x : P 3) (r : ℝ) (w : Wall) (hr : 34 ≤ r) (hu : r ≤ 73) (hd : r ≤ wallDist L x w) :
    volume.real (shadow L x r w) ≤ 8*volume.real (sect L x r w) +
      (if wallDist L x w ≤ r+15 then pay r (wallDist L x w) + (E r-0.0725*W r)*π else 0) := by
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
  have a := mul_le_mul_of_nonneg_right (adjusted_price r d hr hu hd) pi_pos.le
  simp only [ite_mul,add_mul,zero_mul,mul_assoc] at a
  simpa only [pay,d,ite_mul,add_mul,zero_mul,mul_assoc] using a

end Hundred
end

/-! ## 各半径的改进量 -/
noncomputable section
open Set MeasureTheory Metric Real
open scoped ENNReal BigOperators
namespace Hundred
set_option maxHeartbeats 1600000

open scoped Classical
variable {L : P 3} {p : ℕ → P 3}

lemma three_fees (h : Packing L p) (j : ℕ) :
    (∑ w : Wall, extra j (wallDist L (p j) w)) ≤ 3*(E j*π) := by
  have ep : 0 ≤ E j*π := mul_nonneg (le_max_left _ _) pi_pos.le
  rw [Fintype.sum_prod_type]
  have b : ∀ i : Fin 3, (∑ a : Bool, extra j (wallDist L (p j) (i,a))) ≤ E j*π := by
    intro i
    have g := side h i
    have t : min 98 ((j:ℝ)+15) ≤ 98 := min_le_left _ _
    simp [wallDist]
    unfold extra
    split <;> split <;> linarith
  rw [Fin.sum_univ_three]
  linarith only [b 0,b 1,b 2]

lemma two_fees (h : Packing L p) (j : ℕ) (hj : j ∈ K) (hu : (j:ℝ) ≤ 73)
    (hn : j ∉ corners L p) :
    (((j:ℝ)+9)^3*(4/3)-W j-2*E j+0.115*W j)*π + (∑ k ∈ K, debit p j k) ≤
    volume.real (piece L p j) + 8*(∑ w : Wall, volume.real (sect L (p j) j w)) := by
  have r := (boundsK hj).1
  have b := Finset.sum_le_sum (s:=Finset.univ) (fun w _ =>
    adjusted_vol L (p j) j w r hu (wall_dim h j hj w))
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_filter,Finset.sum_add_distrib] at b
  have c := new_cost h j hj hu hn
  have a : 0 ≤ (E j-0.0575*W j)*π := by
    apply mul_nonneg _ pi_pos.le
    rw [e_eq j r (by linarith)]
    unfold toll gapCost cap W
    nlinarith [mul_nonneg (sub_nonneg.mpr r) (sub_nonneg.mpr hu)]
  let F := closeWalls L (p j) j
  have m : (∑ _w ∈ F, 0.015*(W j*π)) + (∑ _w ∈ F, (E j-0.0725*W j)*π)
      ≤ 2*((E j-0.0575*W j)*π) := by
    rw [← Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,
        show 0.015*(W j*π)+(E j-0.0725*W j)*π = (E j-0.0575*W j)*π by ring]
    apply mul_le_mul_of_nonneg_right _ a
    exact_mod_cast two_faces h j hj hu hn
  unfold F closeWalls at m
  unfold closeWalls at c
  linarith only [b,c,m,outer_vol L p j]

def boost (j : ℕ) := if j ≤ 73 then 0.115*W (max 41 j) else 0
def addCorner (L : P 3) (p : ℕ → P 3) (j : ℕ) :=
  if j ∈ corners L p then 0.115*W 41*π else 0

lemma gain_dec (x y : ℝ) (a : 34 ≤ x) (b : x ≤ y) (c : y ≤ 73) :
    E y+0.115*W y ≤ E x+0.115*W x := by
  rw [e_eq y (by linarith) (by linarith),e_eq x a (by linarith)]
  unfold toll gapCost cap W
  nlinarith

lemma more (h : Packing L p) (j : ℕ) (hj : j ∈ K) :
    (net j+boost j)*π + (∑ k ∈ K, debit p j k) ≤ volume.real (piece L p j) +
      8*(∑ w : Wall, volume.real (sect L (p j) j w)) + eighth L p j + addCorner L p j := by
  have r := (boundsK hj).1
  have z := local_account h j hj
  have a : 0 ≤ allowance j := le_max_left _ _
  have a' : E j - E 41 ≤ allowance j := le_max_right _ _
  by_cases small : j ≤ 73
  · have u : (j:ℝ) ≤ 73 := by exact_mod_cast small
    rw [boost,if_pos small]
    by_cases n : j ∈ corners L p
    · rw [addCorner,if_pos n,eighth,if_pos n]
      have m : E j + 0.115*W (max 41 j) ≤ E 41+0.115*W 41+allowance j := by
        rcases le_total (j:ℝ) 41 with e|e
        · rw [max_eq_left e];linarith
        · rw [max_eq_right e];linarith [gain_dec 41 j (by norm_num) e u]
      have c := shell_cost h j hj
      change (∑ k ∈ K, debit p j k) + _ ≤ _ at c
      have b := Finset.sum_le_sum (s:=Finset.univ) (fun w _ =>
        wall_vol L (p j) j w r (wall_dim h j hj w))
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_filter] at b
      unfold closeWalls at c
      unfold net
      linarith only [b,c,three_fees h j,outer_vol L p j,mul_le_mul_of_nonneg_right m pi_pos.le]
    · rw [addCorner,if_neg n,eighth,if_neg n]
      have m : 0.115*W (max 41 j) ≤ 0.115*W j + allowance j := by
        rcases le_total (j:ℝ) 41 with e|e
        · rw [max_eq_left e];linarith [gain_dec j 41 r e (by norm_num)]
        · rw [max_eq_right e];linarith
      unfold net
      linarith only [two_fees h j hj u n,mul_le_mul_of_nonneg_right m pi_pos.le]
  · rw [boost,if_neg small,add_zero]
    exact le_add_of_le_of_nonneg z (by unfold addCorner W;split <;> positivity)

end Hundred
end

/-! ## 体积下界 -/
noncomputable section
open Set MeasureTheory Metric Real
open scoped ENNReal BigOperators
namespace Hundred
set_option maxHeartbeats 1600000

open scoped Classical
lemma addCorner_sum {L : P 3} {p : ℕ → P 3} (h : Packing L p) :
    (∑ j ∈ K, addCorner L p j) ≤ 8*(0.115*W 41*π) := by
  unfold addCorner
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (by unfold W;positivity)
  have s : K.filter (fun j => j ∈ corners L p) ⊆ corners L p :=
    fun _ hj => (Finset.mem_filter.mp hj).2
  exact_mod_cast (Finset.card_le_card s).trans (corner_card h)

def boostPoly (x : ℝ) := 0.115*(1.2*(x+51)^3+160.2*(x+51)^2-161.4*(x+51))
lemma boost_sum :
    (∑ j ∈ K, (net j+boost j))-8*E 41-8*(0.115*W 41) = 3991029323/100 := by
  have a : (∑ j ∈ Finset.Ico 34 42, boost j) = 8*(0.115*W 41) := by
    have e : (∑ j ∈ Finset.Ico 34 42, boost j) =
        ∑ _j ∈ Finset.Ico (34:ℕ) 42, 0.115*W 41 := by
      apply Finset.sum_congr rfl
      intro j hj
      have g := Finset.mem_Ico.mp hj
      rw [boost,if_pos (by omega),max_eq_left (by exact_mod_cast (show j ≤ 41 by omega))]
    rw [e,Finset.sum_const,nsmul_eq_mul]
    norm_num
  have b : (∑ j ∈ Finset.Ico 42 74, boost j) = boostPoly 74 - boostPoly 42 := by
    have e := Finset.sum_Ico_sub (fun i => boostPoly i) (by decide : 42 ≤ 74)
    norm_num only [Nat.cast_ofNat] at e
    rw [← e]
    refine Finset.sum_congr rfl ?_
    intro j hj
    have g := Finset.mem_Ico.mp hj
    rw [boost,if_pos (by omega),max_eq_right (by exact_mod_cast (show 41 ≤ j by omega))]
    unfold boostPoly W
    push_cast
    ring
  have c : (∑ j ∈ Finset.Ico 74 101, boost j) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have g := Finset.mem_Ico.mp hj
    rw [boost,if_neg (by omega)]
  have k : K = Finset.Ico (34:ℕ) 101 := by ext i;simp [K];omega
  have s : (∑ j ∈ K, boost j) = 8*(0.115*W 41) + (boostPoly 74 - boostPoly 42) := by
    rw [k,← Finset.sum_Ico_consecutive _ (by decide : 34 ≤ 42) (by decide : 42 ≤ 101),
      ← Finset.sum_Ico_consecutive _ (by decide : 42 ≤ 74) (by decide : 74 ≤ 101),a,b,c,add_zero]
  rw [Finset.sum_add_distrib,s]
  unfold boostPoly
  linarith only [net_sum]

theorem better_box {L : P 3} {p : ℕ → P 3} (h : Packing L p) :
    (3991029323/100)*π ≤ (L 0-40)*(L 1-40)*(L 2-40) +
      16*(L 0*L 1+L 1*L 2+L 2*L 0) := by
  have a := Finset.sum_le_sum (more h)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
    Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum] at a
  have g := center_total h
  rw [Fin.prod_univ_three] at g
  rw [← boost_sum]
  linarith only [a,g,area_total h,eighth_sum h,addCorner_sum h]

theorem better_bound {L : P 3} {p : ℕ → P 3} (h : Packing L p) :
    (522.431284:ℝ)^3 < L 0*L 1*L 2 := by
  by_contra! hv
  have e := shifted _ _ _ _ (200/3)
    (by linarith [side h 0]) (by linarith [side h 1]) (by linarith [side h 2])
    (by norm_num) (by norm_num) hv
  linarith only [better_box h,hv,e,Real.pi_gt_d20]

#print axioms better_bound

end Hundred
end

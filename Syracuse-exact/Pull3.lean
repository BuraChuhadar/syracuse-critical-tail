import Words3
import Haar3
import Averages3
import Branch3

open MeasureTheory Finset Set
namespace Syracuse.Peak
noncomputable section
abbrev Field3 := Tri → ℝ
def shift (x : Tri) := 3*x+1
def push (h : Field3) : Field3 := Function.extend shift h (fun _ => 0)
def pull : Word → Field3 → Field3
  | [], h => h
  | e::w, h => fun x => push (pull w h) (2^e*x)
def out (s : Finset Word) (h : Field3) (x : Tri) := ∑ w ∈ s, amp w * pull w h x
def branch (e : ℕ) (h : Field3) (x : Tri) := alpha e * push h (2^e*x)

lemma inj_shift : Function.Injective shift := by
  intro x y h
  exact mul_left_cancel₀ (by norm_num : (3:Tri) ≠ 0) (add_right_cancel (show 3*x+1 = 3*y+1 from h))

@[simp] lemma push_shift (h : Field3) (x : Tri) : push h (3*x+1) = h x :=
  inj_shift.extend_apply _ _ _

lemma shift_iff (x : Tri) : (∃ y, shift y = x) ↔ red 1 x = 1 := by
  constructor
  · rintro ⟨y,rfl⟩
    have hz : (3:ZMod (3^1)) = 0 := by decide
    simp only [shift,map_add,map_mul,map_ofNat,map_one,hz,zero_mul,zero_add]
  intro h
  have hz : (x-1) ∈ RingHom.ker (red 1) := by simp [RingHom.mem_ker,h]
  rw [red,PadicInt.ker_toZModPow,Ideal.mem_span_singleton,pow_one,Nat.cast_ofNat] at hz
  obtain ⟨y,hy⟩ := hz
  exact ⟨y,show 3*y+1 = x from (sub_eq_iff_eq_add.mp hy).symm⟩

lemma push_off (h : Field3) {x : Tri} (hx : red 1 x ≠ 1) : push h x = 0 :=
  Function.extend_apply' h _ x (mt (shift_iff x).mp hx)

lemma push_meas {h : Field3} (mh : Measurable h) : Measurable (push h) := by
  have he : MeasurableEmbedding shift :=
    ((show Continuous shift by unfold shift; fun_prop).isClosedEmbedding inj_shift).measurableEmbedding
  exact he.measurable_extend mh measurable_const

lemma pull_meas (w : Word) {h : Field3} (mh : Measurable h) : Measurable (pull w h) := by
  induction w with
  | nil => exact mh
  | cons e w ih => exact (push_meas ih).comp (measurable_const.mul measurable_id)

lemma pull_range (w : Word) (x : Tri) :
    (∀ h : Field3, pull w h x = 0) ∨ (∃ y : Tri, ∀ h : Field3, pull w h x = h y) := by
  induction w generalizing x with
  | nil => exact Or.inr ⟨x, fun h => rfl⟩
  | cons e w ih =>
    by_cases hh : red 1 (2^e*x) = 1
    · obtain ⟨y,hy⟩ := (shift_iff _).mpr hh
      unfold shift at hy
      simp only [pull,← hy,push_shift]
      exact ih y
    · exact Or.inl (fun h => push_off _ hh)

lemma double_pow (e : ℕ) : MeasurePreserving (fun x : Tri => 2^e*x) H H := by
  induction e with
  | zero => simp only [pow_zero,one_mul]; exact MeasurePreserving.id H
  | succ e ih =>
    simpa only [pow_succ', mul_assoc,Function.comp_def] using double_mp.comp ih

lemma push_int {h : Field3} (mh : Measurable h) : (∫ x, push h x ∂H) = (∫ x, h x ∂H)/3 := by
  have hs : MeasurableSet {x | red 1 x = 1} := (red_meas 1) (measurableSet_singleton _)
  have rest : (∫ x in {x | red 1 x = 1}, push h x ∂H) = ∫ x, push h x ∂H := by
    rw [← integral_indicator hs]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : red 1 x = 1
    · exact Set.indicator_of_mem hx _
    · rw [Set.indicator_of_notMem (show x ∉ {x | red 1 x = 1} from hx), push_off _ hx]
  have a := integral_map (show AEMeasurable (fun x : Tri => 3*x+1) H by fun_prop)
    (push_meas mh).aestronglyMeasurable
  rw [shift_map, integral_smul_measure, smul_eq_mul, rest] at a
  simp only [push_shift,ENNReal.toReal_ofNat] at a
  linarith

lemma pull_int (w : Word) {h : Field3} (mh : Measurable h) :
    (∫ x, pull w h x ∂H) = (∫ x, h x ∂H)/3^w.length := by
  induction w with
  | nil => simp [pull]
  | cons e w ih =>
    rw [pull,← integral_map (double_pow e).measurable.aemeasurable
        (push_meas (pull_meas w mh)).aestronglyMeasurable,(double_pow e).map_eq,
      push_int (pull_meas w mh),ih,List.length_cons,pow_succ,div_div]

lemma out_grow (D : ℕ) (s : ℕ → Finset Word) (h : Field3) (x : Tri) :
    out (grow D s) h x = ∑ e ∈ letters D, branch e (out (s e) h) x := by
  rw [out,sum_grow]
  apply Finset.sum_congr rfl
  intro e _
  by_cases hh : red 1 (2^e*x) = 1
  · obtain ⟨y,hy⟩ := (shift_iff _).mpr hh
    unfold shift at hy
    simp only [branch,pull,← hy,push_shift,amp_cons,out,mul_sum,mul_assoc]
  simp only [branch,pull,push_off _ hh,mul_zero,sum_const_zero]

lemma pull_support (w : Word) (h : Field3) (x : Tri) (hx : pull w h x ≠ 0) :
    (2:ZMod (3^w.length))^w.sum * red w.length x = num w := by
  suffices ∃ y : Tri, 2^w.sum*x = (num w : Tri) + 3^w.length*y by
    obtain ⟨y,hy⟩ := this
    have a := congrArg (red w.length) hy
    have z : (3:ZMod (3^w.length))^w.length = 0 := by
      simpa only [Nat.cast_pow,Nat.cast_ofNat] using ZMod.natCast_self (3^w.length)
    simpa only [map_pow,map_mul,map_add,map_ofNat,map_natCast,z,zero_mul,add_zero] using a
  induction w generalizing x with
  | nil => exact ⟨x, by simp [num]⟩
  | cons e w ih =>
    simp only [pull] at hx
    by_cases hh : red 1 (2^e*x) = 1
    · obtain ⟨y,hy⟩ := (shift_iff _).mpr hh
      unfold shift at hy
      rw [← hy, push_shift] at hx
      obtain ⟨z,hz⟩ := ih y hx
      refine ⟨z,?_⟩
      rw [List.sum_cons,add_comm,pow_add,mul_assoc,← hy,List.length_cons,pow_succ,num]
      push_cast
      linear_combination 3*hz
    exact (hx (push_off _ hh)).elim

lemma out_meas (s : Finset Word) {h : Field3} (mh : Measurable h) :
    Measurable (out s h) := Finset.measurable_fun_sum _ (fun w _ => measurable_const.mul (pull_meas w mh))

end
end Syracuse.Peak

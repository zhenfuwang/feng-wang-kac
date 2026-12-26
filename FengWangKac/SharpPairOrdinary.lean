import FengWangKac.SharpPairEffective

/-!
# The clipped and large-density probes

The same bound applies to the clipped discrepancy and to every dyadic
tail. On the latter, the discrepancy dominates half the pair density.
-/

noncomputable section
open MeasureTheory Real Set
open scoped Classical
namespace FengWangKac.Sharp.Pair

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
  {a : α → ℝ} {b : α × α → ℝ} {m A θ : ℝ}


def box (a : α → ℝ) : Set (α × α) := (bad a)ᶜ ×ˢ (bad a)ᶜ

def clipped (a : α → ℝ) (b : α × α → ℝ) :=
  (box a).indicator (fun z => clip (b z - a z.1 * a z.2))

def large (a : α → ℝ) (b : α × α → ℝ) (j : ℕ) :=
  (box a ∩ {z | (2:ℝ)^(j+4) < b z}).indicator (fun _ => (1:ℝ))

omit [MeasurableSpace α] in
theorem mem_box {z : α × α} :
    z ∈ box a ↔ ordinary (a z.1) ∧ ordinary (a z.2) := by
  simp only [box,bad,Set.mem_prod,Set.mem_compl_iff,Set.mem_setOf_eq,not_not]

namespace Data

theorem meas_box (d : Data μ a b m A θ) : MeasurableSet (box a) :=
  d.meas_bad.compl.prod d.meas_bad.compl

theorem probe_clip (d : Data μ a b m A θ) : Probe a b (clipped a b) 1 := by
  refine ⟨le_rfl,?_,?_,?_,?_,?_,?_⟩
  · have hs := d.meas_b.sub ((d.meas_a.comp measurable_fst).mul (d.meas_a.comp measurable_snd))
    exact (measurable_const.max (measurable_const.min hs)).indicator d.meas_box
  · intro x y
    simp only [clipped,Set.indicator,mem_box,d.symm y x,mul_comm (a y),and_comm]
  · intro z
    unfold clipped
    by_cases hz : z ∈ box a
    · rw [indicator_of_mem hz]; exact clip_range _
    simp [hz]
  · intro z hz
    exact mem_box.mp (by by_contra he; exact hz (indicator_of_notMem he _))
  · intro z
    by_cases hz : z ∈ box a
    · rw [one_mul,excess,clipped,indicator_of_mem hz,mul_comm (clip _)]
      exact clip_square _
    simp [hz,excess,clipped]
  · intro z hz
    have hb : z ∈ box a := by by_contra he; exact hz (indicator_of_notMem he _)
    obtain ⟨hx,hy⟩ := mem_box.mp hb
    rw [excess,clipped,indicator_of_mem hb,mul_comm,row]
    linarith only [truncated_square (d.nonneg_b z) hx hy,hy.square,
      lambda_pos_ref (d.nonneg_b z) hx.pos]

theorem probe_large (d : Data μ a b m A θ) (j : ℕ) :
    Probe a b (large a b j) ((2:ℝ)^j) := by
  let S := box a ∩ {z | (2:ℝ)^(j+4) < b z}
  have hh (z) (hz : large a b j z ≠ 0) : z ∈ S := by
    by_contra he
    exact hz (indicator_of_notMem he _)
  have he (z) (hz : z ∈ S) : large a b j z = 1 := indicator_of_mem hz _
  refine ⟨one_le_pow₀ (by norm_num),?_,?_,?_,fun z hz => mem_box.mp (hh z hz).1,?_,?_⟩
  · exact measurable_const.indicator (d.meas_box.inter (measurableSet_lt measurable_const d.meas_b))
  · intro x y
    simp only [large,Set.indicator,Set.mem_inter_iff,Set.mem_setOf_eq,mem_box,d.symm y x,
      and_comm]
  · intro z
    by_cases hz : large a b j z = 0
    · simp [hz]
    simp [he z (hh z hz)]
  · intro z
    by_cases hz : large a b j z = 0
    · simp [excess,hz]
    obtain ⟨hx,hy⟩ := mem_box.mp (hh z hz).1
    have hs : (2:ℝ)^(j+4) < b z := (hh z hz).2
    rw [pow_add] at hs
    rw [excess,he z (hh z hz),one_pow,mul_one,one_mul]
    linarith only [hs,(ordinary_product hx hy).2,one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num)
      (n := j)]
  · intro z hz
    obtain ⟨hx,hy⟩ := mem_box.mp (hh z hz).1
    have hs : (2:ℝ)^(j+4) < b z := (hh z hz).2
    rw [pow_add] at hs
    have hb : 8 ≤ b z := by
      linarith only [hs,one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n := j)]
    rw [excess,he z (hh z hz),one_mul,row]
    linarith only [large_density hx hb, (ordinary_product hx hy).1,
      d.one_nonneg z.2,lambda_pos_ref (d.nonneg_b z) hx.pos]

end Data
end FengWangKac.Sharp.Pair

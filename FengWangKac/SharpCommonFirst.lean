import FengWangKac.SharpCommonFiber
import FengWangKac.SharpCommonResponse

/-! # The linear response followed by first marginalization -/

noncomputable section
open MeasureTheory Real Finset
namespace FengWangKac.Sharp.Common

variable {n : ℕ} {hn : 1 ≤ n} {t : ℝ} {F G X : Configuration n → ℝ}
  {f g : Velocity → ℝ}

structure First (hn : 1 ≤ n) (t : ℝ) (F : Configuration n → ℝ) (g : Velocity → ℝ) : Prop where
  time : 0 ≤ t
  repr : ∃ X, Signed t F X ∧ g =ᵐ[volume] oneVelocity hn X

theorem Response.first (h : Response t F X) (hn : 1 ≤ n) (ht : 0 ≤ t) :
    First hn t F (oneVelocity hn X) :=
  ⟨ht,_,h.signed,Filter.EventuallyEq.rfl⟩

theorem Response.first_shift (h : Response t F X) (hn : 1 ≤ n) (ht : 0 ≤ t)
    (w : Velocity) : First hn t (F ∘ shift w) (fun v => oneVelocity hn X (v+w)) :=
  ⟨ht,_,h w,ae_of_all _ fun v => (one_shift hn X w v).symm⟩

namespace First

theorem integrable (h : First hn t F f) : Integrable f := by
  obtain ⟨X,hX,he⟩ := h.repr
  exact (one_data hn (hX.integrable h.time)).1.congr he.symm

theorem add (h : First hn t F f) (k : First hn t G g) :
    First hn t (fun V => F V + G V) (fun v => f v + g v) := by
  obtain ⟨X,hX,he⟩ := h.repr
  obtain ⟨Y,hY,hf⟩ := k.repr
  refine ⟨h.time,_,hX.add hY,?_⟩
  filter_upwards [he,hf,one_add hn (hX.integrable h.time) (hY.integrable h.time)] with v a b c
  rw [a,b,c]

theorem scale (h : First hn t F f) (a : ℝ) :
    First hn t (fun V => a * F V) (fun v => a * f v) := by
  obtain ⟨X,hX,he⟩ := h.repr
  refine ⟨h.time,_,hX.scale a,?_⟩
  filter_upwards [he] with v hv
  rw [one_scale,hv]

theorem neg (h : First hn t F f) : First hn t (fun V => -F V) (fun v => -f v) := by
  simpa using h.scale (-1)

theorem sub (h : First hn t F f) (k : First hn t G g) :
    First hn t (fun V => F V - G V) (fun v => f v - g v) := by
  simp only [sub_eq_add_neg]
  exact h.add k.neg

theorem sum {ι : Type} (s : Finset ι) {A : ι → Configuration n → ℝ}
    {a : ι → Velocity → ℝ} (ht : 0 ≤ t) (h : ∀ i, First hn t (A i) (a i)) :
    First hn t (fun V => ∑ i ∈ s, A i V) (fun v => ∑ i ∈ s, a i v) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hb := (bell_transport n zero_lt_one t).signed.scale 0
    refine ⟨ht,(fun _ => 0),?_,?_⟩
    · simpa using hb
    refine ae_of_all _ fun v => ?_
    simp [oneVelocity,marginalDensity,leftMarginal]
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i).add ih

theorem mono (h : First hn t F f) (k : First hn t G g) (hle : F ≤ᵐ[volume] G) :
    f ≤ᵐ[volume] g := by
  obtain ⟨X,hX,he⟩ := h.repr
  obtain ⟨Y,hY,hf⟩ := k.repr
  have hm := one_mono hn (hX.integrable h.time) (hY.integrable h.time)
    (hX.mono hY hn h.time hle)
  filter_upwards [he,hf,hm] with v a b c
  exact a.trans_le (c.trans_eq b.symm)

theorem bound (h : First hn t F f) (k : First hn t G g) (hle : ∀ V, |F V| ≤ G V) :
    ∀ᵐ v ∂volume, |f v| ≤ g v := by
  have hu := h.mono k (ae_of_all _ fun V => (le_abs_self _).trans (hle V))
  have hv := h.neg.mono k (ae_of_all _ fun V => (neg_le_abs _).trans (hle V))
  filter_upwards [hu,hv] with v h₁ h₂
  exact abs_le.mpr ⟨neg_le.mp h₂,h₁⟩

theorem bound_bell (h : First hn t F f) {c A : ℝ} (hc : 0 < c) (hA : 0 ≤ A)
    (hb : ∀ V, |F V| ≤ A * bell c V) :
    ∀ᵐ v ∂volume, |f v| ≤ A * ∫ Y : Configuration (n-1), bell c Y := by
  have hk : First hn t (bell c) (oneVelocity hn (bell c)) :=
    ⟨h.time,_,(bell_transport n hc t).signed,Filter.EventuallyEq.rfl⟩
  filter_upwards [h.bound (hk.scale A) hb] with v hv
  refine hv.trans (mul_le_mul_of_nonneg_left ?_ hA)
  have he (Y : Configuration (n-1)) : bell c (assemble hn v Y) = exp (-c * ‖v‖^2) * bell c Y := by
    unfold assemble bell
    rw [tensorDensity_joinBlocks]
    simp [tensorDensity]
  change (∫ Y, bell c (assemble hn v Y)) ≤ _
  simp_rw [he]
  rw [integral_const_mul]
  exact mul_le_of_le_one_left (integral_nonneg fun _ => (bell_pos _ _).le)
    (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (sq_nonneg _)))

end First
end FengWangKac.Sharp.Common

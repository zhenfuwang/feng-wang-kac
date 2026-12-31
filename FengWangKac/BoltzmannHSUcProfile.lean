import FengWangKac.BoltzmannHSUcGaussian

/-! # Common velocity bounds for a density and its first differences -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Appendix.ClassicalUpgrade
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {v w x y z ξ η ξ' η' : Velocity} {f g : Velocity → ℝ}
variable {u : ℝ → Velocity → ℝ} {H J : ℝ → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ} {b : Angular} {X : Spin}
variable {p q p' q' : ℝ}

open Decay

structure Profile (f : Velocity → ℝ) (M : ℝ) : Prop where
  value : ∀ v, |f v| ≤ M * tail 8 v
  lip : ∀ v w, |f w - f v| ≤ M * ‖w-v‖

structure Control (f : Velocity → ℝ) (M : ℝ) : Prop where
  pos : 0 < M
  base : Profile f M
  step : ∀ {ξ p}, ‖ξ‖ ≤ 1 → p ∈ Ioc 0 1 → Profile (diff ξ p f) M
  error : ∀ {ξ p}, ‖ξ‖ ≤ 1 → p ∈ Ioc 0 1 →
    ∀ v, |diff ξ p f v - fderiv ℝ f v ξ| ≤ M * p * tail 8 v

theorem Profile.nonneg (h : Profile f M) : 0 ≤ M :=
  nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (h.value 0)) (tail_pos 8 0)

theorem Profile.bound (h : Profile f M) (v : Velocity) : |f v| ≤ M :=
  (h.value v).trans (mul_le_of_le_one_right h.nonneg (tail_one _ _))

theorem profile_of_jet (hf : Jet 8 1 f M) : Profile f M := by
  refine ⟨fun v => by simpa only [Real.norm_eq_abs] using hf.value v,fun v w => ?_⟩
  rw [← Real.norm_eq_abs]
  exact (convex_univ : Convex ℝ (univ : Set Velocity)).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => hf.smooth x) (fun x _ => (hf.derivative.value x).trans
      (mul_le_of_le_one_right hf.nonneg (tail_one _ _))) (mem_univ _) (mem_univ _)

theorem diff_profile (hf : LogSlice f c C a A L) (hξ : ‖ξ‖ ≤ 1) (hp : p ∈ Ioc 0 1)
    (hM : incrementPrice C a L 8 ≤ M) :
    Profile (diff ξ p f) M := by
  have hx := displacement hξ hp.1.le
  have hi := slice_increments hf (hx.trans hp.2) 8
  have h₀ : 0 ≤ incrementPrice C a L 8 := by
    have hl := hf.logControl.nonneg
    have ha := hf.bounds.decay
    have hc := hf.bounds.upper_pos
    have h₁ := polynomialPrice_pos ha ((8+1)+1)
    have h₂ := polynomialPrice_pos ha (8+2)
    unfold incrementPrice firstPrice
    positivity
  have hd := profile_of_jet (hi.mono (show incrementPrice C a L 8 * ‖p • ξ‖ ≤ M*p from
    (mul_le_mul_of_nonneg_left hx h₀).trans (mul_le_mul_of_nonneg_right hM hp.1.le)))
  have he (v) : diff ξ p f v = inc (p • ξ) f v / p := rfl
  constructor
  · intro v
    rw [he,abs_div,abs_of_pos hp.1,div_le_iff₀ hp.1,mul_right_comm]
    exact hd.value v
  intro v w
  rw [he,he,← sub_div,abs_div,abs_of_pos hp.1,div_le_iff₀ hp.1,mul_right_comm]
  exact hd.lip v w

theorem diff_error (hf : LogSlice f c C a A L) (hξ : ‖ξ‖ ≤ 1) (hp : p ∈ Ioc 0 1)
    (hM : incrementPrice C a L 8 ≤ M) (hm : 0 ≤ M) (v : Velocity) :
    |diff ξ p f v - fderiv ℝ f v ξ| ≤ M * p * tail 8 v := by
  obtain ⟨t,ht,hd⟩ := diff_mean (slice_c1 hf) ξ hp.1 v
  have hx := (displacement hξ ht.1.le).trans ht.2.le
  have hi := (slice_increments hf (hx.trans hp.2) 8).derivative.value v
  rw [inc_derivative _ ((slice_c1 hf).differentiable le_rfl)] at hi
  rw [hd,← Real.norm_eq_abs]
  exact (unit_apply (inc (t • ξ) (fderiv ℝ f) v) hξ).trans (hi.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul hM hx (norm_nonneg _) hm) (tail_pos _ _).le))

theorem control (C a L : ℝ) :
    ∃ M > 0, ∀ ⦃f c A⦄, LogSlice f c C a A L → Control f M := by
  let M := max 1 (max (firstPrice C a L 8) (incrementPrice C a L 8))
  have hm : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  have hi : incrementPrice C a L 8 ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨M,hm,?_⟩
  intro f c A hf
  exact ⟨hm,profile_of_jet ((slice_first hf _).mono
      ((le_max_left _ _).trans (le_max_right _ _))),
    fun hξ hp => diff_profile hf hξ hp hi,
    fun hξ hp => diff_error hf hξ hp hi hm.le⟩

theorem short (hp : p ∈ Ioc 0 δ) (hδ : δ ≤ 1) : p ∈ Ioc 0 1 := ⟨hp.1,hp.2.trans hδ⟩

theorem Control.compare (h : Control f M) (hδ : δ ≤ 1) (hξ : ‖ξ‖ ≤ 1)
    (hp : p ∈ Ioc 0 δ) (hp' : p' ∈ Ioc 0 δ) (v : Velocity) :
    |diff ξ p f v - diff ξ p' f v| ≤ 2*M*δ * tail 8 v := by
  have ht := mul_nonneg h.pos.le (tail_pos 8 v).le
  refine (abs_sub_le _ (fderiv ℝ f v ξ) _).trans ?_
  rw [abs_sub_comm (fderiv ℝ f v ξ)]
  linarith only [h.error hξ (short hp hδ) v,h.error hξ (short hp' hδ) v,
    mul_le_mul_of_nonneg_left hp.2 ht,mul_le_mul_of_nonneg_left hp'.2 ht]

theorem Control.shift (h : Control f M) (hδ : δ ≤ 1) (hξ : ‖ξ‖ ≤ 1)
    (hp : p ∈ Ioc 0 δ) (hp' : p' ∈ Ioc 0 δ) (hx : ‖x‖ ≤ δ) (hy : ‖y‖ ≤ δ) (v : Velocity) :
    |diff ξ p f (v+x) - diff ξ p' f (v+y)| ≤ 4*M*δ := by
  have hm := h.pos
  have ho := hp.1.trans_le hp.2
  have hu := (h.step hξ (short hp hδ)).lip v (v+x)
  have hv := (h.step hξ (short hp' hδ)).lip v (v+y)
  rw [add_sub_cancel_left] at hu hv
  have hw := (h.compare hδ hξ hp hp' v).trans
    (mul_le_of_le_one_right (by positivity) (tail_one _ _))
  rw [abs_le] at hu hv hw ⊢
  constructor <;> linarith only [hu,hv,hw,
    mul_le_mul_of_nonneg_left hx hm.le,mul_le_mul_of_nonneg_left hy hm.le]

end Appendix.ClassicalUpgrade
end FengWangKac.Boltzmann

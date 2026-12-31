import FengWangKac.BoltzmannHSUzTransverse

/-! # From the local velocity Fisher integral to the angular integral on pairs -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Fisher.LocalCap
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized Appendix.Regularized.Transport

variable {v₀ v w x y z X Y Z U D' : Velocity} {e d : Direction} {f g : Velocity → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ η γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ}
variable {q p : Pair} {b : Angular} {W : Pair → ℝ} {S : Shell}

theorem Parameters.row (h : Parameters R K B T r E)
    (hf : PositiveDensity f) (hk : Expected volume (Relaxation.weight 2 f) K)
    (hb : Expected volume (fun w => f w^3) B) (hR : ‖v₀‖ ≤ R)
    (hδ : δ ≤ 1) (hv : v ∈ closedBall v₀ δ)
    (hi : Integrable (fun w => inside f v₀ δ r E (v,w))) :
    (r^2/4) * FisherAt f v ≤ ∫ w, inside f v₀ δ r E (v,w) := by
  let d := axis (logGradient f v)
  let G := suitable v d r E
  have hm := suitable_meas v d r E
  have hh : ‖v‖ ≤ R+1 := by
    have hv' := mem_closedBall.mp hv
    rw [dist_eq_norm] at hv'
    linarith only [norm_le_norm_sub_add v v₀,hv',hδ,hR]
  have he := h.mass hf hh d hk hb
  have hp := fisherAt_pos hf v
  have hs := hf.integrable.indicator hm
  calc
    _ = (r^2/2 * FisherAt f v) * (1/2) := by ring
    _ ≤ (r^2/2 * FisherAt f v) * ∫ w in G, f w :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = ∫ w, (r^2/2 * FisherAt f v) * G.indicator f w := by
      rw [integral_const_mul,integral_indicator hm]
    _ ≤ _ := by
      refine integral_mono (hs.const_mul _) hi fun w => ?_
      by_cases hw : w ∈ G
      · rw [indicator_of_mem hw,inside,indicator_of_mem
          (show (v,w) ∈ selector v₀ δ r E from ⟨hv,suitable_speed hw⟩)]
        have hc := transverse h.aperture.1.le hw
        simp only [FisherAt,product]
        linarith only [mul_le_mul_of_nonneg_left hc (mul_nonneg (hf.pos v).le (hf.pos w).le)]
      rw [indicator_of_notMem hw,mul_zero]
      exact inside_pos hf _ _ _ _ _

theorem Parameters.pair (h : Parameters R K B T r E)
    (hf : LogSlice f c C a A L) (hk : Expected volume (Relaxation.weight 2 f) K)
    (hb : Expected volume (fun w => f w^3) B) (hR : ‖v₀‖ ≤ R) (hδ : δ ≤ 1) :
    (r^2/4) * (∫ v in closedBall v₀ δ, FisherAt f v) ≤ ∫ p, inside f v₀ δ r E p := by
  have hi := inside_int hf v₀ δ r E
  have hs : MeasurableSet (closedBall v₀ δ) := measurableSet_closedBall
  rw [← integral_indicator hs,← integral_const_mul,Measure.volume_eq_prod,integral_prod _ hi]
  apply integral_mono_ae (((fisherAt_int hf).indicator hs).const_mul _) hi.integral_prod_left
  filter_upwards [hi.prod_right_ae] with v hv
  by_cases h' : v ∈ closedBall v₀ δ
  · rw [indicator_of_mem h']
    exact h.row hf.density hk hb hR hδ h' hv
  rw [indicator_of_notMem h',mul_zero]
  exact integral_nonneg fun w => inside_pos hf.density _ _ _ _ _

end Fisher.LocalCap
end FengWangKac.Boltzmann

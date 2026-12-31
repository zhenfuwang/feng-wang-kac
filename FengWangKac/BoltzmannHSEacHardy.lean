import FengWangKac.BoltzmannHSEacWeights

/-! # Hardy comparison with a separate center at every radius -/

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


namespace Nested.Endpoint
variable {H J G P Q V W' I k ι : ℝ}

variable {n i j : ℕ} {θ α μ e₀ R₀ : ℝ}
variable {F G' : Velocity → ℝ → ℝ} {ξ : ℕ → Velocity}

open Clipped

def price (P : ℝ) := 2^P/(3*slack P) * (3*(slack P)⁻¹)

theorem mass_point (hf : LogSlice f c C a A L) (hp : 1 < P) (hu : 2*P < 3)
    (x : Velocity) (hr : 0 < r) (α : ℝ) :
    series f (2+α) x r ≤ price P * potential (FisherAt f) α (P-1) x r := by
  let J := ∫ v, weighted (FisherAt f) x (P-1) r v
  have hm := slack_pos hu
  have hh := Expected.sum (u := bill f P r x)
    (b := fun _ => (slack P)⁻¹ * J) Finset.univ
    (fun i _ => bill_expected hf hp hu hr x i le_rfl)
  have he := hh.scale (by positivity : 0 ≤ 2^P/(3*slack P) * r^(2*P))
  rw [series,powerAt,← integral_indicator measurableSet_closedBall]
  have hi := (integral_mono (hf.density.integrable.indicator measurableSet_closedBall)
    he.integrable (localized hf hr hp hu x)).trans he.le
  refine (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ r^(-(2+α)))).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,potential,price,
    show 2*(P-1)-α = -(2+α)+2*P by ring, Real.rpow_add hr]
  unfold J
  push_cast
  ring

theorem mass_stack (hα : 0 < α) (hu : α < 1) :
    ∃ N > (0:ℝ), ∀ ⦃c C a A L : ℝ⦄ ⦃f : Velocity → ℝ⦄ ⦃m J K : ℝ⦄ ⦃n : ℕ⦄, 0 ≤ m →
      LogSlice f c C a A L → Radii (FisherAt f) m α J → Stack (series (FisherAt f) α) m n K →
        Stack (series f (2+α)) m n (N*K) := by
  let P := 1+(1+α)/4
  have hp : 1 < P := by unfold P; linarith
  have hx : 2*P < 3 := by unfold P; linarith
  have hy : α < 2*(P-1) := by unfold P; linarith
  have ht := slack_pos hx
  have hz : 0 < price P := by unfold price; positivity
  obtain ⟨N,hN,he⟩ := potential_stack hα (sub_pos.mpr hp) hy
  refine ⟨price P*N,by positivity,?_⟩
  intro c C a A L f m J K n hm hf hi hk s hs ξ hξ
  have hg := he hm (fisherAt_pos hf.density) (fisherAt_int hf) hi hk
  refine (Finset.sum_le_sum fun i (_ : i ∈ Finset.range n) =>
    mass_point hf hp hx (ξ i) (scale_pos hs i) α).trans ?_
  rw [← Finset.mul_sum,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hg s hs ξ hξ) hz.le

end Nested.Endpoint
end Fisher.LocalCap
end FengWangKac.Boltzmann

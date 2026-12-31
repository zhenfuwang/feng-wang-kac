import FengWangKac.BoltzmannHSEacEstimate

/-! # A common estimate after selecting arbitrary centers -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Fisher.LocalCap
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized Appendix.Regularized.Transport

variable {v₀ v w x y z X Y Z U D' : Velocity} {d : ℝ} {f g : Velocity → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ η γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ}
variable {q p : Pair} {b : Angular} {W : Pair → ℝ} {S : Shell}


namespace Nested.Endpoint
variable {H J G P Q V W' I k ι : ℝ}

variable {n i j : ℕ} {θ α μ e₀ R₀ : ℝ}
variable {F G' : Velocity → ℝ → ℝ} {ξ : ℕ → Velocity}

theorem score_sum (hb : b.Folded) (hα : 0 < α) (hu : α < 1)
    (hH : 0 < H) (K : ℝ) :
    ∃ R > (0:ℝ), ∀ ⦃γ c C a A L : ℝ⦄ ⦃f : Velocity → ℝ⦄, VerySoft γ →
      LogSlice f c C a A L → ∀ s > (0:ℝ), ∀ n,
        (∑ i ∈ Finset.range n, score b γ f hb hH K α (scale s i)) ≤
          R*(1+Center.diss b γ f) := by
  have hd : 0 < 1/(4*H) := by positivity
  have h₁ := offset_pos (sub_pos.mpr hu)
  have h₂ := offset_pos hα
  let N := 1/offset (1-α) + |K| * ((1/(4*H))^(-α)/offset α)
  have hN : 0 ≤ N := by unfold N; positivity
  refine ⟨1+N,by positivity,?_⟩
  intro γ c C a A L f hγ hf s hs n
  simp only [score,dif_pos (scale_pos hs _),Finset.sum_add_distrib]
  refine (add_le_add (base_sum (abs_nonneg K) hα hu hd hs n)
    (window_sum hf hb hγ hs hH n)).trans ?_
  change N + Center.diss b γ f ≤ _
  linarith only [mul_nonneg hN (Center.diss_nonneg b γ hf.density)]

theorem stack_step (hb : b.Folded) (hH : 0 < H) (hG : 0 < G) (hQ : 0 < Q)
    (hi : Stack (series f (2+α)) m n J)
    (hk : ∀ s > (0:ℝ), (∑ i ∈ Finset.range n, score b γ f hb hH K α (scale s i)) ≤ P)
    (h : ∀ x, ‖x‖ ≤ m → ∀ s > (0:ℝ),
        series (FisherAt f) α x s ≤ Q *
          (H*score b γ f hb hH K α s +
            (series f (2+α) x s + series f (2+α) x (G*(H*s)))/H)) :
    Stack (series (FisherAt f) α) m n (Q*(H*P+(J+J)/H)) := by
  intro s hs ξ hξ
  refine (Finset.sum_le_sum fun i (_ : i ∈ Finset.range n) =>
    h (ξ i) (hξ i) (scale s i) (scale_pos hs i)).trans ?_
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum,
    ← Finset.sum_div,Finset.sum_add_distrib]
  simp_rw [← scale_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left (hk s hs) hH.le)
    (div_le_div_of_nonneg_right (add_le_add (hi s hs ξ hξ)
      (hi _ (mul_pos hG (mul_pos hH hs)) ξ hξ)) hH.le)) hQ.le

end Nested.Endpoint
end Fisher.LocalCap
end FengWangKac.Boltzmann

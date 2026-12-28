import FengWangKac.BoltzmannContinuationAverages

/-! # A reflected moment inequality with second-order angular cancellation -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ : ℝ}
variable {f g ψ : Velocity → ℝ} {v w z : Velocity}
variable {P : Velocity →L[ℝ] Velocity →L[ℝ] ℝ}
variable {ι : Type*} {b : Angular} {β : ℝ → ℝ}
variable {u q : ℝ → Velocity → ℝ} {h : Velocity → ℝ}
variable {x y p : Velocity} {L' C' A' a' c' K' α θ Λ U : ℝ}
variable {seq seq' : ℕ → Velocity → ℝ} {H : ℝ → ℝ} {times : ℕ → ℝ}
variable {n k j : ℕ} {p₀ p₁ p₂ : Pair} {σ : Direction} {W : Rate} {e : Direction}
variable {X Y x₀ x₁ x₂ y₀ y₁ y₂ z₀ z₁ s₀ s₁ m q₀ a₀ b₀ d₀ : ℝ} {x₃ : Spin}
variable {F G : Pair → ℝ} {H₀ : Event → ℝ} {S : Set Velocity} {μ : Measure Velocity}

theorem split_outgoing (p₀ : Pair) (σ : Direction) :
    total (outgoing p₀ σ) = total p₀ := by rw [total_eq,total_eq,energy_outgoing]

theorem mirror_bound (n : ℕ) (p₀ : Pair) (σ : Direction) :
    mirrorSum (pairSum (power (n+2))) p₀ σ ≤
      2 * curvature n * (total p₀)^n * (Relaxation.kick p₀ σ/2)^2 := by
  have ht := split_outgoing p₀ σ
  have ht' := split_outgoing p₀ (mirror (incoming p₀) σ)
  have hf := split_pair ht (Relaxation.forward p₀ σ)
  have hb := split_pair ht' ((Relaxation.backward p₀ σ).trans (sub_eq_add_neg _ _))
  rw [neg_div,← sub_eq_add_neg,sub_neg_eq_add] at hb
  have hp := within_total ht
  have hq := within_total ht'
  rw [hf.1,hf.2] at hp
  rw [hb.1,hb.2] at hq
  simp only [mirrorSum,pairSum,power_eq,hf.1,hf.2,hb.1,hb.2]
  exact two_powers n (linearEnergy_pos _).le (linearEnergy_pos _).le
    (abs_cosine p₀ σ) hp.1 hq.1 hp.2 hq.2

def price (n : ℕ) := 2 * curvature n * 2^n

theorem price_pos (n : ℕ) : 0 < price n := by
  have := curvature_pos n
  unfold price
  positivity

theorem large_side (h : Relaxation.Order p₀ X Y) (n : ℕ) (σ : Direction) :
    mirrorSum (pairSum (power (n+2))) p₀ σ ≤
      price n * X^(2*(n+1)) * speed p₀^2 * width p₀ σ := by
  have hw := width_nonneg p₀ σ
  have hy := pow_le_pow_left₀ h.small.le h.le 2
  have hc := curvature_pos n
  have hs : total p₀ ≤ 2*X^2 := by linarith only [h.total,hy]
  have ht := pow_le_pow_left₀ (total_pos _).le hs n
  have hk : (Relaxation.kick p₀ σ/2)^2 ≤ speed p₀^2 * X^2 * width p₀ σ := by
    linarith only [h.transverse σ,mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hy (sq_nonneg (speed p₀))) hw]
  refine (mirror_bound n p₀ σ).trans ((mul_le_mul
    (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 2*curvature n)) hk
      (sq_nonneg _) (by positivity)).trans_eq ?_)
  rw [mul_pow,price,pow_mul X 2,pow_succ (X^2) n]
  ring

end Continuation

end FengWangKac.Boltzmann

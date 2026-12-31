import FengWangKac.BoltzmannFifthRadial

/-! # An angular drift estimate with a coercive moment of order five plus gamma -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Late
open JointEntropyPair Sharp Sums InformationTheory LongTime Relaxation Appendix

variable {n k m : ℕ} {i j : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {p : Pair} {σ : Direction} {V : Configuration n} {F G : Configuration n → ℝ}
variable {x y z h X Y S I : ℝ} {Z : ∀ n, ℝ → State n}
variable {μ : Measure Velocity} {seq : ℕ → Velocity → ℝ} {φ : ℕ → ℕ}
variable {ξ η : Velocity} {ρ κ : ℝ} {ι : Type*}

theorem ordered (hγ : VerySoft γ) (h : Relaxation.Order p X Y) (σ : Direction) :
    speed p ^ γ * mirrorSum (pairSum fifth) p σ ≤
      price γ X Y (speed p) * width p σ := by
  have hw := width_nonneg p σ
  have hr := Real.rpow_nonneg (speed_nonneg p) γ
  rcases le_total (8*Y) X with hx|hx
  · refine (mul_le_mul_of_nonneg_left (fifth_negative h hx σ) hr).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (price_large hγ h.large h.small.le h.le (h.speed_pos hx) h.speed_le) hw
  refine (mul_le_mul_of_nonneg_left (fifth_upper h σ) hr).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (price_small hγ h.lower h.le hx (speed_nonneg p)) hw)
  ring

def cost (γ : ℝ) (p : Pair) := price γ (bracket p.1) (bracket p.2) (speed p)

theorem paired (hγ : VerySoft γ) (p : Pair) (σ : Direction) :
    speed p ^ γ * mirrorSum (pairSum fifth) p σ ≤ cost γ p * width p σ := by
  unfold cost
  rcases le_total (bracket p.2) (bracket p.1) with h|h
  · exact ordered hγ ⟨h,Or.inl ⟨rfl,rfl⟩⟩ σ
  rw [price_swap]
  exact ordered hγ ⟨h,Or.inr ⟨rfl,rfl⟩⟩ σ

theorem full_pair (hγ : VerySoft γ) (b : Angular) (p : Pair) (σ : Direction) :
    full b γ (p,σ) * mirrorSum (pairSum fifth) p σ ≤
      cost γ p * secondWeight b (cosine p σ) := by
  have he : full b γ (p,σ) = speed p ^ γ * b (cosine p σ) := by
    by_cases hs : speed p = 0
    · have hn : γ ≠ 0 := by linarith only [hγ.2]
      simp [full,isotropic,hs,Real.zero_rpow hn]
    exact full_eq hs b γ σ
  rw [he,secondWeight]
  have hh := mul_le_mul_of_nonneg_right (paired hγ p σ) (b.nonneg (cosine p σ))
  unfold width at hh
  linarith only [hh]

end Late
end FengWangKac.Boltzmann

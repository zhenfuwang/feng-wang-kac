import FengWangKac.BoltzmannContinuationCut

/-! # Moment production at the full noncutoff kernel under an L3 bound -/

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

def rate (b : Angular) (γ : ℝ) (n : ℕ) (f : Velocity → ℝ) :=
  ∫ v, power n v * softQ b γ f v

theorem rate_bound (hf : LogSlice f c C a A L) (hb : b.Folded) (hγ : VerySoft γ)
    (hB : Expected volume (fun w => f w^3) B) (n : ℕ) :
    rate b γ (n+2) f ≤ slopeCost b γ n B (moment 2 f) * moment (2*(n+1)) f := by
  have hm := major_mean hf hγ hB b n
  have hi := (Relaxation.cover hb γ).integral_tendsto_of_countably_generated hm.integrable
  have hh := le_of_tendsto_of_tendsto ((power_cut_limit (n+2) hf hb hγ).const_mul 4) hi
    ((eventually_good_cut hb).mono fun _ h => cut_integral hf hγ h hm.integrable)
  exact le_of_mul_le_mul_left (hh.trans hm.le) (by norm_num : (0:ℝ) < 4)

theorem initial_rate (hu : LogSolution b γ u T c C a A L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (ht : t ∈ Icc 0 T) (n : ℕ) :
    rate b γ (n+2) (u t) ≤ slopeCost b γ n (Fisher.cubicCap (u 0)) (moment 2 (u 0)) *
      moment (2*(n+1)) (u t) := by
  have hf := hu.slice _ ht
  have h := rate_bound hf hb.folded hγ (Fisher.regular_cubic hu hb hγ hg hd ht) n
  rwa [energy_conserved hf hu.initial (LongTime.moments hu hb.folded hγ ht)] at h

end Continuation

end FengWangKac.Boltzmann

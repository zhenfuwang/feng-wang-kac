import FengWangKac.BoltzmannWindowMassScale
import FengWangKac.BoltzmannCriticalTracePressure

/-! # Summing the truncated loss over larger controlled radii -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace WindowMass
open RightPeak Partial.Smoothing
open Superlevel
open Appendix.Regularized Fisher.LocalCap Comparison
open Superlevel (gate)
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {H Z : ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y h j τ₀ s₀ t₀ : ℝ} {V : Spin} {F G J : Event → ℝ}
variable {B₂ B₃ Bₙ H₀ C₀ L₀ D₀ U₀ K₀ K₁ K₂ m₀ ℓ a₀ a₁ a₂ δ₀ ρ₀ τ₁ μ₀ Λ₀ : ℝ}
variable {k p q : ℕ}
variable {R₀ R₁ C₁ d₀ d₁ z₀ z₁ Y₀ Y₁ P₀ P₁ N₀ N₁ b₀ b₁ t₁ : ℝ}
variable {T₀ T₁ t₂ ρ₁ C₂ κ : ℝ} {H₁ H₂ : ℝ → ℝ}
variable {r₀ R₂ : ℝ} {P₂ : Powers γ ν₀ A}
open Partial
variable {θ p₀ c₀ d₂ L₁ : ℝ} {Z₀ : ℝ → ℝ}
variable {P Q W₀ G₀ F₀ D₁ A₀ V₀ a₀' k₀ k₁ e₀ e₁ R₃ Q₀ m₁ μ τ₂ ζ : ℝ}
open BalanceTail
variable {z₃ E₀ W₁ N₀ G₁ P₃ P₄ : ℝ}
open CriticalTail (Ready)
variable {J₁ : Spin} {j₁ : ℕ} {a₃ a₄ a₅ h₀ χ₀ ι E₁ N₂ : ℝ}

open LocalMass LocalMass.Interior LocalMass.Kato

theorem Small.ball (h : Small f κ j δ d) (hf : Density f) (hj : 1 ≤ j) (x : Velocity) :
    (∫ y in closedBall x d, f y) ≤ δ*d^κ :=
  (le_mul_of_one_le_left (integral_nonneg hf.nonneg)
    (one_le_pow₀ (Real.one_le_rpow (bracket_ge_one x) (zero_le_one.trans hj)))).trans (h x)

theorem truncate (hf : Density f) (hγ : VerySoft γ) (hr : 0 < r) (hd : 0 < d)
    (hh : r ≤ d) (x : Velocity) : pressure f d (-γ) x ≤ r^γ := by
  have hk : 0 < -γ := by linarith only [hγ.2]
  have hi := integral_mono (cut_int hf hk hd x) (hf.integrable.const_mul (r^(- -γ))) (fun v =>
    cut_inside hf hk hr (hh.trans (le_max_left _ _)))
  rw [integral_const_mul,hf.mass,mul_one,neg_neg] at hi
  exact hi

theorem truncated (hf : Density f) (hγ : VerySoft γ) (hk : γ + κ = -ν₀)
    (hj : 1 ≤ j) (hC : 0 < C) (hp : C*(2:ℝ)^(-ν₀) + δ*2^κ ≤ C)
    (hr : 0 < r) (hd : 0 < d) (hh : ∀ a ∈ Icc d r, Small f κ j δ a) (x : Velocity) :
    pressure f d (-γ) x ≤ (r/2)^γ + C*d^(-ν₀) := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (r/d) (by norm_num : (1:ℝ) < 2)
  have he := ((div_lt_iff₀ hd).mp hn).le
  clear hn
  induction n generalizing d with
  | zero =>
    rw [pow_zero,one_mul] at he
    exact (truncate hf hγ (half_pos hr) hd (by linarith) _).trans
      (le_add_of_nonneg_right (by positivity))
  | succ n ih =>
    rcases le_total r (2*d) with hs|hs
    · exact (truncate hf hγ (half_pos hr) hd (by linarith) _).trans
        (le_add_of_nonneg_right (by positivity))
    have hl : d ≤ 2*d := by linarith
    have hz := ih (d := 2*d) (by positivity)
      (fun a ha => hh a ⟨hl.trans ha.1,ha.2⟩)
      (by rwa [pow_succ,mul_assoc] at he)
    have hi := CriticalTrace.increment hf (show 0 < -γ by linarith only [hγ.2]) hd x
    rw [neg_neg] at hi
    refine hi.trans ((add_le_add hz
      (mul_le_mul_of_nonneg_left ((hh _ ⟨hl,hs⟩).ball hf hj x)
        (by positivity : 0 ≤ d^γ))).trans ?_)
    have ha : d^γ * d^κ = d^(-ν₀) := by rw [← Real.rpow_add hd,hk]
    rw [Real.mul_rpow (by norm_num) hd.le,Real.mul_rpow (by norm_num) hd.le]
    linarith only [mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ d^(-ν₀)),
      congrArg (fun z => δ*(2:ℝ)^κ*z) ha]

end WindowMass
end FengWangKac.Boltzmann.Continuation.Viscosity

import FengWangKac.BoltzmannSharpPeakReturn

/-! # Damping at full strength, uniformly in the velocity of the maximum -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Partial
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}
variable {b' b₁ b₂ : Angular} {γ₀ γ₁ γ₂ k k' m h X Y P Q N G Z V σ d₀ p q τ₀ η₀ : ℝ}
namespace SharpPeak
open Fisher.LocalCap Nested.Endpoint.Polynomial
open Viscosity
variable {I J W E U₀ H₀ D₀ R₀ t t₀ t₁ α₀ p₀ q₀ γ₃ Λ : ℝ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f} {i m₀ : ℕ}

theorem trade (H : Law γ₀ ν₀ σ k) (F : Band ν₀ R U j)
    (h : Cuts K B R U₀) (hb : PowerAngles b β ν₀ (π/2) l D) (ho : Dominates b b' Y)
    (hγ : VerySoft γ) (hf : LogSlice f c C a A L)
    (hm : ∀ w, f w ≤ f v) (hk : Expected volume (Relaxation.weight 2 f) K)
    (hB : Expected volume (fun w => f w^3) B)
    (hP : 0 < P) (hJ : 0 ≤ J) (hv : 1 ≤ f v)
    (hg : ∀ r, 0 < r → r ≤ 1 → bracket v^(j*3) * Morrey.mass v r f ≤ P*J*r^(2+ν₀))
    (hw : 0 < W) (hc : W ≤ drain R l ν₀ * U^ν₀) :
    2*softQ b' γ f v ≤ 4*(f v*loss γ f v)*Y +
      W * f v * (fee R U P * J * (f v)^(σ*k)) - W * f v * (f v)^(ν₀*k) := by
  have hp := hf.density.pos v
  have hx := bracket_pos v
  have hd := drain_pos h.radius hb.lower_pos ν₀
  have hu := F.pos
  have hr := fee_pos h.radius hu hP
  have ha := damping_pos h.radius
  let r := (f v)^(-k)/(U*bracket v^j)
  have hs : 0 < r := by unfold r; positivity
  by_cases hh : 64*R*Morrey.mass v (Morrey.span R*bracket v*r) f ≤ f v*r^3
  · have ht := collision ho hb hγ hf hs (F.geometry (bracket_ge_one v) hv H.exponent).1
      (show 0 ≤ damping R * f v / bracket v^3 by positivity)
      (fun s hs' => Morrey.drift_bound h hγ hs' hf.density hf.continuous hm hk hB hs hh)
    have h₁ : W*(f v)^(ν₀*k) ≤ drain R l ν₀ * (r^(-ν₀)/bracket v^3) := by
      refine (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (f v)^(ν₀*k))).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (F.coercive (bracket_ge_one v) hp) hd.le
    have h₂ : 0 ≤ W * f v * (fee R U P * J * (f v)^(σ*k)) := by positivity
    unfold drain at h₁
    rw [div_eq_mul_inv] at h₁ ht
    linarith only [h₂,ht,mul_le_mul_of_nonneg_left h₁ hp.le]
  have ht := recoil H F h.radius hv hP hJ hg (le_of_not_ge hh)
  linarith only [upper ho hb hγ hf hm,mul_le_mul_of_nonneg_left ht (mul_pos hw hp).le]

end SharpPeak
end FengWangKac.Boltzmann.Continuation.Partial

import FengWangKac.BoltzmannThermalCoolingWeight

/-! # Uniform weighted mass at the scale of an angular band -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace BalanceTail.Cooling
open ThermalTail
open HighTail (index index_mem)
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
open Relaxation
variable {u₀ : ℝ → Velocity → ℝ} {a₃ C₃ a₄ B₀ B₁ M₀ M₁ T₂ L₂ U₁ χ₀ : ℝ}
open Partial.SharpPeak
variable {m₂ j₀ n₀ n₁ : ℕ} {u₁ : ℝ → Velocity → ℝ}
variable {d₃ d₄ d₅ r₁ r₂ τ₃ t₃ V₁ V₂ : ℝ}

def factor (n : ℕ) (B X : ℝ) := 128*(π*4/3+X) + 2^n*B

theorem density (hf : LogSlice f c C a A L) : Density f :=
  ⟨hf.continuous.measurable,fun v => (hf.density.pos v).le,
    hf.density.integrable,hf.density.mass⟩

theorem weighted_mass (hf : LogSlice f c C a A L) (hP : 0 < P) (hX : 0 < X)
    (hd : Decay f P X) (hB : 0 ≤ B) (hw : Expected volume (Relaxation.weight n f) B)
    (hn : n = j₀*(n₀+1)) (ha : α ≤ (3-3/P-α)*n₀)
    (v : Velocity) (hr : 0 < r) (hr' : r ≤ 1) :
    bracket v^j₀ * Morrey.mass v r f ≤ factor n B X * r^α := by
  have h₁ := CapMass.peak_ball (density hf) hr v
  have h₂ := hd.growth (density hf) hP r hr hr.le hr'
  have hu : Morrey.mass v r f ≤ 128*(π*4/3+X)*r^(3-3/P) := by
    rw [Morrey.mass,Morrey.localPart,integral_indicator measurableSet_closedBall,mul_assoc]
    exact h₁.trans (mul_le_mul_of_nonneg_left h₂ (by norm_num))
  have hz := bracket_pos v
  have hm : 0 ≤ Morrey.mass v r f := integral_nonneg (Morrey.local_nonneg hf.density v r)
  exact interpolate (z := bracket v^j₀) (K := 128*(π*4/3+X)) (B := 2^n*B) hr hr' (by positivity) hm (by positivity) (by positivity) ha hu
    (by rw [← pow_mul,← hn]; exact moment_mass hf hr' hw v)

theorem slack (hp : 3 < P) (hk : 0 < k₀) (hk' : 3*k₀ < P) :
    ∃ α > (0:ℝ), ∃ n₀ : ℕ, α ≤ (3-3/P-α)*n₀ ∧ -k₀*α < 1-3*k₀ := by
  have hp' : 0 < P := by linarith only [hp]
  have ha : 0 < 3-3/P := sub_pos.mpr ((div_lt_iff₀ hp').mpr (by linarith only [hp]))
  have hb : (3*k₀-1)/k₀ < 3-3/P := by
    rw [div_lt_iff₀ hk,sub_mul,div_mul_eq_mul_div]
    linarith only [(div_lt_one hp').mpr hk']
  obtain ⟨α,hα,hα'⟩ := exists_between (max_lt ha hb)
  have hz := sub_pos.mpr hα'
  obtain ⟨n,hn⟩ := exists_nat_gt (α/(3-3/P-α))
  exact ⟨α,(max_lt_iff.mp hα).1,n,((div_lt_iff₀' hz).mp hn).le,
    by linarith only [(div_lt_iff₀ hk).mp (max_lt_iff.mp hα).2]⟩

end BalanceTail.Cooling
end FengWangKac.Boltzmann.Continuation.Viscosity

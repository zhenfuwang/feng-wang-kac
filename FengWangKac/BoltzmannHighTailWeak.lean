import FengWangKac.BoltzmannHighTailEndpoint

/-! # Summing a superlevel distribution bound above a variable cutoff -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace HighTail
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

/-- The distribution-function estimate is only required above M. -/
def Weak (f : Velocity → ℝ) (p₀ M K : ℝ) : Prop :=
  ∀ L ≥ M, L^p₀*Superlevel.size L f ≤ K

def coeff (θ p₀ : ℝ) := (1-(2:ℝ)^(1-p₀*θ))⁻¹

theorem of_size (hM : 0 < M) (hθ : 0 < θ) (h : M^p₀*Superlevel.size M f ≤ K) :
    M*(Superlevel.size M f)^θ ≤ M^(1-p₀*θ)*K^θ := by
  have hn := size_nn M f
  have hu := (le_div_iff₀' (by positivity : 0 < M^p₀)).mpr h
  refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hn hu hθ.le) hM.le).trans_eq ?_
  have hK := (mul_nonneg (Real.rpow_nonneg hM.le _) hn).trans h
  rw [Real.div_rpow hK (by positivity),← Real.rpow_mul hM.le,
    Real.rpow_sub hM,Real.rpow_one]
  ring

theorem Weak.lorentz (h : Weak f p₀ M K) (hM : 0 < M) (hθ : 0 < θ) (hp : 1 < p₀*θ) :
    Lorentz f θ M (coeff θ p₀*(M^(1-p₀*θ)*K^θ)) := by
  intro n
  have hK := (mul_nonneg (Real.rpow_nonneg hM.le _) (size_nn _ _)).trans (h M le_rfl)
  have he : (2:ℝ)^(1-p₀*θ) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have h₀ := summable_geometric_of_lt_one (by positivity) he
  have h₁ := h₀.sum_le_tsum (Finset.range n) (fun _ _ => by positivity)
  rw [tsum_geometric_of_lt_one (by positivity) he] at h₁
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h₁
    (by positivity : 0 ≤ M^(1-p₀*θ)*K^θ))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have hi : M ≤ 2^i*M := le_mul_of_one_le_left hM.le (one_le_pow₀ (by norm_num))
  refine (of_size (hM.trans_le hi) hθ (h _ hi)).trans_eq ?_
  rw [Real.mul_rpow (by positivity) hM.le,← Real.rpow_natCast_mul (by norm_num),
    ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),mul_comm (i:ℝ),mul_assoc]

theorem scaling (he : γ+2 = -A) (hC : 0 < C) (hr : 0 < r) (hK : 0 < K)
    (p₀ : ℝ) :
    coeff (index γ) p₀*((C/r)^(1-p₀*index γ)*(K*r^(3-p₀))^(index γ)) =
      coeff (index γ) p₀*(C^(1-p₀*index γ)*K^(index γ))*r^(-A) := by
  rw [Real.div_rpow hC.le hr.le,Real.mul_rpow hK.le (by positivity),← Real.rpow_mul hr.le]
  have hu : -A = (3-p₀)*index γ - (1-p₀*index γ) := by
    unfold index
    linarith only [he]
  rw [hu,Real.rpow_sub hr ((3-p₀)*index γ) (1-p₀*index γ)]
  ring

end HighTail
end FengWangKac.Boltzmann.Continuation.Viscosity

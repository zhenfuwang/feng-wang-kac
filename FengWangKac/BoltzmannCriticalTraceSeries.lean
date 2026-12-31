import FengWangKac.BoltzmannCriticalTraceNecessary

/-! # Summable powers bound all successive pressure increments -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace CriticalTrace
open LocalMass LocalMass.Interior CapMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ₀ γ' W : ℝ}
variable {z y h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
open Partial
variable {b' : Angular} {γ₂ τ₁ Y₀ Z₀ j₀ : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {F₁ G₁ : Ω → ℝ}
variable {p₁ p₂ α₁ θ₁ J₁ K₁ M₁ q₁ h δ₁ z₁ z₂ : ℝ} {Z₁ : ℝ → ℝ}
variable {χ η₁ a₁ ℓ z₀' X₁ J₂ θ₂ ι₁ ι₂ P₁ : ℝ} {ξ₁ : Velocity}
open Partial.Smoothing
variable {π₁ : CapMass.Powers κ ν₀ j}
variable {P₃ : ℕ → ℝ} {d₂ b₁ V W₁ E Q Y₁ K₂ L₀ L₁ : ℝ}
open LocalMass.Kato
open LocalMass.Kato.InteriorTrace
open MassTime (radius_pos radius_one twice)
variable {W₂ : ℕ → ℝ} {N₂ : ℕ}

def index (m : ℝ) := 1+m⁻¹

theorem index_gt (hm : 0 < m) : 1 < index m :=
  lt_add_of_pos_right _ (inv_pos.mpr hm)

theorem payment (hm : 0 < m) (he : 0 < ε) (hb : 0 < B)
    (hw : ε/B^m ≤ W) : W ≤ B * (ε^m⁻¹)⁻¹ * W^(index m) := by
  have hp := (div_pos he (Real.rpow_pos_of_pos hb m)).trans_le hw
  have hh := Real.rpow_le_rpow (by positivity) hw (inv_pos.mpr hm).le
  rw [Real.div_rpow he.le (by positivity),Real.rpow_rpow_inv hb.le hm.ne'] at hh
  have ht := (div_le_iff₀' hb).mp hh
  rw [index,Real.rpow_add hp,Real.rpow_one]
  have hx := mul_le_mul_of_nonneg_right ht hp.le
  rw [show B * (ε ^ m⁻¹)⁻¹ * (W * W ^ m⁻¹) =
    (B * W ^ m⁻¹ * W) / ε^m⁻¹ by ring]
  exact (le_div_iff₀' (by positivity)).mpr hx

theorem inflated (κ : ℝ) (hm : 0 < m) (he : 0 < ε) (hw : ∀ i, 0 ≤ W₂ i)
    (hl : ∀ i, ε / (totalBound κ W₂ i)^m ≤ W₂ i) (N : ℕ) :
    totalBound κ W₂ N ≤ exp ((128*2^κ * (ε^m⁻¹)⁻¹) *
      initialSum (fun i => W₂ i ^ index m) N) := by
  induction N with
  | zero => simp [totalBound,initialSum]
  | succ i ih =>
    let B := totalBound κ W₂ i
    let a := 128*2^κ * (ε^m⁻¹)⁻¹
    have hp : 0 < B := one_pos.trans_le (totalBound_one _ hw i)
    have hh := mul_le_mul_of_nonneg_left (payment hm he hp (hl i))
      (by positivity : (0:ℝ) ≤ 128*2^κ)
    have hj : totalBound κ W₂ (i+1) ≤ B*(a*W₂ i ^ index m+1) := by
      rw [show totalBound κ W₂ (i+1) = B+128*2^κ*W₂ i by
        unfold B totalBound initialSum; rw [Finset.sum_range_succ]; ring]
      unfold a
      linarith only [hh]
    refine hj.trans ((mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hp.le).trans ?_)
    refine (mul_le_mul_of_nonneg_right ih (exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]
    unfold a initialSum
    rw [Finset.sum_range_succ,mul_add]

end CriticalTrace
end FengWangKac.Boltzmann.Continuation.Viscosity

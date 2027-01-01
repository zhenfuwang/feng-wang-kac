import FengWangKac.BoltzmannCriticalStabilitySetup

/-! # A summable outer integral from critical growth on larger balls -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace LocalMass.Kato.InteriorTrace
open Frozen Fisher.LocalCap

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {Q N₀ R₀' H₀ θ₀' ξ₀ V E E₀ F₁ G₀ U₀ : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
variable {L₀ A₁ J₀ P₁ Y₀ b₁ u₀ H₁ H₂ H₃ δ₁ : ℝ}
variable {d₂ d₃ j₁ k₁ μ₁ μ₂ e₁ e₂ e₃ p₁ p₂ p₃ z₁ z₂ r₁ : ℝ}
namespace FarDecay
open LogMorrey
open Frozen.Portion
open LocalMass.Interior
variable {B₁ M₁ M₀ a₁ c₁ C₁ Z₁ W₀ W₁ b₂ k₂ N₁ K₁ H₅ τ₁ D₂ : ℝ} {q₀ : ℝ → Velocity → ℝ} {n₂ n₃ k' : ℕ}
open Relaxation
variable {N₂ N₃ U₂ δ₂ ε₂ ε₃ a₂ ι₀ ℓ₂ : ℝ} {n₄ n₅ : ℕ}
open CapMass
variable {q₁ : ℝ → Velocity → ℝ} {U₁ ε₁ c₂ C₂ a₃ L₂ V₁ δ₃ : ℝ}
variable {d₄ d₅ h₄ h₅ χ₀ p₄ K₂ L₁ L₂' G₂ G₁ Q₁ Q₂ A₂ E₂ Z₂ s₁ υ : ℝ}

def toll (B κ α : ℝ) := 128*B*Morrey.shells κ α + 2

theorem toll_pos (hB : 1 ≤ B) (hα : 0 < α) (κ : ℝ) : 0 < toll B κ α := by
  have hs := Morrey.shells_pos κ hα
  unfold toll
  positivity

theorem shell (hf : Density f) (hB : 1 ≤ B) (hk : 0 < κ) (hα : 0 < α)
    (hg : CapMass.Growth f a B κ) (hr : 0 < r) (ha : a ≤ r)
    (hn : 1 ≤ 2^n*r) (x : Velocity) :
    (∫ w in (closedBall x r)ᶜ, ‖x-w‖^(-(κ+α))*f w) ≤
      Morrey.shells κ α * (128*B) * r^(-α) + 1 := by
  have h₀ : -(κ+α) ≤ 0 := by linarith
  have h₁ : ∀ {r : ℝ}, 1 ≤ r →
      (∫ w in (closedBall x r)ᶜ, ‖x-w‖^(-(κ+α))*f w) ≤
        Morrey.shells κ α * (128*B) * r^(-α) + 1 := by
    intro r h
    have hi := potential_int hf (zero_lt_one.trans_le h) h₀ x
    have hs := Morrey.shells_pos κ hα
    refine le_add_of_nonneg_of_le (by positivity) ?_
    refine (integral_mono_ae hi hf.integrable.integrableOn ?_).trans
      ((setIntegral_le_integral hf.integrable (ae_of_all _ hf.nonneg)).trans_eq hf.mass)
    filter_upwards [ae_restrict_mem measurableSet_closedBall.compl] with w hw
    rw [mem_compl_iff,mem_closedBall,dist_comm,dist_eq_norm,not_le] at hw
    exact mul_le_of_le_one_left (hf.nonneg w)
      (Real.rpow_le_one_of_one_le_of_nonpos (h.trans hw.le) h₀)
  induction n generalizing r with
  | zero => exact h₁ (by simpa using hn)
  | succ n ih =>
    rcases le_total 1 r with h|h
    · exact h₁ h
    have hr' : 0 < 2*r := by positivity
    have hi := potential_int hf hr h₀ x
    have hj := potential_int hf hr' h₀ x
    have hb := hg.ball hf hB hk x
    have hr₂ : r ≤ 2*r := by linarith
    have ht := ih hr' (ha.trans hr₂) (by rwa [pow_succ,mul_assoc] at hn)
    have hm := hb (2*r) hr' (ha.trans hr₂)
    have ha' := (hf.integrable.indicator (show MeasurableSet (closedBall x (2*r)) from measurableSet_closedBall)).const_mul
      (r^(-(κ+α)))
    rw [← integral_indicator measurableSet_closedBall.compl]
    rw [← integral_indicator measurableSet_closedBall.compl] at ht
    rw [← Morrey.shells_step (by ring : -(κ+α)+κ = -α) hα hr (128*B),add_assoc]
    refine (integral_mono (hi.integrable_indicator measurableSet_closedBall.compl)
      (ha'.add (hj.integrable_indicator measurableSet_closedBall.compl)) ?_).trans ?_
    · intro w
      simp only [Pi.add_apply]
      by_cases hw : w ∈ closedBall x (2*r)
      · rw [indicator_of_mem hw,indicator_of_notMem (notMem_compl_iff.mpr hw),add_zero]
        by_cases hw' : w ∈ (closedBall x r)ᶜ
        · rw [indicator_of_mem hw']
          rw [mem_compl_iff,mem_closedBall,dist_comm,dist_eq_norm,not_le] at hw'
          exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hr hw'.le h₀) (hf.nonneg _)
        rw [indicator_of_notMem hw']
        exact mul_nonneg (by positivity) (hf.nonneg _)
      rw [indicator_of_notMem hw,indicator_of_mem (mem_compl hw),
        indicator_of_mem (mem_compl (fun h => hw (closedBall_subset_closedBall hr₂ h))),mul_zero,zero_add]
    simp only [Pi.add_apply]
    rw [integral_add ha' (hj.integrable_indicator measurableSet_closedBall.compl),
      integral_const_mul,integral_indicator measurableSet_closedBall]
    exact add_le_add (mul_le_mul_of_nonneg_left hm (by positivity)) ht

end FarDecay
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity

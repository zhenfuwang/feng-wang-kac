import FengWangKac.BoltzmannCriticalMissWide

/-! # Extending the time interval at the cost of a fixed cap factor -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LossWindow
open RightPeak Partial.Smoothing
open Superlevel
open Appendix.Regularized Fisher.LocalCap
open Comparison hiding remainder
open Superlevel (gate)
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {H Z : ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y j τ₀ s₀ t₀ : ℝ} {V : Spin} {F G J : Event → ℝ}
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
open CriticalTail
open HighTail (index index_mem)
variable {F₁ : ℝ → ℝ} {e W₂ D₂ a₃ X₁ H₃ ζ₀ : ℝ}
variable {J₀ J₁ H₄ H₅ M₀ ε₀ : ℝ}
open HighTail (Weak)
namespace Critical
open LocalMass.Kato.InteriorTrace.CriticalBand.Adaptive
variable {p₁ q₁ w₀ ε₁ ε₂ κ₀ η₀ η₁ z₂ d₃ A₁ B₀ D₃ r₁ r₂ ι₀ θ₀ : ℝ}

theorem short_of_le (hR : 0 < R) (hK : 0 < K) (hc : c ≤ log 2/(4*b.betaTwo*K))
    (hs : s ∈ Icc (t-c/R) t) :
    2*b.betaTwo*(∫ _y in Ioc s t, K*R) < log 2 := by
  rw [setIntegral_const,Real.volume_real_Ioc_of_le hs.2,smul_eq_mul]
  have hp := b.second_pos
  have h₁ : c ≤ log 2/(4*b.betaTwo*K) := hc
  have h₂ := (le_div_iff₀ (by positivity : 0 < 4*b.betaTwo*K)).mp h₁
  have h₃ := (le_div_iff₀ hR).mp (show t-s ≤ c/R by linarith only [hs.1])
  linarith only [log_pos (by norm_num : (1:ℝ) < 2),h₂,
    mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ b.betaTwo*K)]

theorem Wide.lasts (hl : S.Limit φ u) (hk : Prices γ Q (Fisher.information f) K)
    (hX : 1 ≤ X) (hM : 0 < M) (hR : R = frequency γ Q X M)
    (hd : 2 ≤ d) (ha : 0 < BalanceTail.exponent γ Q)
    (hc : c ≤ log 2/(4*b.betaTwo*(d*K))) (hD : D+c ≤ D*d^(BalanceTail.exponent γ Q))
    (hp : D*d^(BalanceTail.exponent γ Q)/R ≤ T)
    (h : Wide u γ Q X K T (D/X^(index γ)) M d) :
    Lasts u T M (X*M^(1-Q)) R c D := by
  have hx := one_pos.trans_le hX
  have hd' : 0 < d := by linarith
  have hdk := mul_pos hd' hk.positive
  have hr : 0 < R := hR.symm ▸ frequency_pos hx hM _ _
  have h₁ := current_edge hx hM γ Q T D
  rw [← hR] at h₁
  obtain ⟨h₀,t,ht,he,hx'⟩ := h
  rw [h₁] at he
  have hw : T-D*d^(BalanceTail.exponent γ Q)/R ≤ t-c/R := by
    have hw := div_le_div_of_nonneg_right hD hr.le
    rw [add_div] at hw
    linarith only [he,hw]
  have hs := (sub_nonneg.mpr hp).trans hw
  refine ⟨t,⟨he,ht.2⟩,hs,fun s hst => ?_⟩
  have hz := hs.trans hst.1
  have hh : CappedLoss.Majorant u γ (2*(M/2)) s t (fun _ => d*K*R) := by
    refine ⟨integrable_const _,Eventually.of_forall (fun _ => (mul_pos hdk hr).le),?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    have hy' : y ∈ Ico (0:ℝ) T := ⟨hz.trans hy.1.le,hy.2.trans_lt ht.2⟩
    have h₂ : edge T γ Q (D/X^(index γ)) (M/d) =
        T-D*d^(BalanceTail.exponent γ Q)/R := by
      rw [hR,edge,frequency,Real.div_rpow hM.le hd'.le]
      field_simp
    have hg := (h₀ y hy' (h₂.le.trans ((hw.trans hst.1).trans hy.1.le))).2
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),hR,frequency,mul_assoc]
    apply enlarge (hl.density _ hy'.1) (by linarith) hM
    intro x
    apply (hg x).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
      (div_le_self hM.le (by linarith)) ha.le) (mul_nonneg hk.positive.le (by positivity))
  have hf := HighTail.double hl hz (right_mem_Icc.mpr hst.2) (half_pos hM) hh
    (short_of_le hr hdk hc hst)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hf
  linarith only [hx',hf]

end Critical
end LossWindow
end FengWangKac.Boltzmann.Continuation.Viscosity

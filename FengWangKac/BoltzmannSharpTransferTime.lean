import FengWangKac.BoltzmannSharpTransferUniform

/-! # Uniform comparison with the kinetic time scale -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal Topology InnerProductSpace ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
open Fisher Fisher.Temporal JointEntropyPair Sharp Sums Appendix LongTime
open Appendix.ClassicalUpgrade

variable {c C a A L B K M R U T t s d δ ε τ γ l D ν₀ κ η ρ θ Λ H I : ℝ}
variable {f g h ψ ϕ : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n m r k j : ℕ} {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {W : Rate} {α q x y z F G r₀ : ℝ}
variable {X : Spin} {P : Spin × Velocity → ℝ} {p : Pair} {e : Event}
variable {Z Φ : ℝ → ℝ}
variable {J : ℝ} {W' : Rate} {E : Event → ℝ}

open ParticleFI ParticleFI.Marginal KacFisherPropagation
variable {seq : ℕ → Velocity → ℝ} {ρ₀ : ℝ}
variable {U₀ : ∀ k, ℝ → Configuration k → ℝ} {r₁ : ℕ → ℝ}
variable {P₀ Q₀ : Configuration k → ℝ} {Y : ∀ k, Configuration k → ℝ}
variable {F₁ : ℕ → Configuration k → ℝ} {i j₁ : Fin k}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {Λ₀ : DeFinetti Y I} {σ : Direction}
variable {P₁ : Configuration (k+1) → ℝ} {i₁ : Fin (k+1)} {V : Configuration k}

variable {Φ₁ Φ₂ Q Z₁ : ℝ → ℝ} {p₀ : Polynomial ℝ}
variable {A₀ : Mixture b γ f I U₀}
variable {τ₀ a₀ a₁ q₀ q₁ r₂ r₃ : ℝ}
variable {a₀' a₁' q₀' q₁' : Velocity → ℝ} {V₁ : ℝ → Velocity → ℝ}
variable {χ : ℝ → ℝ → ℝ}
variable {A₁ : Velocity → ℝ}

open Fluctuation

variable {K₀ K₁ L₁ B₁ E₁ : ℝ}
variable {D₀ : Parameters γ κ n} {D₁ : ℕ → Parameters γ κ n}
variable {B₂ E₂ : ℝ → ℝ} {X₁ : ℕ → ℝ → ℝ}
open Continuation.PairLimit
namespace SharpTransfer
variable {D₂ P₂ r₂' r₃' X₀ γ₀ α₀ A₂ Y₀ D₃ : ℝ}

theorem control (H : S.Limit φ u) (hs : 0 ≤ s) (hρ : 0 < ρ) (t : ℝ) :
    Control b γ u (fun _ => growth b γ f * ρ^(γ+2)) (fun _ => error b f * ρ^(γ+4)) s t := by
  obtain ⟨h₁,h₂⟩ := costs H
  refine ⟨integrableOn_const measure_Ioc_lt_top.ne,integrableOn_const measure_Ioc_lt_top.ne,?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  exact ⟨by positivity,by positivity,uniform H (hs.trans hr.1.le) hρ⟩

theorem scales (hd : 0 < d) (ha : 0 < A) (he : γ+2 = -A) :
    d*(d^(A⁻¹))^(γ+2) = 1 ∧ d*(d^(A⁻¹))^(γ+4) = d^(2/A) := by
  constructor
  · rw [← Real.rpow_mul hd.le,he,mul_neg,inv_mul_cancel₀ ha.ne',
      Real.rpow_neg_one,mul_inv_cancel₀ hd.ne']
  rw [← Real.rpow_mul hd.le,show 2/A = 1+A⁻¹*(γ+4) by
    field_simp
    linarith,Real.rpow_add hd,Real.rpow_one]

theorem stability (H : S.Limit φ u) (A₀ : Mixture b γ f I U₀)
    (ha : 0 < A) (he : γ+2 = -A)
    (hn : growth b γ f ≤ (n:ℝ)/2) (hs : 0 ≤ s) (ht : s < t) :
    mixtureGap A₀ u t ≤ 2^n *
      (mixtureGap A₀ u s + error b f * (t-s)^(2/A) * (1+I^2)) := by
  have hd := sub_pos.mpr ht
  obtain ⟨h₁,h₂⟩ := scales hd ha he
  have hc := control H hs (by positivity : 0 < (t-s)^(A⁻¹)) t
  have hi : (∫ _r in Ioc s t, growth b γ f * ((t-s)^(A⁻¹))^(γ+2)) ≤ (n:ℝ)/2 := by
    rw [setIntegral_const,Real.volume_real_Ioc_of_le ht.le,smul_eq_mul,mul_left_comm,h₁,mul_one]
    exact hn
  have hh := A₀.stability H hs ht.le hc n hi
  rwa [setIntegral_const,Real.volume_real_Ioc_of_le ht.le,smul_eq_mul,
    mul_left_comm (t-s),h₂] at hh

end SharpTransfer
end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison

import FengWangKac.BoltzmannArrivalSmall

/-! # A scale-independent amplification factor on every fixed forward cone -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal Topology InnerProductSpace ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
open Fisher Fisher.Temporal JointEntropyPair Sharp Sums Appendix LongTime
open Appendix.ClassicalUpgrade

variable {c C a A L B K M R U T t s d δ ε τ γ l D ν₀ κ η ρ θ Λ H I : ℝ}
variable {f g h ψ ϕ : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n m k j : ℕ} {φ : ℕ → ℕ} {S : Scheme b γ f}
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
namespace Arrival
variable {D₂ P₂ r₂' r₃' X₀ γ₀ α₀ A₂ Y₀ D₃ : ℝ}
open Superlevel
variable {r d₁ d₂ L₀ T₀ N₀ X₂ Z₂ A₃ : ℝ}

theorem factor_nn (hl : S.Limit φ u) : 0 ≤ factor b f := by
  have hi := referenceFI_nn hl
  have hb := S.base.nonneg
  unfold factor
  positivity

theorem uniform_cone (hl : S.Limit φ u) (hs : 0 ≤ s) (ha : 0 < A) (he : γ+2 = -A)
    (hH : 0 < H) :
    ∃ d > (0:ℝ), ∀ r ∈ Ioo (0:ℝ) d, ∀ t ≥ s, t-s ≤ H*r^A →
      ∀ (I : ℝ) (U₀ : ∀ k, ℝ → Configuration k → ℝ) (A₀ : Mixture b γ f I U₀),
        mixtureGap A₀ u t ≤ 4 * (mixtureGap A₀ u s +
          SharpTransfer.error b f * ((t-s)*(2*r)^(γ+4)) * (1+I^2)) := by
  have hf := factor_nn hl
  let ε := ((2*factor b f+1)*H)⁻¹
  have hε : 0 < ε := by unfold ε; positivity
  have hp : 2 * factor b f * H * ε ≤ 1 :=
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hH.le)
      hε.le).trans_eq (mul_inv_cancel₀ (by positivity))
  obtain ⟨d,hd,h⟩ := fine hl hs ha he hH hε
  refine ⟨d,hd,fun r hr t ht hτ I U₀ A₀ => ?_⟩
  have h₀ := hr.1
  let B := 2*(factor b f*(ε*r^(-A)))
  let E := SharpTransfer.error b f * (2*r)^(γ+4)
  have hb : 0 ≤ B := by unfold B; positivity
  have hx := (SharpTransfer.costs hl).2
  have hc : Control b γ u (fun _ => B) (fun _ => E) s t := by
    refine ⟨integrableOn_const measure_Ioc_lt_top.ne,integrableOn_const measure_Ioc_lt_top.ne,?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    refine ⟨hb,by unfold E; positivity,?_⟩
    have hw := h r hr y hy.1.le ((sub_le_sub_right hy.2 _).trans hτ)
    have hv := SharpTransfer.at_time hw hl (hs.trans hy.1.le) (by positivity)
    convert hv using 1
    unfold E SharpTransfer.error discardedCost
    rw [show γ+4 = γ+3+1 by ring,Real.rpow_add (by positivity : 0 < 2*r),Real.rpow_one]
    ring
  have hi : (∫ _ : ℝ in Ioc s t, B) ≤ (↑(2:ℕ):ℝ)/2 := by
    rw [setIntegral_const,Real.volume_real_Ioc_of_le ht,smul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hτ hb).trans ?_
    rw [show H*r^A*B = 2*factor b f*H*ε by
      unfold B
      rw [Real.rpow_neg h₀.le]
      have hd' : 0 < r^A := by positivity
      field_simp]
    norm_num
    exact hp
  have hh := A₀.stability hl hs ht hc 2 hi
  rw [setIntegral_const,Real.volume_real_Ioc_of_le ht,smul_eq_mul] at hh
  exact hh.trans_eq (by unfold E; ring)

end Arrival
end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison

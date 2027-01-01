import FengWangKac.BoltzmannArrivalBound

/-! # Little-o contact for every limiting hierarchy at a fixed start -/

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

theorem radius_factor (hε : 0 < ε) (hC : 0 ≤ C) (hq : 0 < q) :
    ∃ c > (0:ℝ), C*(2*c)^q ≤ ε := by
  let c := (ε/(C+1))^(q⁻¹)
  have hp : 0 < c := by unfold c; positivity
  refine ⟨c/2,by positivity,?_⟩
  rw [mul_div_cancel₀ _ two_ne_zero,show c^q = ε/(C+1) from
    Real.rpow_inv_rpow (by positivity) hq.ne']
  exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (by positivity : 0 ≤ ε/(C+1))).trans_eq (mul_div_cancel₀ _ (by positivity))

theorem contact (hl : S.Limit φ u) (hs : 0 ≤ s) (ha : 0 < A) (he : γ+2 = -A)
    (I : ℝ) (hε : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ t ∈ Ioo s (s+δ),
      ∀ (U₀ : ∀ k, ℝ → Configuration k → ℝ) (A₀ : Mixture b γ f I U₀),
        mixtureGap A₀ u t ≤ 4*mixtureGap A₀ u s + ε*(t-s)^(2/A) := by
  have hp := (SharpTransfer.costs hl).2
  let C := 4*SharpTransfer.error b f*(1+I^2)
  obtain ⟨c,hc,hb⟩ := radius_factor hε (by unfold C; positivity : 0 ≤ C)
    (show 0 < γ+4 by linarith [S.soft.1])
  obtain ⟨d,hd,h⟩ := uniform_cone hl hs ha he (show 0 < (c^A)⁻¹ by positivity)
  refine ⟨(d/c)^A,by positivity,fun t ht U₀ A₀ => ?_⟩
  have h₀ := sub_pos.mpr ht.1
  let r := c*(t-s)^(A⁻¹)
  have hr : r ∈ Ioo (0:ℝ) d := by
    refine ⟨by unfold r; positivity,?_⟩
    unfold r
    rw [← lt_div_iff₀' hc]
    have hx := Real.rpow_lt_rpow h₀.le
      (show t-s < (d/c)^A by linarith [ht.2]) (inv_pos.mpr ha)
    rwa [Real.rpow_rpow_inv (by positivity) ha.ne'] at hx
  have hy : t-s ≤ (c^A)⁻¹*r^A := by
    unfold r
    rw [Real.mul_rpow hc.le (by positivity),Real.rpow_inv_rpow h₀.le ha.ne',
      inv_mul_cancel_left₀ (by positivity)]
  have hx : (t-s)*(2*r)^(γ+4) = (2*c)^(γ+4)*(t-s)^(2/A) := by
    unfold r
    rw [← mul_assoc,Real.mul_rpow (by positivity : 0 ≤ 2*c) (by positivity),
      mul_left_comm,(SharpTransfer.scales h₀ ha he).2]
  refine (h r hr t ht.1.le hy I U₀ A₀).trans ?_
  rw [hx]
  have hw := mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ (t-s)^(2/A))
  unfold C at hw
  linarith only [hw]

end Arrival
end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison

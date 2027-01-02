import FengWangKac.BoltzmannLandingTotal

/-! # A near-pair bound linear in the local mass at a larger radius -/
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
namespace Landing
open Fisher.LocalCap
open LocalMass.Interior CriticalBand CapMass
open RibbonPatch (Wide wide_scales plate)
open Partial Relaxation
variable {Y₁ η₁ D₁ D₂ N₁ N₂ P₂ X₂ W₂ U₂ μ₂ q₁ q₂ s₁ s₂ r₂ r₃ a₂ a₃ b₁' c₁ c₂ e₂ e₄ : ℝ}
variable {Ω : Set Velocity} {e₁' e₂' : Direction} {I₁ I₂ : Set ℝ} {S₁ : Set Direction}
variable {B₁ M₁ M₀ a₁ C₁ Z₁ W₀ W₁ b₂ k₂ K₁ H₅ τ₁ : ℝ} {n₂ n₃ k' : ℕ}
variable {O : Orthogonal} {ζ σ' σ₁' σ₂' : Direction} {o z' : Velocity}
local notation "spd" => Boltzmann.speed

theorem near_point (hg : Charges b ν₀ G) (hf : Density f)
    (hr : 0 < r) (hL : 1 ≤ L) (x : Velocity) (γ : ℝ) (p : Pair) :
    (localPairs x L r).indicator (tested b γ (CapMass.cap r) f x) p ≤
      G/r * localWeight f x (16*L*r) (32*L*r) (-(γ+1)) p := by
  have hG := zero_le_one.trans hg.size
  have hn := mul_nonneg (div_nonneg hG hr.le)
    (localWeight_nonneg hf x (16*L*r) (32*L*r) (-(γ+1)) p)
  by_cases h : p ∈ localPairs x L r
  · rw [indicator_of_mem h]
    by_cases hh : tested b γ (CapMass.cap r) f x p = 0
    · rw [hh]; exact hn
    have hw : p.2 ∈ closedBall x (L*r) := by
      rw [mem_closedBall,dist_comm,dist_eq_norm]
      exact h
    have hv : p.1 ∈ closedBall x (16*L*r) := of_not_not fun h₀ =>
      hh (tested_support hg.folded (probe_cap hr) hL γ hw h₀)
    have hl : 0 < L := by linarith
    have hp : p.2 ∈ closedBall p.1 (32*L*r) := by
      rw [mem_closedBall,dist_eq_norm] at hv hw ⊢
      have h₁ := norm_sub_le_norm_sub_add_norm_sub p.2 x p.1
      rw [norm_sub_rev x p.1] at h₁
      linarith only [hv,hw,h₁,mul_pos hl hr]
    rw [tested,localWeight,block,block,indicator_of_mem hv,indicator_of_mem hp,
      LocalMass.Interior.kernel,neg_neg,norm_sub_rev]
    refine (mul_le_mul_of_nonneg_left ((le_abs_self _).trans
      (hg.effect_bound (probe_cap hr) γ x p)) (show 0 ≤ product f f p from
        mul_nonneg (hf.nonneg _) (hf.nonneg _))).trans_eq ?_
    rw [product,LocalMass.fee,Boltzmann.speed,relative]
    ring
  rw [indicator_of_notMem h]
  exact hn

def nearRate (γ G ν₀ κ K J : ℝ) :=
  G*J^ν₀*invCost K κ (-(γ+1))*(32*J^4)^(1-ν₀)

theorem near_bound (hg : Charges b ν₀ G) (hγ : VerySoft γ)
    (he : κ = -(γ+ν₀)) (hν : ν₀ < 1) (hm : Mass f κ K) (hr : 0 < r)
    (hj : 1 ≤ J) (hi : Integrable (test f x r) (full b γ).law) :
    (J*r)^ν₀*CapMass.drift b γ f x r (localPairs x (J^4) r) ≤
      nearRate γ G ν₀ κ K J * mass f x (16*J^4*r) := by
  have hG := zero_le_one.trans hg.size
  have hJ := zero_lt_one.trans_le hj
  have hL : 1 ≤ J^4 := one_le_pow₀ hj
  have h₁ := (pair_expected hm (by linarith [hγ.2] : 0 < -(γ+1))
    (by linarith) (by positivity : 0 < 32*J^4*r) x (16*J^4*r)).scale
      (by positivity : 0 ≤ G/r)
  rw [CapMass.drift,← integral_indicator (local_meas _ _ _)]
  have hh := integral_mono ((secondary_int hi).indicator (local_meas _ _ _)) h₁.integrable
    (near_point hg hm.density hr hL x γ)
  refine (mul_le_mul_of_nonneg_left (hh.trans h₁.le) (by positivity : 0 ≤ (J*r)^ν₀)).trans_eq ?_
  rw [show κ- -(γ+1) = 1-ν₀ by linarith,Real.mul_rpow hJ.le hr.le,
    Real.mul_rpow (by positivity : 0 ≤ 32*J^4) hr.le,Real.rpow_sub hr,Real.rpow_one,nearRate]
  field_simp

end Landing
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity

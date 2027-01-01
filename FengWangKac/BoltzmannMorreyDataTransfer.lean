import FengWangKac.BoltzmannMorreyDataRadius
import FengWangKac.BoltzmannSpatialMomentUniform
import FengWangKac.BoltzmannThermalTailSupply

/-! # Transferring both scale estimates to the classical representative -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace CapMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
open LocalMass.Interior
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}

variable {π₁ : Powers κ ν₀ j}
namespace MorreyData
open Frozen.Portion
open Relaxation
variable {N₀ N₁ X₂ C₂ M₀ M₁ B₁ a₁ c₁ L₁ H₁ T₁ U₁ V₁ Z₀ : ℝ} {u₀ : ℝ → Velocity → ℝ} {k k₁ k₂ : ℕ}

theorem growth_congr (hg : Growth f 0 B m) (he : f =ᵐ[volume] g) :
    Growth g 0 B m := by
  intro r hr h₁ h₂
  have hh : sample (cap r) g = sample (cap r) f := by
    funext x
    apply integral_congr_ae
    filter_upwards [he] with v hv
    rw [hv]
  rw [peak,hh]
  exact hg _ hr h₁ h₂

theorem stays_close (hl : S.Limit φ u) (hb : b.Folded)
    (hu : LogSolution b γ u₀ T c C a A L) (he : u₀ 0 = f)
    (hτ : 0 < τ) (hd : 0 < δ) (hv : velocityEntropy f (thermal τ w) ≤ δ^2/2)
    (ht : t ∈ Icc (0:ℝ) T) : velocityL1 (u t) (thermal τ w) ≤ δ := by
  have h := Damping.remain_near hu hb S.soft hτ hd (left_mem_Icc.mpr hu.time)
    (w := w) (by rwa [he]) ht
  refine le_trans (le_of_eq ?_) h
  apply integral_congr_ae
  filter_upwards [hl.agreement hu he ht] with v ha
  rw [ha]

theorem Propagation.interval (hp : Propagation b γ j τ W M X δ w n)
    (hl : S.Limit φ u) (hb : b.Folded)
    (hu : LogSolution b γ u₀ T c C a A L) (he : u₀ 0 = f)
    (hi : Growth f 0 W j) (hn : 0 < n)
    (hτ : 0 < τ) (hd : 0 < δ) (hv : velocityEntropy f (thermal τ w) ≤ δ^2/2)
    (ht : t ∈ Icc (0:ℝ) T) (hm : ∀ s ∈ Icc (0:ℝ) t, moment (2*(n+6)) (u₀ s) ≤ M) :
    ∀ s ∈ Icc (0:ℝ) t, Growth (u s) 0 X j ∧ Growth (u₀ s) 0 (baseCost τ) 2 := by
  have hs : Icc (0:ℝ) t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hh := hp (T := t) hl hi
    (fun _ h => stays_close hl hb hu he hτ hd hv (hs h))
    (fun _ h => BalanceTail.ThermalTail.weighted (hu.slice _ (hs h)) (hl.agreement hu he (hs h))
      ((Uniform.moment_le (hu.slice _ (hs h)) (by omega : 0 < 2*(n+6))
        (by omega : n ≤ 2*(n+6))).trans (hm _ h)) hn)
  exact fun s h => ⟨(hh s h).1,growth_congr (hh s h).2 (hl.agreement hu he (hs h))⟩

end MorreyData
end CapMass
end FengWangKac.Boltzmann.Continuation.Viscosity

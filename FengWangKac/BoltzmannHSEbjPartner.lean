import FengWangKac.BoltzmannHSEbiRight

/-! # The unsymmetrized close-pair estimate under uniform local growth -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LocalMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}

variable {p q : Pair} {δ₀ R₀ C₀ C₁ κ₀ : ℝ}
open Fisher.LocalCap

variable {F₀ : Velocity → ℝ} {U : Frame}

open scoped NNReal
variable {Q Y₀ V₀ R₁ N₀ : ℝ → ℝ} {k₀ : ℝ≥0} {α₀ ρ₁ δ₁ ε₁ η₀ a₁ b₀ b₁ : ℝ}


namespace Interior

def amount (M α ν₀ L r : ℝ) :=
  invCost M α (1+2*ν₀) * (17*L)^(α-(1+2*ν₀)) * r^(α-2-ν₀)

theorem amount_nn (hM : 0 ≤ M) (ha : 1+2*ν₀ < α) (hL : 1 ≤ L) (hr : 0 < r) :
    0 ≤ amount M α ν₀ L r := by
  have hh := invCost_nn hM ha
  unfold amount
  positivity

theorem enlarged_partner (hv : v ∈ closedBall x (16*L*r)) :
    closedBall x (L*r) ⊆ closedBall v (17*L*r) := by
  intro w hw
  rw [mem_closedBall,dist_comm] at hv
  rw [mem_closedBall] at hw ⊢
  linarith only [dist_triangle w x v,hv,hw]

theorem charge_partner (hf : Density f) (hg : BallGrowth f v 0 M α)
    (hv : v ∈ closedBall x (16*L*r)) (hM : 0 ≤ M) (hL : 1 ≤ L)
    (hr : 0 < r) (hμ : 0 < μ) (ha : μ < α) :
    Expected (volume.restrict (closedBall x (L*r))) (kernel f v μ)
      (invCost M α μ * (17*L*r)^(α-μ)) := by
  have hh := hg.inside hf hM hμ ha (by positivity : 0 < 17*L*r)
  have hi : IntegrableOn (kernel f v μ) (closedBall v (17*L*r)) volume := hh.integrable
  exact ⟨hi.mono_set (enlarged_partner hv),(setIntegral_mono_set hi
    (ae_of_all _ (kernel_nn hf _ _)) (ae_of_all _ fun _ hw => enlarged_partner hv hw)).trans
      hh.le⟩

theorem close_partner (hf : Density f) (hg : BallGrowth f v 0 M α)
    (hv : v ∈ closedBall x (16*L*r)) (hM : 0 ≤ M) (hL : 1 ≤ L)
    (hr : 0 < r) (hν : 0 < ν₀) (ha : 1+2*ν₀ < α) (hγ : γ = -2-2*ν₀) :
    Expected (volume.restrict (closedBall x (L*r)))
      (fun w => r^ν₀ * (fee γ (v,w)/r) * f w) (amount M α ν₀ L r) := by
  have hi := (charge_partner hf hg hv hM hL hr (by linarith) ha).scale
    (by positivity : 0 ≤ r^ν₀/r)
  have he : (fun w => r^ν₀ * (fee γ (v,w)/r) * f w) =
      fun w => r^ν₀/r * kernel f v (1+2*ν₀) w := by
    rw [← kernel_fee hγ]
    funext w
    ring
  rw [he]
  refine hi.trans (le_of_eq ?_)
  rw [Real.mul_rpow (by positivity : 0 ≤ 17*L) hr.le,amount,
    show α-2-ν₀ = ν₀-1+(α-(1+2*ν₀)) by ring,
    Real.rpow_add hr,show r^(ν₀-1) = r^ν₀/r by rw [Real.rpow_sub hr,Real.rpow_one]]
  ring

end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity

import FengWangKac.BoltzmannFocusUniform

/-! # Uniform improvement of the ball mass at bounded velocities -/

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

/-- A bound on the truncated potential at radius r implies small normalized
mass in *every* ball of that same radius with center in a fixed compact set.
The threshold is uniform over all times t ≥ τ that meet this bound. -/
theorem interior_balls (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hk : 2 ≤ κ) (he : κ = -(γ+ν₀)) (hτ : 0 < τ) (hB : 0 ≤ B) (hX : 0 ≤ X)
    (hε : 0 < ε) :
    ∃ a > (0:ℝ), ∀ t ≥ τ, ∀ r ∈ Ioc (0:ℝ) a, Budget (u t) r κ B →
      ∀ y, ‖y‖ ≤ X → (∫ v in closedBall y r, u t v) ≤ ε*r^κ := by
  obtain ⟨a,ha,h⟩ := interior hl hb hk he hτ hB hX (show 0 < ε/(2*2^κ) by positivity)
  refine ⟨a/2,by positivity,?_⟩
  intro t ht r hr hh y hy
  have hf := hl.density t (hτ.le.trans ht)
  have hr' := hr.1
  have h₂ : 0 < 2*r := by positivity
  have h₁ := increase hf (by linarith : 0 < κ) hr'
    (by linarith : r ≤ 2*r) hh
  refine (returned hf h₂ le_rfl y).trans ((mul_le_mul_of_nonneg_left
    (h _ ht _ ⟨h₂,by linarith [hr.2]⟩ h₁ _ hy) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_)
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hr'.le]
  field_simp

theorem divergence (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hk : 2 ≤ κ) (he : κ = -(γ+ν₀)) (hτ : 0 < τ) (hX : 0 ≤ X)
    (hε : 0 < ε) {seq times : ℕ → ℝ} {centers : ℕ → Velocity}
    (hs : Tendsto seq atTop (𝓝[>] 0))
    (hh : ∀ᶠ i in atTop, τ ≤ times i ∧ ‖centers i‖ ≤ X ∧
      ε*(seq i)^κ ≤ ∫ v in closedBall (centers i) (seq i), u (times i) v) :
    ∀ B : ℝ, ∀ᶠ i in atTop, ∃ x, B < pressure (u (times i)) (seq i) κ x := by
  intro B
  obtain ⟨a,ha,h⟩ := interior_balls hl hb hk he hτ (le_max_right B 0) hX (half_pos hε)
  filter_upwards [hh,hs.eventually (eventually_mem_set.mpr (Ioc_mem_nhdsGT ha))] with i hi hr
  by_contra! h'
  have hd := h _ hi.1 _ hr (fun x => (h' x).trans (le_max_left _ _)) _ hi.2.1
  exact (mul_lt_mul_of_pos_right (half_lt_self hε) (Real.rpow_pos_of_pos hr.1 κ)).not_ge
    (hi.2.2.trans hd)

end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity

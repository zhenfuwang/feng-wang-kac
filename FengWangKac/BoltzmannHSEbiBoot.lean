import FengWangKac.BoltzmannHSEbiInitial

/-! # Uniform control at the large radii and iteration toward zero -/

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

def BoundedAt (u : ℝ → Velocity → ℝ) (X δ α M t τ r : ℝ) : Prop :=
  ∀ a ∈ Icc t τ, watch X δ r (u a) ≤ M*r^α

theorem base_window (hl : S.Limit φ u) (hX : 1 ≤ X)
    (hα : 0 < α) (hR : 0 < R) (hM : 0 < M)
    (ht : 0 ≤ t) (hT : t < T) (hi : ∀ r > (0:ℝ), watch X δ r (u t) ≤ M*r^α/4) :
    ∃ τ ∈ Ioc t T, ∀ r ≥ R, BoundedAt u X δ α M t τ r := by
  let ε := M*R^α/4
  have hp : 0 < ε := by unfold ε; positivity
  have hh := S.modulus_pos
  let τ := min T (t + ε/S.modulus)
  refine ⟨τ,⟨lt_min hT (lt_add_of_pos_right t (by positivity)),min_le_left _ _⟩,?_⟩
  intro r hr a ha
  have hr' := hR.trans_le hr
  have hz := ht.trans ha.1
  have h₁ := height_change (hl.density a hz) (hl.density t ht)
    (smooth_probe hr') (rim_high hr' hX δ)
  have h₂ := hl.lipschitz hz ht
  rw [abs_of_nonneg (sub_nonneg.mpr ha.1)] at h₂
  have h₃ : S.modulus*(a-t) ≤ ε := (le_div_iff₀' hh).mp (by
    linarith [ha.2.trans (min_le_right T (t+ε/S.modulus))])
  have h₄ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hR.le hr hα.le) hM.le
  change watch X δ r (u a) - watch X δ r (u t) ≤ _ at h₁
  unfold ε at h₃
  linarith only [h₁,h₂,h₃,h₄,hi r hr',show 0 ≤ M*r^α by positivity]

theorem iteration
    (h₀ : ∀ r ≥ R, BoundedAt u X δ α M t τ r)
    (h₁ : ∀ r ∈ Ioc 0 R, (∀ a ∈ Icc t τ, Coarse (u a) X δ α M r) →
      BoundedAt u X δ α M t τ r)
    (hr : 0 < r) (n : ℕ) (hn : R ≤ 2^n*r) :
    BoundedAt u X δ α M t τ r := by
  induction n generalizing r with
  | zero =>
    rw [pow_zero,one_mul] at hn
    exact h₀ _ hn
  | succ n ih =>
    rcases le_total R r with he|he
    · exact h₀ _ he
    refine h₁ _ ⟨hr,he⟩ ?_
    intro a ha s hs hu
    rw [pow_succ,mul_assoc] at hn
    exact ih hs (hn.trans (mul_le_mul_of_nonneg_left hu (by positivity))) a ha

end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity

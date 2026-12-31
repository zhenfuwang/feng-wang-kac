import FengWangKac.BoltzmannHSEbmTime

/-! # Distinct spatial and temporal Hölder exponents for the reconstructed density -/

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

theorem Parabolic.holder (hp : Parabolic u X δ M s τ) (hδ : 0 < δ)
    (ha : a ∈ Icc s τ) (hc : c ∈ Icc s τ) (hx : ‖x‖ ≤ X) (hy : ‖y‖ ≤ X) :
    |value (u a) x - value (u c) y| ≤
      M * max (‖x-y‖^δ) (|a-c|^(δ/(3+δ))) := by
  let r := max ‖x-y‖ (|a-c|^((3+δ)⁻¹))
  have he : ‖x-y‖ ≤ r := le_max_left _ _
  have ht : |a-c| ≤ r^(3+δ) := by
    refine le_trans ?_ (Real.rpow_le_rpow (by positivity) (le_max_right _ _) (by positivity))
    rw [Real.rpow_inv_rpow (abs_nonneg _) (by positivity)]
  rcases ((norm_nonneg _).trans he).eq_or_lt with hz|hr
  · rw [← hz] at he ht
    rw [Real.zero_rpow (by positivity : 3+δ ≠ 0)] at ht
    have hxy := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm he (norm_nonneg _)))
    have hac := sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm ht (abs_nonneg _)))
    subst c y
    rw [sub_self,sub_self,sub_self,abs_zero,norm_zero,Real.zero_rpow hδ.ne',
      Real.zero_rpow (by positivity : δ/(3+δ) ≠ 0),max_self,mul_zero]
  have hh := hp.2 a ha c hc x hx y hy r hr he ht
  unfold r at hh
  rw [Real.rpow_max (norm_nonneg _) (by positivity) hδ.le,
    ← Real.rpow_mul (abs_nonneg _),show (3+δ)⁻¹*δ = δ/(3+δ) by ring] at hh
  exact hh

def RegularTimes (u : ℝ → Velocity → ℝ) (X δ : ℝ) : Set ℝ :=
  {a | ∃ s τ : ℝ, 0 ≤ s ∧ a ∈ Ioo s τ ∧ ∃ M ≥ (1:ℝ), Parabolic u X δ M s τ}

theorem regular_open (u : ℝ → Velocity → ℝ) (X δ : ℝ) :
    IsOpen (RegularTimes u X δ) := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro a ⟨s,τ,hs,ha,hh⟩
  exact mem_of_superset (isOpen_Ioo.mem_nhds ha) (fun c hc => ⟨s,τ,hs,hc,hh⟩)

theorem regular_pos (u : ℝ → Velocity → ℝ) (X δ : ℝ) :
    RegularTimes u X δ ⊆ Ioi 0 := by
  rintro a ⟨s,τ,hs,ha,_⟩
  exact hs.trans_lt ha.1

end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity

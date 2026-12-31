import FengWangKac.BoltzmannFocusWeight

/-! # From improved unweighted exponents to critical weighted potentials -/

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

open LocalMass.Interior

theorem scalar (hX : 0 ≤ X) (hY : 0 ≤ Y) (i : ℕ) :
    X*Y^i ≤ Y^(i+1)+X^(i+1) := by
  rw [pow_succ',pow_succ']
  rcases le_total X Y with h|h
  · exact (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ Y^i)).trans
      (le_add_of_nonneg_right (by positivity))
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hY h i) hX).trans
    (le_add_of_nonneg_left (by positivity))

theorem weighted_split (hf : Density f) (hi : 0 < i) (hv : v ≠ x) (n : ℕ) (κ : ℝ) :
    Interior.kernel (Relaxation.weight n f) x κ v ≤
      Interior.kernel f x (κ/i+κ) v + Relaxation.weight (n*(i+1)) f v := by
  have ht : (i:ℝ) ≠ 0 := by positivity
  have hd : 0 < ‖v-x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hv)
  have hn := pow_nonneg (bracket_pos v).le n
  have hh := scalar hn (Real.rpow_nonneg hd.le (-(κ/i))) i
  rw [pow_succ' (‖v-x‖^(-(κ/i))),← Real.rpow_mul_natCast hd.le,
    neg_mul,div_mul_cancel₀ _ ht,← Real.rpow_add hd,← neg_add,← pow_mul] at hh
  unfold Interior.kernel Relaxation.weight
  linarith only [mul_le_mul_of_nonneg_right hh (hf.nonneg v)]

theorem inverse_of_power (hl : S.Limit φ u) (ht : 0 ≤ t) (h : CapMass.Growth (u t) 0 K m)
    (hk : 0 < κ) (hm : κ < m) (hn : 0 < n) :
    ∃ B ≥ (0:ℝ), Inverse (u t) κ n B := by
  obtain ⟨i,hi⟩ := exists_nat_gt (κ/(m-κ))
  have hi' : 0 < i := by exact_mod_cast lt_trans (div_pos hk (sub_pos.mpr hm)) hi
  have hu : κ/i+κ < m := by
    rw [← lt_sub_iff_add_lt,div_lt_iff₀ (by positivity : (0:ℝ) < i),mul_comm]
    exact (div_lt_iff₀ (sub_pos.mpr hm)).mp hi
  have hp : 0 < κ/i+κ := by positivity
  have hf := hl.density _ ht
  obtain ⟨B,hB,h₁⟩ := (test_bounded (test_of_power hl ht h hp hu n) hf hp).expected hf hp
  obtain ⟨M,hM,h₂⟩ := hl.moment (n*(i+1)) (by positivity)
  refine ⟨B+M,by positivity,fun x => ?_⟩
  have hm' : Measurable (Interior.kernel (Relaxation.weight n (u t)) x κ) := by
    have := hf.measurable
    unfold Interior.kernel Relaxation.weight bracket
    fun_prop
  refine ((h₁ x).add (h₂ _ ht)).mono_ae hm'
    (ae_of_all _ fun v => mul_nonneg
      (mul_nonneg (pow_nonneg (bracket_pos v).le _) (hf.nonneg v))
      (Real.rpow_nonneg (norm_nonneg _) _)) ?_
  filter_upwards [off_center x] with v hv
  exact weighted_split hf hi' hv n κ

end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity

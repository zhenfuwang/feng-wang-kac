import FengWangKac.BoltzmannRightPeakDrop

/-! # Selecting a later time with a small density average -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace RightPeak

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ₀ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
open Partial Comparison
variable {b' : Angular} {γ₂ τ₁ Y₀ Z₀ j₀ : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {F₁ G₁ : Ω → ℝ}
variable {p₁ p₂ α₁ θ₁ J₁ K₁ M₁ q₁ h δ₁ z₁ z₂ : ℝ} {Z₁ : ℝ → ℝ}
variable {χ η₁ a₁ ℓ z₀' X₁ J₂ θ₂ ι₁ ι₂ P₁ : ℝ} {ξ₁ : Velocity}
open Partial.Smoothing
variable {P₂ : Powers γ ν₀ A}

theorem Witness.select (h : Witness u A s T ε Z₁)
    (ha : 0 < A) (hc : 0 < c) (hd : 0 < d)
    (hK : 0 < K) (hε : ε < c^A*K) (ht : s ≤ t) (hT : t+K*d^A ≤ T) :
    ∃ τ ∈ Ioc t (t+K*d^A), ∀ᵐ v ∂volume, u τ v ≤ c/d := by
  by_contra hn
  let E := Ioc s T ∩ {y | (c/d)^A < (Z₁ y)^A}
  have hh : Ioc t (t+K*d^A) ≤ᵐ[volume] E := by
    filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp h.height] with y hy hy'
    have h' := Ioc_subset_Ioc ht hT hy'
    have he : c/d < Z₁ y := by
      by_contra! he
      exact hn ⟨y,hy',(hy h').mono fun _ hv => hv.trans he⟩
    exact ⟨h',Real.rpow_lt_rpow (div_pos hc hd).le he ha⟩
  have hm : volume.real (Ioc t (t+K*d^A)) ≤ volume.real E :=
    ENNReal.toReal_mono (measure_ne_top_of_subset inter_subset_left measure_Ioc_lt_top.ne)
      (measure_mono_ae hh)
  rw [Real.volume_real_Ioc_of_le (le_add_of_nonneg_right (by positivity)),
    add_sub_cancel_left] at hm
  have hx := (mul_le_mul_of_nonneg_left hm
    (by positivity : 0 ≤ (c/d)^A)).trans (h.tail _ (by positivity))
  apply hε.not_ge
  refine le_trans (le_of_eq ?_) hx
  rw [Real.div_rpow hc.le hd.le]
  field_simp

def small := (4*(Packets.radialMass 0+1))⁻¹

theorem small_pos : 0 < small := by
  have hh := Packets.radialMass_nonneg 0
  unfold small
  positivity

theorem sample (hf : Density f) (hr : 0 < r) (hx : 0 < X)
    (hm : ∀ᵐ v ∂volume, f v ≤ small/(r/X)) (ξ₁ : Velocity) :
    Backward.average f ξ₁ r ≤ (X*r^2)/4 := by
  have hp := small_pos
  have hh := Packets.radialMass_nonneg 0
  refine (Backward.average_bound hr hf.integrable (by positivity) hm ξ₁).trans ?_
  unfold small
  field_simp
  nlinarith

end RightPeak
end FengWangKac.Boltzmann.Continuation.Viscosity

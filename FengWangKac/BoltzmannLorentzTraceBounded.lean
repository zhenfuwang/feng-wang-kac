import FengWangKac.BoltzmannLorentzTraceChebyshev

/-! # Finite height and polynomial moments imply the Lorentz condition -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LorentzTrace
open CriticalTrace
open LocalMass LocalMass.Interior CapMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ₀ γ' W : ℝ}
variable {z y h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
open Partial
variable {b' : Angular} {γ₂ τ₁ Y₀ Z₀ j₀ : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {F₁ G₁ : Ω → ℝ}
variable {p₁ p₂ α₁ θ₁ J₁ K₁ M₁ q₁ h δ₁ z₁ z₂ : ℝ} {Z₁ : ℝ → ℝ}
variable {χ η₁ a₁ ℓ z₀' X₁ J₂ θ₂ ι₁ ι₂ P₁ : ℝ} {ξ₁ : Velocity}
open Partial.Smoothing
variable {π₁ : CapMass.Powers κ ν₀ j}
variable {P₃ : ℕ → ℝ} {d₂ b₁ V W₁ E Q Y₁ K₂ L₀ L₁ : ℝ}
open LocalMass.Kato

open MassTime (radius_pos radius_one twice)
variable {F₂ : Velocity → ℝ} {Y₂ U₂ V₂ L₂ : ℕ → ℝ} {R₂ C₂ H₂ A₂ : ℝ}
variable {W₂ : ℕ → ℝ} {N₂ : ℕ}

theorem from_height (hl : S.Limit φ u) (ht : 0 ≤ t)
    (hk : κ < 3) (hq : 0 < q) (hn : 0 < n)
    (h : SliceBound.FiniteHeight (u t)) :
    Lorentz (u t) κ n q := by
  obtain ⟨M,hM,hm⟩ := h
  obtain ⟨d,hd,hd'⟩ := exists_between (by linarith : (0:ℝ) < 3-κ)
  obtain ⟨i,hi⟩ := exists_nat_gt (3/d)
  have he : 3 ≤ d*(i+1:ℕ) := by
    push_cast
    linarith only [hd,(div_lt_iff₀' hd).mp hi]
  obtain ⟨B,hB,hb⟩ := hl.moment (n*(i+1)) (by positivity)
  let C := max 1 (M^i*B)
  have hC : 1 ≤ C := le_max_left _ _
  have hp := one_pos.trans_le hC
  let L := fun j => C * (MassTime.radius j)^(-d)
  have hL (j) : 0 < L j := mul_pos hp (Real.rpow_pos_of_pos (radius_pos _) _)
  refine ⟨L,⟨fun j => (hL j).le,fun j => ?_⟩,?_⟩
  · have hf := hl.density _ ht
    exact distribution ((hb t ht).scale (pow_nonneg hM i))
      (fun v => mul_nonneg (pow_nonneg hM _) (weight_nn hf _ v)) (pow_pos (hL j) _)
      ((le_max_right _ _).trans (quantile_cost hC ⟨radius_pos j,radius_one j⟩ he))
      (density_power hf hm _ (hL j) n i)
  refine (geometric hp (show 0 < -d+(3-κ) by linarith) hq).congr ?_
  intro j
  dsimp only [ordinate,L]
  rw [Real.rpow_add (radius_pos _),mul_assoc]

end LorentzTrace
end FengWangKac.Boltzmann.Continuation.Viscosity

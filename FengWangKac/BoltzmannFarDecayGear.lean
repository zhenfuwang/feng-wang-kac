import FengWangKac.BoltzmannFarDecayErrors

/-! # Compatible scales for the localized angular estimate -/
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
namespace FarDecay
open LogMorrey
open Frozen.Portion
open LocalMass.Interior
variable {B₁ M₁ M₀ a₁ c₁ C₁ Z₁ W₀ W₁ b₂ k₂ N₁ K₁ H₅ τ₁ D₂ : ℝ} {q₀ : ℝ → Velocity → ℝ} {n₂ n₃ k' : ℕ}
open Relaxation
variable {N₂ N₃ U₂ δ₂ ε₂ ε₃ a₂ ι₀ ℓ₂ : ℝ} {n₄ n₅ : ℕ}
open CapMass
variable {q₁ : ℝ → Velocity → ℝ} {U₁ ε₁ c₂ C₂ a₃ L₂ V₁ δ₃ : ℝ}
variable {d₄ d₅ h₄ h₅ χ₀ p₄ K₂ L₁ L₂' G₂ G₁ Q₁ Q₂ A₂ E₂ Z₂ s₁ υ : ℝ}
variable {w₀ : Tuning κ ν₀}

structure Gear (n : ℕ) (κ ν₀ α N H C G c₀ B Y d ε R K J L Q Z₁ r : ℝ) : Prop where
  geometry : Geometry Y R K J L Q
  strict : 2 ≤ R
  positive : 0 < ε
  errors : chargesTotal N H C G c₀ B κ ν₀ α L K (localSize n ε R κ) ≤ d/2*K^(-ν₀)*ε
  locate : (1/R^2)^n * remoteSize B R κ < ε
  short : Q*(R*r) ≤ 1/5
  remote : remoteSize B R κ ≤ localSize n ε R κ * Z₁^ν₀
  root : Z₁^6*r = 1
  aperture : J ≤ Z₁
  radius : L = J^6
  width : Q = Z₁^3

theorem Tuning.radius_pos (w₀ : Tuning κ ν₀) : 1 < w₀.b := by
  linarith [w₀.radius,w₀.band]

theorem Tuning.split (w₀ : Tuning κ ν₀) : w₀.j < w₀.p := by
  linarith only [w₀.outer,w₀.far,w₀.radius_pos]

theorem Tuning.geometry (h : 64 ≤ Y) (hz : Y^w₀.p ≤ Z₁) :
    Geometry Y (Y^w₀.b) (Y^w₀.k) (Y^w₀.j) (Y^(6*w₀.j)) (Z₁^3) ∧
    2 ≤ Y^w₀.b ∧ Y^w₀.j ≤ Z₁ ∧ Y^(6*w₀.j) = (Y^w₀.j)^6 := by
  have hh : 1 ≤ Y := by linarith
  have hy : 0 < Y := by positivity
  have hb := (Real.rpow_one Y).symm.trans_le
    (Real.rpow_le_rpow_of_exponent_le hh w₀.radius_pos.le)
  have hj := Real.rpow_le_rpow_of_exponent_le hh w₀.far.le
  have hm := Real.rpow_le_rpow_of_exponent_le hh w₀.split.le
  have hz' := hm.trans hz
  have hL := (Real.rpow_le_rpow_of_exponent_le hh w₀.outer.le).trans hz
  have hZ : 16 ≤ Z₁ := by linarith only [h,hb,hj,hz']
  have he : Y^(6*w₀.j) = (Y^w₀.j)^6 := by
    rw [mul_comm,← Real.rpow_mul_natCast hy.le]
    push_cast
    rfl
  refine ⟨⟨hh,Real.one_le_rpow hh w₀.band.le,?_,hj,?_,?_⟩,by linarith,hz',he⟩
  · refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le hh w₀.radius)
    rw [Real.rpow_add hy,Real.rpow_ofNat,mul_comm (Y^w₀.k)]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  · rw [he]; exact long (by linarith)
  exact (mul_le_mul_of_nonneg_left hL (by norm_num : (0:ℝ) ≤ 16)).trans
    ((mul_le_mul_of_nonneg_right hZ (by linarith)).trans
      (by rw [← sq]; exact pow_le_pow_right₀ (by linarith) (by decide)))

end FarDecay
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity

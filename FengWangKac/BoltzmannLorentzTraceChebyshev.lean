import FengWangKac.BoltzmannLorentzTraceEmbedding

/-! # A tail estimate for a polynomially weighted bounded slice -/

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

theorem distribution (hg : Expected volume g B) (hn : ∀ v, 0 ≤ g v)
    (hp : 0 < P) (he : B ≤ P*R)
    (h : ∀ᵐ v ∂volume, L < F₂ v → P ≤ g v) :
    volume (high F₂ L) ≤ ENNReal.ofReal R := by
  have hs : high F₂ L ≤ᵐ[volume] {v | P ≤ g v} := h
  refine (measure_mono_ae hs).trans ?_
  have hx := hg.integrable.measure_ge_lt_top hp
  have hb := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hn) hg.integrable P
  rw [← ENNReal.ofReal_toReal hx.ne]
  exact ENNReal.ofReal_le_ofReal ((le_of_mul_le_mul_left
    (hb.trans (hg.le.trans he)) hp))

theorem density_power (hf : Density f) (hm : ∀ᵐ v ∂volume, f v ≤ M) (L : ℝ)
    (hL : 0 < L) (n i : ℕ) :
    ∀ᵐ v ∂volume, L < Relaxation.weight n f v →
      L^(i+1) ≤ M^i * Relaxation.weight (n*(i+1)) f v := by
  filter_upwards [hm] with v hv
  intro hh
  refine (pow_le_pow_left₀ hL.le hh.le (i+1)).trans ?_
  have hn := hf.nonneg v
  have hp := bracket_pos v
  rw [Relaxation.weight,Relaxation.weight,mul_pow,pow_mul,pow_succ (f v)]
  calc
    _ = (f v)^i*((bracket v ^ n)^(i+1)*f v) := by ring
    _ ≤ _ := by gcongr

theorem quantile_cost (hC : 1 ≤ C) (hr : r ∈ Ioc (0:ℝ) 1)
    (he : 3 ≤ d*(i+1:ℕ)) :
    C ≤ (C*r^(-d))^(i+1) * r^3 := by
  have hc := one_pos.trans_le hC
  have hp := hr.1
  rw [mul_pow,mul_assoc,← Real.rpow_mul_natCast hp.le,← Real.rpow_ofNat (x := r) (n := 3),
    ← Real.rpow_add hp]
  refine le_trans (le_of_eq (mul_one C).symm) (mul_le_mul
    (le_self_pow₀ hC (Nat.succ_ne_zero i)) ?_ zero_le_one (by positivity))
  exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hp hr.2 (by linarith only [he])

end LorentzTrace
end FengWangKac.Boltzmann.Continuation.Viscosity

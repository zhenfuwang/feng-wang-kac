import FengWangKac.BoltzmannAdaptiveStrip

/-! # Pressure expenditure in a finite range of radii -/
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
namespace CriticalBand
variable {η₁ η₂ D₁ D₂ N₁ N₂ P₂ X₂ W₂ U₂ μ₂ q₁ q₂ s₁ s₂ r₂ r₃ a₂ a₃ b₁' c₁ c₂ e₂ e₄ : ℝ}
open LocalMass.Interior
namespace Adaptive
open Partial
variable {n₂ n₃ n₄ : ℕ} {β₀ γ₂ j₀ l₀ X₁ M₀ M₁ Y₁ Y₂ D₃ θ₁ θ₂ V₀ V₁ P₃ N₃ ε₁ ε₂ : ℝ}

def PointStep (f : Velocity → ℝ) (y : Velocity) (n : ℕ) (κ B ε Q R r₀ a₀ : ℝ) : Prop :=
  ∀ s ∈ Ioc (0:ℝ) r₀, a₀ ≤ s → pressure f (R*s) κ y ≤ B →
    maximum n (Q*(R*s)) (R*s) y f ≤ ε*(R*s)^κ →
      maximum n (Q*s) s y f ≤ ε*s^κ

theorem PointStep.sum (h : PointStep f y n κ B ε Q R r₀ a₀) (hf : Density f)
    (hk : 2 ≤ κ) (hu : κ ≤ 3) (hR : 2 ≤ R) (hQ : 1 ≤ Q) (hn : 3 ≤ n)
    (i : ℕ) (hr : 0 < r) (hb₀ : a₀ ≤ r) (hs : R^i*(4*r) ≤ r₀) (hb : pressure f r κ y ≤ B)
    (hz : ε*(4*r)^κ < maximum n (Q*(4*r)) (4*r) y f) :
    i*(ε*4^κ) ≤ InteriorTrace.price n Q * softened f r κ y := by
  have hp : 0 < κ := by linarith
  have hq := zero_lt_one.trans_le hQ
  have hR' : 1 ≤ R := by linarith
  have hR₀ := zero_lt_one.trans_le hR'
  induction i generalizing r with
  | zero =>
    rw [Nat.cast_zero,zero_mul]
    exact mul_nonneg (by unfold InteriorTrace.price; positivity) (integral_nonneg (soft_nn hf hr κ y))
  | succ i ih =>
    have hs' : 4*r ≤ r₀ := (le_mul_of_one_le_left (by positivity)
      (one_le_pow₀ hR' (n := i+1))).trans hs
    have h₁ : r ≤ R*r := le_mul_of_one_le_left hr.le hR'
    have h₂ := (decreasing hf hp hr (show r ≤ R*(4*r) by linarith) y).trans hb
    have h₃ : ε*(4*(R*r))^κ < maximum n (Q*(4*(R*r))) (4*(R*r)) y f := by
      rw [mul_left_comm (4:ℝ) R r]
      exact lt_of_not_ge fun h' => hz.not_ge (h _ ⟨by positivity,hs'⟩ (by linarith) h₂ h')
    rw [pow_succ,mul_assoc,mul_left_comm R (4:ℝ)] at hs
    have hh := ih (mul_pos hR₀ hr) (hb₀.trans h₁) hs ((decreasing hf hp hr h₁ y).trans hb) h₃
    rw [Nat.cast_succ]
    linarith only [pay hf hr hk hu hR hQ hn hz,hh]

theorem radius_threshold (hk : 2 ≤ κ) (hu : κ ≤ 3) (hR : 2 ≤ R) (hQ : 1 ≤ Q)
    (hn : 3 ≤ n) (hε : 0 < ε) (hr₀ : 0 < r₀) (B : ℝ) :
    ∃ a > (0:ℝ), ∀ f y, Density f → ∀ r ∈ Ioc (0:ℝ) a,
      PointStep f y n κ B ε Q R r₀ r → pressure f r κ y ≤ B → sample (CapMass.cap r) f y ≤ ε*(4*r)^κ := by
  have hR' : 0 < R := by linarith
  have hq := zero_lt_one.trans_le hQ
  obtain ⟨i,hi⟩ := exists_nat_gt (InteriorTrace.price n Q*B/(ε*4^κ))
  refine ⟨r₀/(R^i*4),by positivity,?_⟩
  intro f y hf r hr h hb
  have hr' := hr.1
  have h₄ : 0 < 4*r := by positivity
  refine (CapMass.sample_mono hf hr' (by linarith : r ≤ 4*r) y).trans
    ((centered hf (mul_pos hq h₄) h₄ (show 1 ≤ n by omega) y).trans ?_)
  by_contra! hz
  have hs := (le_div_iff₀ (by positivity : 0 < R^i*4)).mp hr.2
  have hh := h.sum hf hk hu hR hQ hn i hr' le_rfl (by linarith) hb hz
  exact ((div_lt_iff₀ (by positivity : 0 < ε*4^κ)).mp hi).not_ge
    (hh.trans (mul_le_mul_of_nonneg_left ((integral_mono (soft_int hf hr' (by linarith : 0 < κ) y)
      (cut_int hf (by linarith) hr' y) (soft_le hf hr' (by linarith) y)).trans hb)
      (by unfold InteriorTrace.price; positivity)))

end Adaptive
end CriticalBand
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity

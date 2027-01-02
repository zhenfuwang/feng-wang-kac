import FengWangKac.BoltzmannLandingImpact

/-! # Upper bound for a small target under a deflection cutoff -/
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
namespace Landing
open Fisher.LocalCap
open LocalMass.Interior CriticalBand CapMass
open RibbonPatch (Wide wide_scales plate)
open Partial Relaxation
variable {Y₁ η₁ D₁ D₂ N₁ N₂ P₂ X₂ W₂ U₂ μ₂ q₁ q₂ s₁ s₂ r₂ r₃ a₂ a₃ b₁' c₁ c₂ e₂ e₄ : ℝ}
variable {Ω : Set Velocity} {e₁' e₂' : Direction} {I₁ I₂ : Set ℝ} {S₁ : Set Direction}
variable {B₁ M₁ M₀ a₁ C₁ Z₁ W₀ W₁ b₂ k₂ K₁ H₅ τ₁ : ℝ} {n₂ n₃ k' : ℕ}
variable {O : Orthogonal} {ζ σ' σ₁' σ₂' : Direction} {o z' : Velocity}
local notation "spd" => Boltzmann.speed

def entry (b : Angular) (x : Velocity) (r s : ℝ) (p : Pair) (σ : Direction) :=
  wide b (incoming p) s σ * gain (CapMass.cap r) x p σ

theorem entry_nonneg (b : Angular) (x : Velocity) (r s : ℝ) (p : Pair) (σ : Direction) :
    0 ≤ entry b x r s p σ := mul_nonneg (wide_nn _ _ _ _) (cap_mem _ _).1

theorem entry_le (b : Angular) (x : Velocity) (r s : ℝ) (p : Pair) (σ : Direction) :
    entry b x r s p σ ≤ wide b (incoming p) s σ :=
  mul_le_of_le_one_right (wide_nn _ _ _ _) (cap_mem _ _).2

theorem entry_int (hg : Charges b ν₀ G) (hr : 0 < r) (hs : 0 < s)
    (x : Velocity) (p : Pair) : Integrable (entry b x r s p) surface := by
  have hm : Measurable (gain (CapMass.cap r) x p) := by
    have h₁ := (probe_cap hr).cont.measurable
    have h₂ : Continuous (fun σ : Direction => (outgoing p σ).1-x) := by
      simp only [outgoing,assemble]
      fun_prop
    exact h₁.comp h₂.measurable
  exact ((hg.long (incoming p) hs).mono ((wide_meas b (incoming p) s).mul hm)
    (entry_nonneg b x r s p) (entry_le b x r s p)).integrable

theorem impact (h : entry b x r s p σ ≠ 0) (hr : 0 < r) :
    s < bend (incoming p) σ ∧ b (dot (incoming p) σ) ≠ 0 ∧ ‖(outgoing p σ).1-x‖ ≤ r := by
  have hh := wide_of_ne (left_ne_zero_of_mul h)
  refine ⟨hh.1,hh.2,?_⟩
  by_contra! ht
  exact right_ne_zero_of_mul h (cap_zero hr ht.le)

theorem small (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Charges b ν₀ G)
    (hd : 0 < spd p) (hr : 0 < r) (ha : 128*r ≤ a)
    (h₀ : entry b x r (a/spd p) p σ₀ ≠ 0) :
    (∫ σ, entry b x r (a/spd p) p σ ∂surface) ≤
      D * (bend (incoming p) σ₀/4)^(-2-ν₀) * (12*π*(4*r/spd p)^2) := by
  have ha₀ : 0 < a := by linarith
  have hs : 0 < a/spd p := by positivity
  obtain ⟨h₁,h₂,h₃⟩ := impact h₀ hr
  have h₄ := (bend_mem hb.folded h₂).2
  have h₅ : 4*r/spd p ≤ a/spd p/8 := by
    field_simp
    linarith only [hr,ha]
  have hp := hs.trans h₁
  let Z := D * (bend (incoming p) σ₀/4)^(-2-ν₀)
  have hZ : 0 ≤ Z := mul_nonneg hb.upper_pos.le (by positivity)
  let Ω := HSL.cap (σ₀:Velocity) (4*r/spd p)
  have hΩ := HSL.cap_meas (σ₀:Velocity) (4*r/spd p)
  have hi := (integrable_const (μ := surface) Z).indicator hΩ
  refine le_trans (integral_mono_ae (entry_int hg hr hs x p) hi ?_) ?_
  · filter_upwards [upper hb (incoming p)] with σ hu
    by_cases hh : entry b x r (a/spd p) p σ = 0
    · rw [hh]; exact indicator_nonneg (fun _ _ => hZ) _
    have hv := aperture hd (impact hh hr).2.2 h₃
    rw [indicator_of_mem (show σ ∈ Ω from hv)]
    have ht := (nearby h₁ (hv.trans h₅)).2.1
    exact (entry_le _ _ _ _ _ _).trans ((wide_le _ _ _ _).trans (hu.trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
        (by positivity) ht (by linarith [hb.exponent.1])) hb.upper_pos.le)))
  rw [integral_indicator hΩ,setIntegral_const,smul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (HSL.cap_area (unit_norm σ₀) (by positivity)
    (by linarith only [h₁,h₄,h₅,Real.pi_le_four])).2 hZ

end Landing
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity

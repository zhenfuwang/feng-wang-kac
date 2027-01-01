import FengWangKac.BoltzmannAngularWindowTail
import FengWangKac.BoltzmannWindowMassGlobal

/-! # Recovery of arbitrarily high velocity weights from a bounded cone and local decay -/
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
namespace AngularWindow
open FarDecay
open LogMorrey
open Frozen.Portion
open LocalMass.Interior
variable {B₁ M₁ M₀ a₁ c₁ C₁ Z₁ W₀ W₁ b₂ k₂ N₁ K₁ H₅ τ₁ D₂ : ℝ} {q₀ : ℝ → Velocity → ℝ} {n₂ n₃ k' : ℕ}
open Relaxation
variable {N₂ N₃ U₂ δ₂ ε₂ ε₃ a₂ ι₀ ℓ₂ : ℝ} {n₄ n₅ : ℕ}
open CapMass
variable {q₁ : ℝ → Velocity → ℝ} {U₁ ε₁ c₂ C₂ a₃ L₂ V₁ δ₃ : ℝ}
variable {d₄ d₅ h₄ h₅ χ₀ p₄ K₂ L₁ L₂' G₂ G₁ Q₁ Q₂ A₂ E₂ Z₂ s₁ υ : ℝ}


variable {u₁ : ℝ → Velocity → ℝ} {V₂ J₂ P₂ ρ₃ k₀ j₀ b₃ ε₄ : ℝ}
variable {w₀ : Tuning κ ν₀} {D₁ η₁ ℓ₁ σ₃ ρ₄ ρ₅ : ℝ}

def Local (u : ℝ → Velocity → ℝ) (T D₁ ν₀ κ : ℝ) :=
  ∀ Y > (0:ℝ), ∀ ε > (0:ℝ), ∀ᶠ r in 𝓝[>] (0:ℝ),
    ∀ t ∈ Icc (T-D₁*r^ν₀) T, ∀ y, bracket y ≤ Y →
      sample (CapMass.cap r) (u t) y ≤ ε*r^κ

theorem weighted (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hk : 2 ≤ κ) (he : κ = -(γ+ν₀)) (h : Cone u T D₁ ν₀ κ a B)
    (h₀ : Local u T D₁ ν₀ κ) (hj : 0 < j) (hε : 0 < ε) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ t ∈ Icc (T-D₁*r^ν₀) T, ∀ y,
      (bracket y ^ j)^3 * sample (CapMass.cap r) (u t) y ≤ ε*r^κ := by
  obtain ⟨Y,hY,hh⟩ := tail hl hb hk he h hj hε
  filter_upwards [Ioc_mem_nhdsGT h.radius.1,
    h₀ Y hY (ε/(Y^j)^3) (by positivity)] with r hr hnear
  intro t ht y
  rcases le_total Y (bracket y) with hy|hy
  · exact hh r hr t ht y hy
  have hf := hl.density t ((sub_nonneg.mpr (h.past r hr)).trans ht.1)
  have h₁ := pow_le_pow_left₀ (Real.rpow_nonneg (bracket_pos y).le j)
    (Real.rpow_le_rpow (bracket_pos y).le hy hj.le) 3
  refine (mul_le_mul h₁ (hnear t ht y hy) (CapMass.cap_nonneg hf _ _) (by positivity)).trans_eq ?_
  rw [← mul_assoc,mul_div_cancel₀ _ (by positivity)]

theorem test (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hk : 2 ≤ κ) (he : κ = -(γ+ν₀)) (h : Cone u T D₁ ν₀ κ a B)
    (h₀ : Local u T D₁ ν₀ κ) (hj : 0 < j) (hε : 0 < ε) :
    WindowMass.Test u T κ ν₀ j ε D₁ := by
  obtain ⟨a',ha',hh⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (weighted hl hb hk he h h₀ hj (show 0 < ε/(2*2^κ) by positivity))
  change 0 < a' at ha'
  refine ⟨min a (a'/2),lt_min h.radius.1 (by positivity),?_⟩
  intro r hr t ht y
  have ht₀ := Ioo_subset_Icc_self ht
  have hf := hl.density t ((sub_nonneg.mpr (h.past r ⟨hr.1,hr.2.trans
    (min_le_left _ _)⟩)).trans ht₀.1)
  have hr' := hr.1
  have h₂ : 0 < 2*r := by positivity
  have hy := bracket_pos y
  refine (mul_le_mul_of_nonneg_left (returned hf h₂ le_rfl y) (by positivity)).trans ?_
  rw [mul_left_comm]
  have ht' : T-D₁*(2*r)^ν₀ ≤ t := (sub_le_sub_left (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hr'.le (by linarith : r ≤ 2*r) hb.exponent.1.le) h.length.le) _).trans ht₀.1
  refine (mul_le_mul_of_nonneg_left (hh (show 2*r ∈ Ioc (0:ℝ) a' from
    ⟨h₂,by linarith only [(le_min_iff.mp hr.2).2]⟩) t ⟨ht',ht₀.2⟩ y)
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hr'.le]
  field_simp

end AngularWindow
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity

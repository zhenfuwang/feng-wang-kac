import FengWangKac.BoltzmannFarDecayAggregate
import FengWangKac.BoltzmannCapMassData
import FengWangKac.BoltzmannCapMassDerivative
import FengWangKac.BoltzmannHSEcmDamping

/-! # An upper bound for the far collision term at any cap maximum -/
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
namespace FreeCone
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

open Partial
variable {u₁ : ℝ → Velocity → ℝ} {V₂ J₂ P₂ ρ₃ k₀ j₀ b₃ ε₄ : ℝ}

def cost (G : ℝ) := 10000000*128*G*2

theorem cost_pos (hg : 0 < G) : 0 < cost G := by unfold cost; positivity

theorem remote (hg : Charges b ν₀ G) (hu : ν₀ < 1) (hν : 0 < ν₀) (hγ : VerySoft γ)
    (hf : Density f) (hr : 0 < r) (hx : AtPeak f r x)
    (he : κ = -(γ+ν₀)) (hk : 0 < κ) (ha : 6*(α+α) = ν₀)
    (hs : 16^6*r ≤ 1) (hd : 16^6*r ≤ ‖x-w‖) :
    r^ν₀ * (f w * unrestricted b γ (CapMass.cap r) f x w) ≤
      cost G * sample (CapMass.cap r) f x * r^(α+α) * FarDecay.weight x f (κ+α) α w := by
  obtain ⟨Z,hz,hz'⟩ := root_scale hr zero_lt_one
  obtain ⟨A,hA,_,hA',h'⟩ := discount hr (by norm_num : (0:ℝ) < 16) hz hz'
    (scale_le hr hz.le (hs.trans_eq hz'.symm)) hd hk ha
  have hG := zero_lt_one.trans_le hg.size
  have ha' : 1 ≤ A := by linarith
  have h₁ : A^5/A^6 ≤ A^(-ν₀) := by
    have := zero_lt_one.trans_le ha'
    rw [show A^5/A^6 = A^(-1:ℝ) by rw [Real.rpow_neg_one]; field_simp]
    exact Real.rpow_le_rpow_of_exponent_le ha' (neg_le_neg hu.le)
  have h₂ : variationCost 128 G A (A^6) ν₀ ≤ cost G * A^(-ν₀) := by
    unfold variationCost cost
    linarith only [mul_le_mul_of_nonneg_left h₁ hG.le]
  have hn := CapMass.cap_nonneg hf r x
  have ht := Frozen.error hg hf (probe_cap hr) hν hγ (by norm_num : (1:ℝ) ≤ 128)
    hn (fun y a hu' => cap_cover hf hr hu' hx y) (by linarith : 2 ≤ A) (FarDecay.long hA) hA'
  have hq := (mul_le_mul_of_nonneg_left (show unrestricted b γ (CapMass.cap r) f x w ≤
      unrestricted b γ (CapMass.cap r) f x w - grazing b γ (A*r/‖x-w‖) (CapMass.cap r) f x w
        by linarith only [Frozen.grazing_sign hx w b γ (A*r/‖x-w‖)]) (by positivity : 0 ≤ r^ν₀)).trans ht
  rw [show γ+ν₀ = -κ by linarith] at hq
  have hw := hf.nonneg w
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left (hq.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h₂ hn) (by positivity))) hw).trans ?_
  have hC := cost_pos hG
  unfold FarDecay.weight
  rw [show κ+α+α = κ+(α+α) by ring]
  linarith only [mul_le_mul_of_nonneg_left h'
    (show 0 ≤ f w * cost G * sample (CapMass.cap r) f x by positivity)]

end FreeCone
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity

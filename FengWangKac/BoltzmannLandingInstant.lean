import FengWangKac.BoltzmannLandingWindow

/-! # An instantaneous estimate from a single large terminal pressure -/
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

def budgetMass (X l D ν₀ : ℝ) := 128*(X+cost l D ν₀/16)

theorem budget_pos (hl : 0 < l) (hD : 0 < D)
    (h : Margin l D G ν₀ κ B X) : 0 < budgetMass X l D ν₀ := by
  have h₁ := cost_pos hl hD ν₀
  have h₂ : 0 < X := by linarith [h.base]
  unfold budgetMass
  positivity

theorem Fit.instant (h : Fit n l D G ν₀ J Q A)
    (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Charges b ν₀ G)
    (hk : 0 < κ) (he : κ = -(γ+ν₀)) (hν : ν₀ < 1)
    (hm : ∀ z ∈ Icc s T, Mass (u z) κ K) (hs : 0 ≤ s)
    (hw : Window u κ ν₀ τ B s T) (hB : 1 ≤ B)
    (hδ : 0 < δ) (hδ' : δ ≤ τ) (hc : coefficient γ G ν₀ κ K * spread B κ * δ ≤ 1/64)
    (hX : Margin l D G ν₀ κ (spread B κ) X)
    (hr : 0 < r) (hR : R = A*(J*r)) (ht : t ≤ T) (ht₀ : s+δ*R^ν₀ ≤ t)
    (hp : 1+pressure (u t) R κ y = boost κ * B * P)
    (hh : Threshold γ G ν₀ κ K J A P)
    (hd : exp (-(damp l ν₀/4*δ*A^ν₀)) ≤ 1/J^2) :
    mass (u t) y (r/2) ≤ budgetMass X l D ν₀ / J^2 * guard (u t) y R := by
  obtain ⟨hj,hq,ha⟩ := h.pos
  have hP := hh.pos
  have hR₀ : 0 < R := by rw [hR]; positivity
  let s₀ := t - δ*R^ν₀/P
  have htime : t-s₀ = δ*R^ν₀/P := sub_sub_cancel _ _
  have hst : s₀ ≤ t := by unfold s₀; exact sub_le_self _ (by positivity)
  have hu : t-s₀ ≤ δ*R^ν₀ := by rw [htime]; exact div_le_self (by positivity) hh.one
  have hs₀ : s ≤ s₀ := by linarith
  have hv {z : ℝ} (hz : z ∈ Icc s₀ t) := align hw hs₀ ⟨hst,ht⟩ hR₀ (hu.trans
    (mul_le_mul_of_nonneg_right hδ' (by positivity))) hk hB hp hh hz
  have hm₁ : ∀ z ∈ Icc s₀ t, Mass (u z) κ K := fun _ hz => hm _ (Icc_subset_Icc hs₀ ht hz)
  have hf := (hm₁ t (right_mem_Icc.mpr hst)).density
  have hback := backward hl hb hg hk he hν hm₁ (hs.trans hs₀) hst hR₀
    (fun _ hz => (hv hz).2) (by rw [htime]; exact le_trans (le_of_eq (by field_simp)) hc)
  have hh₀ := guard_nn hf hR₀ y
  rcases hh₀.eq_or_lt with hz|hz
  · rw [← hz,mul_zero]
    have h₁ := h.radii hr hR
    have h₂ := enlarged hf hR₀ (le_of_eq hz.symm) (le_refl 1)
      (by rw [sub_self,norm_zero]; linarith [h₁.2.2.2] : r/2+‖y-y‖ ≤ 1*R)
    simpa using h₂
  have hreg : Region u y s₀ t R κ K (spread B κ) P J (64*guard (u t) y R) :=
    ⟨hm₁,fun _ hz' => (hv hz').1,fun _ hz' => (hv hz').2,hback⟩
  refine (h.wait hl hb hg hk he hν hr hR (hs.trans hs₀) hst hh.toHigh (spread_one hB hk)
    hX (by positivity) hreg ?_).trans_eq (by unfold budgetMass; ring)
  rw [velocity,htime,hR,Real.mul_rpow (by positivity : 0 ≤ A) (by positivity)]
  convert hd using 3
  field_simp

end Landing
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity

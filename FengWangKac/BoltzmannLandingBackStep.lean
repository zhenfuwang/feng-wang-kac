import FengWangKac.BoltzmannLandingLossRate
import FengWangKac.BoltzmannLandingProbe

/-! # Control of earlier mass on a pressure-dependent interval -/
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

def record (u : ℝ → Velocity → ℝ) (y : Velocity) (s T R : ℝ) : ℝ :=
  sSup ((fun f => guard f y R) '' (u '' Icc s T))

theorem record_upper (h : ∀ t ∈ Icc s T, guard (u t) y R ≤ M) (hst : s ≤ T) :
    record u y s T R ≤ M := by
  refine csSup_le ?_ ?_
  · exact ⟨_,_,⟨s,left_mem_Icc.mpr hst,rfl⟩,rfl⟩
  rintro _ ⟨_,⟨t,ht,rfl⟩,rfl⟩
  exact h t ht

theorem to_record (hm : ∀ t ∈ Icc s T, Mass (u t) κ K) (hR : 0 < R)
    (ht : t ∈ Icc s T) (y : Velocity) :
    guard (u t) y R ≤ record u y s T R := by
  refine le_csSup ⟨1,?_⟩ ⟨_,⟨t,ht,rfl⟩,rfl⟩
  rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
  exact guard_le (hm _ hz).density hR y

theorem back_step (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hg : Charges b ν₀ G) (hk : 0 < κ) (he : κ = -(γ+ν₀)) (hν : ν₀ < 1)
    (hm : ∀ t ∈ Icc s T, Mass (u t) κ K) (hs : 0 ≤ s) (ht : t ∈ Icc s T)
    (hR : 0 < R) (hρ : R ≤ ρ) (hM : M = record u y s T R)
    (hp : ∀ z ∈ Icc s T, 1+pressure (u z) R κ y ≤ P) :
    sample (CapMass.cap ρ) (u t) y ≤ sample (CapMass.cap ρ) (u T) y +
      coefficient γ G ν₀ κ K*P/R^ν₀ * ((ρ/R)^4*M) * (T-s) := by
  have h₁ := hR.trans_le hρ
  have h₀ := hm t ht
  have hP := (add_nonneg zero_le_one (pressure_nn h₀.density R κ y)).trans (hp _ ht)
  have hM₀ : 0 ≤ M := (guard_nn h₀.density hR y).trans
    ((to_record hm hR ht y).trans_eq hM.symm)
  have hc := coefficient_nn hg.size h₀.bound hν he
  refine le_trans (CapMass.backward_step (Y := probeTime u y ρ) ht.2
    ((probe_lip hl h₁ y).mono (fun _ h => hs.trans (ht.1.trans h.1))) ?_)
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (sub_le_sub_left ht.1 T) (by positivity)))
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
  have hz' : z ∈ Icc s T := ⟨ht.1.trans hz.1.le,hz.2⟩
  have hz₀ : 0 < z := (hs.trans ht.1).trans_lt hz.1
  have hf := (hm _ hz').density
  rw [(probe_has hl hb hν h₁ hz₀ y).deriv]
  refine (motion_lower hg S.soft hk he hν h₁ (hm _ hz')
    (CapMass.test_int hl hb hν hz₀.le h₁ y)).trans ?_
  have h₂ := (add_le_add le_rfl (CriticalBand.decreasing hf hk hR hρ y)).trans (hp _ hz')
  refine mul_le_mul (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left h₂ hc)
      (by positivity) (Real.rpow_le_rpow hR.le hρ hb.exponent.1.le))
    ((mass_guard hf hR hρ y).trans (mul_le_mul_of_nonneg_left
      ((to_record hm hR hz' y).trans_eq hM.symm) (by positivity)))
    (mass_nn hf _ _) (by positivity)

end Landing
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity

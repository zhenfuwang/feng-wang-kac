import FengWangKac.BoltzmannLandingFlow

/-! # Smoothing over an intrinsic interval at finite critical growth -/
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

theorem Fit.wait (h : Fit n l D G ν₀ J Q A)
    (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Charges b ν₀ G)
    (hk : 0 < κ) (he : κ = -(γ+ν₀)) (hν : ν₀ < 1)
    (hr : 0 < r) (hR : R = A*(J*r)) (hs : 0 ≤ s) (ht : s ≤ T)
    (hP : High γ G ν₀ κ K J A P) (hB : 1 ≤ B)
    (hX : Margin l D G ν₀ κ B X) (hM : 0 < M)
    (hw : Region u y s T R κ K B P J M)
    (htime : exp (-(velocity l ν₀ P J r*(T-s))) ≤ 1/J^2) :
    mass (u T) y (r/2) ≤ 2*((X + cost l D ν₀/16)/J^2)*M := by
  obtain ⟨hj,hq,ha⟩ := h.pos
  obtain ⟨_,_,h₂,h₃⟩ := h.radii hr hR
  have h₁ := mul_pos hq hr
  have hR₀ : 0 < R := by rw [hR]; positivity
  have hn : 1 ≤ n := le_trans (by decide) h.power
  have hF := factor_pos hb.lower_pos hb.upper_pos hj ν₀
  let Y := curve u y n (Q*r) r R (factor l D ν₀ J)
  have hsub : Icc s T ⊆ Ici (0:ℝ) := fun _ hz => hs.trans hz.1
  have hf := (hw.mass _ (left_mem_Icc.mpr ht)).density
  have hy : Y s ≤ 16*M := by
    obtain ⟨x,hx⟩ := peak_exists hf h₁ hr hn y
    refine (curve_le hf hF.le).trans ?_
    rw [evolution,hx.eq]
    exact focused_bound hf hr h₁ h₃ h₂ h.power (hw.bound _ (left_mem_Icc.mpr ht)) x
  have hp := hP.pos
  have hd := damp_pos hb.lower_pos ν₀
  have hX₀ : 0 < X := by linarith [hX.base]
  have hh : Y T ≤ X/J^2*M := by
    refine CapMass.wait_bound ht ((curve_lip hl h₁ hr hR₀ hn hF.le h.cheap y).mono hsub)
      (fun t h₀ => curve_bound hl h₁ hr hR₀ hn hF.le h.cheap (hsub h₀) y)
      (by unfold velocity; positivity) (by positivity)
      (h.flow hl hb hg hk he hν hr hR hs hP hB hX hM hw) ?_
    refine (mul_le_mul_of_nonneg_left hy (exp_pos _).le).trans
      ((mul_le_mul_of_nonneg_right htime (by positivity)).trans ?_)
    rw [← mul_assoc,div_mul_eq_mul_div,one_mul]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hX.base (sq_nonneg J)) hM.le
  have hf' := (hw.mass _ (right_mem_Icc.mpr ht)).density
  have h₄ : probeTime u y R T ≤ M := (sample_ball hf' hR₀ y).trans
    (inner_mass hf' hR₀ (hw.bound _ (right_mem_Icc.mpr ht)))
  have h₅ := mul_le_mul_of_nonneg_left h₄ hF.le
  have h₆ : sample (CapMass.cap r) (u T) y ≤ evolution n (Q*r) r y u T :=
    centered hf' h₁ hr hn y
  have h₇ := mass_sample hf' (by positivity : 0 < r/2) y
  rw [show 2*(r/2) = r by ring] at h₇
  have h₈ : factor l D ν₀ J = cost l D ν₀/16/J^2 := by unfold factor; ring
  unfold Y curve at hh
  rw [h₈] at hh h₅
  rw [add_div]
  linarith only [hh,h₅,h₆,h₇]

end Landing
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity

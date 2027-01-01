import FengWangKac.BoltzmannKineticBandCost

/-! # Uniform critical cooling thresholds up to the endpoint of the exponent range -/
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
namespace KineticBand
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
variable {w₀ : Tuning κ ν₀}
open SharpCooling Partial CriticalStability
variable {j₀ : ℕ} {k₀ : ℝ}
variable {κ₀ κ₁ κ₂ κ₃ γ₂ γ₃ U₃ N₄ d₆ M₂ J₂ η₁ : ℝ} {w₁ : Tuning κ₀ ν₀}

theorem uniform_cooling (h₀ : VerySoft γ₀) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hκ₀ : κ₀ < 3) (hm : 0 < m) (hR : 0 < R) (hB : 1 ≤ B) :
    ∃ n₀ : ℕ, ∃ ε₀ > (0:ℝ), ∀ ⦃a₀ : ℝ⦄, 0 < a₀ → ∃ V ≥ (1:ℝ),
      ∀ ⦃γ κ : ℝ⦄, VerySoft γ → γ₀ ≤ γ → 2 ≤ κ → κ ≤ κ₀ → γ+κ = -ν₀ →
      ∀ ⦃n : ℕ⦄ ⦃ε : ℝ⦄, n₀ ≤ n → ε ≤ ε₀ → Decays b γ ν₀ κ m R B a₀ ε V n := by
  have hν := hb.exponent.1
  obtain ⟨U,j₀,hw,hd⟩ := SharpPeak.Band.choose hν (SharpCooling.drain_pos hm hR hb.lower_pos ν₀) R
    (4*b.betaTwo*SharpCooling.cost γ₀ κ₀ ν₀ B + 2)
  have hu := hw.pos
  refine ⟨j₀*3,m/(32*U^3*2^κ₀),by positivity,fun a₀ ha₀ => ?_⟩
  obtain ⟨V,hV,hv⟩ := ((eventually_ge_atTop (1:ℝ)).and
    ((tendsto_rpow_neg_atTop (show (0:ℝ) < 1 by norm_num)).eventually
      (ge_mem_nhds (half_pos ha₀)))).exists
  refine ⟨V,hV,?_⟩
  intro γ κ hγ hg hk₀ hh₀ he n ε hn hε T c C a A L u hq h t ht v
  have hκ : κ ∈ Ioo (0:ℝ) 3 := ⟨by linarith,hh₀.trans_lt hκ₀⟩
  have hk := inv_pos.mpr (sub_pos.mpr hκ.2)
  have hk' := inv_mul_cancel₀ (sub_pos.mpr hκ.2).ne'
  have hv' : V^(-(3-κ)⁻¹) ≤ a₀/2 := (Real.rpow_le_rpow_of_exponent_le hV
    (neg_le_neg ((one_le_inv₀ (sub_pos.mpr hκ.2)).mpr (by linarith)))).trans hv
  have hcost := cooling_le h₀ hγ hg hh₀ hν hB
  have hd' := (add_le_add (mul_le_mul_of_nonneg_left hcost
    (show 0 ≤ 4*b.betaTwo by have := b.second_pos; positivity)) (le_refl 2)).trans hd
  have hε' := hε.trans (div_le_div_of_nonneg_left hm.le (by positivity : 0 < 32*U^3*2^κ)
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two hh₀) (by positivity)))
  have hV' := one_pos.trans_le hV
  have hα := power_pos hν hκ.2
  refine BalanceTail.Cooling.invert ((hq.slice _ (Ioc_subset_Icc_self ht)).density.pos v)
    hV' hα ht.1 (BalanceTail.Cooling.inverse (restrict_solution hq (Ioc_subset_Icc_self ht))
      hb.folded hγ hα hV' ht.1 ?_ v)
  intro r hr w hmax hh
  have hr' : r ∈ Icc 0 T := ⟨hr.1,hr.2.trans ht.2⟩
  obtain ⟨hc,hh',hl⟩ := h _ hr'
  have hy := hV'.trans_le hh
  have hh₁ := (Real.rpow_le_rpow_of_nonpos hV' hh (neg_nonpos.mpr hk.le)).trans hv'
  apply FarDecay.drift hγ hb he hk hk' hw hn _ hd' (hq.slice r hr') hB hh' hc hmax (hV.trans hh)
    (hl _ ⟨by positivity,by linarith only [hh₁]⟩)
  linarith only [(le_div_iff₀ (by positivity)).mp hε']

end KineticBand
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity

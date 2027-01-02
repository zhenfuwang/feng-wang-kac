import FengWangKac.BoltzmannEntropyCompactAngular

/-! # A uniform cap estimate for the smaller Bobylev frequency -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace SpatialFloor
open Fisher.LocalCap
open Sharp.Rosenthal Spread Decay Partial Appendix.Regularized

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

variable {X₁ ν₁ Y₁ D₁ : ℝ}
namespace EntropyCompact
open Relaxation
open scoped ComplexConjugate
variable {μ ρ' μ' : Measure Velocity} {ζ ξ' ξ₁ : Velocity} {b' : Angular} {E₁ E₂ J₁ : ℝ}

def hits (ζ : Velocity) (r : ℝ) (x : Velocity) :=
  {σ : Direction | x ∈ closedBall (splitFreq ζ σ).2 r}

theorem hits_meas (ζ : Velocity) (r : ℝ) (x : Velocity) : MeasurableSet (hits ζ r x) := by
  have hc := (split_continuous ζ).snd
  simp only [hits,mem_closedBall]
  exact measurableSet_le (continuous_const.dist hc).measurable measurable_const

theorem split_diff (ζ : Velocity) (σ e : Direction) :
    ‖(splitFreq ζ σ).2 - (splitFreq ζ e).2‖ = (‖ζ‖/2)*‖(σ:Velocity)-(e:Velocity)‖ := by
  simp only [splitFreq,outgoing,assemble,speed,relative,sub_zero]
  rw [sub_sub_sub_cancel_left,← smul_sub,← smul_sub,norm_smul,norm_smul,
    Real.norm_of_nonneg (norm_nonneg ζ),Real.norm_of_nonneg (by norm_num : 0 ≤ (2:ℝ)⁻¹),
    norm_sub_rev (e:Velocity)]
  ring

theorem hits_small (hb : b.Cutoff) (hε : 0 < ε) (hr : 0 < r) :
    ∃ R > (0:ℝ), ∀ ζ : Velocity, R ≤ ‖ζ‖ → ∀ (e : Direction) (x : Velocity),
      (angleLaw b e).real (hits ζ r x) ≤ ε := by
  obtain ⟨D,hD,h⟩ := angular_small hb hε
  obtain ⟨δ,hδ,hδ'⟩ := ((show ∀ᶠ δ in 𝓝[>] 0, δ ∈ Ioc (0:ℝ) 1 from
    Ioc_mem_nhdsGT one_pos).and (small_cost (by norm_num : (0:ℝ)<2) hD (12*π))).exists
  rw [Real.rpow_two] at hδ'
  have hd := hδ.1
  refine ⟨4*r/δ,by positivity,fun ζ hζ e x => h e _ (hits_meas _ _ _) ?_⟩
  rcases (hits ζ r x).eq_empty_or_nonempty with hh|⟨σ,hσ⟩
  · rw [hh,measureReal_empty]
    exact hD.le
  refine (measureReal_mono (μ := surface) (s₂ := HSL.cap (σ:Velocity) δ) ?_).trans
    ((HSL.cap_area (unit_norm σ) hd hδ.2).2.trans hδ')
  intro d hd'
  change ‖(d:Velocity)-(σ:Velocity)‖ ≤ δ
  have hz := (by positivity : 0 < 4*r/δ).trans_le hζ
  apply le_of_mul_le_mul_left _ (half_pos hz)
  rw [← split_diff]
  refine (norm_sub_le_norm_sub_add_norm_sub _ x _).trans ?_
  rw [norm_sub_rev _ x]
  simp only [hits,mem_setOf_eq,mem_closedBall,dist_eq_norm] at hσ hd'
  linarith only [hσ,hd',(div_le_iff₀ hd).mp hζ]

end EntropyCompact
end SpatialFloor
end FengWangKac.Boltzmann.Continuation.Viscosity

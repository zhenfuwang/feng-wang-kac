import FengWangKac.BoltzmannDiffuseVolume

/-! # Uniform volume away from every possible contact point -/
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
namespace Diffuse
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
variable {Ω : Set Velocity} {M₃ c₃ G₃ l₃ A₃ : ℝ}

theorem shrink (hδ : 0 < δ) : ∃ ρ > (0:ℝ),
    ∀ x : Velocity, volume.real (closedBall x ρ) ≤ δ := by
  let ρ := min 1 (δ/(π*4/3))
  have hρ : 0 < ρ := lt_min one_pos (by positivity)
  have h : ρ ≤ 1 := min_le_left _ _
  refine ⟨ρ,hρ,fun x => ?_⟩
  rw [volume_velocity_ball x hρ.le]
  exact (mul_le_mul_of_nonneg_left (pow_le_of_le_one hρ.le h (by decide : (3:ℕ) ≠ 0))
    (by positivity)).trans ((le_div_iff₀' (by positivity : (0:ℝ) < π*4/3)).mp (min_le_right _ _))

theorem patch_exists (H : ℝ) :
    ∃ M ≥ (1:ℝ), ∃ c₀ > (0:ℝ), ∃ δ > (0:ℝ), ∃ ρ > (0:ℝ),
      ∀ ⦃f : Velocity → ℝ⦄, PositiveDensity f → Measurable f →
        Expected volume (expense f) H → Patch f M c₀ δ ρ := by
  let M := max 1 (4*H)
  have hM : 1 ≤ M := le_max_left _ _
  have hM' := zero_lt_one.trans_le hM
  have ht : M⁻¹ * H ≤ 1/4 := (inv_mul_le_iff₀ hM').mpr
    (by linarith only [show 4*H ≤ M from le_max_right _ _])
  let a := (1/4)/(π*4/3*M^3)
  have ha : 0 < a := by unfold a; positivity
  have hlow : volume.real (closedBall (0:Velocity) M)*a = 1/4 := by
    rw [volume_velocity_ball _ hM'.le]
    exact mul_div_cancel₀ _ (by positivity)
  let δ := (1/4)/exp M
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : δ * exp M = 1/4 := div_mul_cancel₀ _ (exp_pos _).ne'
  obtain ⟨ρ,hρ,hr⟩ := shrink hd
  refine ⟨M,hM,a/M^3,by positivity,δ,hd,ρ,hρ,?_⟩
  intro f hf hfm he x
  have hv := volume_estimate hf hfm he hM ha.le
  let Ω := occupied f M a
  have hm : MeasurableSet Ω := measurableSet_closedBall.inter
    (measurableSet_le measurable_const hfm)
  have hΩ : volume Ω ≠ ⊤ := measure_ne_top_of_subset inter_subset_left
    (measure_closedBall_lt_top (x := (0:Velocity)) (r := M)).ne
  have hl : 2*δ ≤ volume.real Ω := by
    apply le_of_mul_le_mul_right _ (exp_pos M)
    unfold Ω
    linarith only [hv,ht,hlow,hd']
  refine ⟨Ω \ closedBall x ρ,hm.diff measurableSet_closedBall,?_,?_⟩
  · have h₁ := measureReal_diff_add_inter (t := closedBall x ρ) measurableSet_closedBall hΩ
    have h₂ := (measureReal_mono (s₁ := Ω ∩ closedBall x ρ) inter_subset_right
      measure_closedBall_lt_top.ne).trans (hr x)
    linarith only [h₁,h₂,hl]
  intro w hw
  have hn := hw.2
  rw [mem_closedBall,dist_comm,dist_eq_norm,not_le] at hn
  exact ⟨mem_closedBall_zero_iff.mp hw.1.1,hn,by
    rw [div_mul_cancel₀ _ (by positivity)]; exact hw.1.2⟩

end Diffuse
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity

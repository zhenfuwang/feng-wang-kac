import FengWangKac.BoltzmannTransverseMassBlur

/-! # Local mass of the averaged profile -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace LocalMass.Transverse
open Fisher.LocalCap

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
variable {Ω Ω' : Set Velocity} {u₁ u₂ e₁' e₂' : Velocity} {a₂ b₂ c₂ h₃ : ℝ}
variable {G₁ G₂ G₃ : ℝ} {μ : Measure Velocity}

def unitVol := π*4/3*(1/2:ℝ)^3
theorem unitVol_pos : 0 < unitVol := by unfold unitVol; positivity

theorem volume_half (hr : 0 < r) (x : Velocity) :
    volume.real (closedBall x (r/2)) = unitVol*r^3 := by
  rw [volume_velocity_ball x (by positivity)]
  unfold unitVol
  ring

def localBlur (f : Velocity → ℝ) (x : Velocity) (P r : ℝ) :=
  (closedBall (0:Velocity) (4*P*r)).indicator (blur f x r)

theorem origin (hf : Density f) (hP : 1 ≤ P) (hr : 0 < r)
    (hE : (∫ v in closedBall x (32*P*r), f v) ≤ 2*E) :
    Expected volume (localBlur f x P r) (unitVol*r^3*(2*E)) := by
  have hv := unitVol_pos
  let Ω := closedBall (0:Velocity) (4*P*r)
  have hm : MeasurableSet Ω := measurableSet_closedBall
  have hi : IntegrableOn (blur f x r) Ω :=
    (integrableOn_const (C := (1:ℝ)) measure_closedBall_lt_top.ne).mono'
      (blur_meas hf _ _).aestronglyMeasurable (ae_of_all _ fun z =>
        (Real.norm_of_nonneg (blur_mem hf _ _ z).1).trans_le (blur_mem hf _ _ z).2)
  refine ⟨hi.integrable_indicator hm,?_⟩
  obtain ⟨ht,he⟩ := smear hf (Ω := Ω) measure_closedBall_lt_top.ne x r
  rw [localBlur,integral_indicator hm,he]
  let W := closedBall x (32*P*r)
  have hw : MeasurableSet W := measurableSet_closedBall
  refine le_trans (integral_mono ht ((hf.integrable.indicator hw).const_mul (unitVol*r^3)) ?_) ?_
  · intro v
    dsimp only
    by_cases h : v ∈ W
    · rw [indicator_of_mem h]
      refine mul_le_mul_of_nonneg_right ?_ (hf.nonneg v)
      exact (measureReal_mono (μ := volume) inter_subset_right measure_closedBall_lt_top.ne).trans_eq
        (volume_half hr (x-v))
    have hh : Ω ∩ closedBall (x-v) (r/2) = ∅ := by
      refine eq_empty_of_forall_notMem fun z hz => h ?_
      have h₁ := mem_closedBall_zero_iff.mp hz.1
      have h₂ := hz.2
      rw [mem_closedBall,dist_comm,dist_eq_norm] at h₂
      rw [show W = _ from rfl,mem_closedBall,dist_comm,dist_eq_norm]
      linarith only [h₁,h₂,norm_sub_norm_le (x-v) z,le_mul_of_one_le_left hr.le hP,hr]
    simp [h,overlap,hh]
  rw [integral_const_mul,integral_indicator hw]
  exact mul_le_mul_of_nonneg_left hE (by positivity)

end LocalMass.Transverse
end FengWangKac.Boltzmann.Continuation.Viscosity

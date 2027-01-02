import FengWangKac.BoltzmannRadialPressureNormal

/-! # A large coordinate on each bicone annulus away from the symmetry center -/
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
namespace RadialPressure
open AngularPressure
open LocalMass.Interior CriticalBand CapMass
open RibbonPatch (Wide wide_scales plate)
open Partial Relaxation
variable {Y₁ η₁ D₁ D₂ N₁ N₂ P₂ X₂ W₂ U₂ μ₂ q₁ q₂ s₁ s₂ r₂ r₃ a₂ a₃ b₁' c₁ c₂ e₂ e₄ : ℝ}
variable {Ω : Set Velocity} {e₁' e₂' : Direction} {I₁ I₂ : Set ℝ} {S₁ : Set Direction}
variable {B₁ M₁ M₀ a₁ C₁ Z₁ W₀ W₁ b₂ k₂ K₁ H₅ τ₁ : ℝ} {n₂ n₃ k' : ℕ}
variable {O O₁ O₂ : Orthogonal} {ξ' ζ d' : Direction} {o z' : Velocity}

def band (x : Velocity) (a b : ℝ) := (closedBall x a)ᶜ ∩ closedBall x b

theorem band_meas (x : Velocity) (a b : ℝ) : MeasurableSet (band x a b) :=
  measurableSet_closedBall.compl.inter measurableSet_closedBall

theorem mem_band : w ∈ band x a B ↔ a < ‖x-w‖ ∧ ‖x-w‖ ≤ B := by
  simp [band,mem_closedBall,dist_eq_norm,norm_sub_rev]

def shell (x : Velocity) (e : Direction) (θ r : ℝ) :=
  band x r (2*r) ∩ AngularPressure.cone x e θ

theorem shell_meas (x : Velocity) (e : Direction) (θ r : ℝ) :
    MeasurableSet (shell x e θ r) := (band_meas _ _ _).inter (cone_meas _ _ _)

def size (x o : Velocity) (r : ℝ) := r + ‖x-o‖

theorem size_ge (x o : Velocity) (r : ℝ) : r ≤ size x o r :=
  le_add_of_nonneg_right (norm_nonneg _)

set_option maxHeartbeats 450000 in
theorem large (hr : 0 < r) (hθ : θ ≤ 1/4)
    (ha : ‖x-o‖ ≤ r/4 ∨ 4*r ≤ ‖x-o‖) (e : Direction) :
    ∃ ζ : Direction, ∀ w ∈ shell x e θ r,
      size x o r / 4 ≤ |⟪w-o,(ζ:Velocity)⟫_ℝ| := by
  rcases ha with h|h
  · refine ⟨e,fun w hw => ?_⟩
    obtain ⟨h₁,h₂⟩ := mem_band.mp hw.1
    have hv := Transverse.sine_scale e x w
    have h₃ : Transverse.sine e (incoming (x,w)) ≤ θ := hw.2
    have h₄ : ‖Transverse.side e (x-w)‖ ≤ ‖x-w‖*(1/4) :=
      hv.trans_le (mul_le_mul_of_nonneg_left (h₃.trans hθ) (norm_nonneg _))
    have h₅ := norm_sub_norm_le (x-w) (⟪(e:Velocity),x-w⟫_ℝ • (e:Velocity))
    rw [norm_smul,unit_norm,mul_one,Real.norm_eq_abs] at h₅
    have hi : |⟪(e:Velocity),x-w⟫_ℝ| ≤ ‖x-o‖ + |⟪w-o,(e:Velocity)⟫_ℝ| := by
      rw [real_inner_comm,show x-w = (x-o)-(w-o) by abel,inner_sub_left]
      exact (abs_sub _ _).trans (add_le_add
        ((abs_real_inner_le_norm _ _).trans_eq (by rw [unit_norm,mul_one])) le_rfl)
    unfold Transverse.side at h₄
    unfold size
    linarith only [h,h₁,h₄,h₅,hi,hr]
  let ζ := incoming (x,o)
  refine ⟨ζ,fun w hw => ?_⟩
  have hx : ⟪x-o,(ζ:Velocity)⟫_ℝ = ‖x-o‖ := by
    have h₁ : ‖x-o‖ • (ζ:Velocity) = x-o := FengWangKac.Boltzmann.relative_eq (x,o)
    conv_lhs => rw [← h₁,real_inner_smul_left,real_inner_self_eq_norm_sq,unit_norm]
    ring
  have h₁ := abs_real_inner_le_norm ((x-o)-(w-o)) (ζ:Velocity)
  rw [unit_norm,mul_one,show (x-o)-(w-o) = x-w by abel] at h₁
  have hi : ⟪x-w,(ζ:Velocity)⟫_ℝ = ‖x-o‖ - ⟪w-o,(ζ:Velocity)⟫_ℝ := by
    rw [show x-w = (x-o)-(w-o) by abel,inner_sub_left,hx]
  rw [hi] at h₁
  unfold size
  exact le_trans (by linarith only [(abs_le.mp h₁).2,(mem_band.mp hw.1).2,h,hr]) (le_abs_self _)

end RadialPressure
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity

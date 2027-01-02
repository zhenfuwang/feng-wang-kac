import FengWangKac.BoltzmannTransverseMassStrip

/-! # The cost of intersecting two nearly parallel strips -/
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

def side (e : Direction) (v : Velocity) :=
  v - ⟪(e:Velocity),v⟫_ℝ • (e:Velocity)

theorem orthogonal (e : Direction) (v : Velocity) : ⟪side e v,(e:Velocity)⟫_ℝ = 0 := by
  rw [side,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,unit_norm,
    real_inner_comm v]
  ring

theorem side_bound (hv : ‖x-w‖ ≤ D)
    (h : z ∈ strip (e:Velocity) R a ∩ strip (incoming (x,w):Velocity) R a) :
    |⟪side e (x-w),z⟫_ℝ| ≤ 2*D*a := by
  have h₀ : |⟪x-w,z⟫_ℝ| ≤ D*a := by
    change |⟪relative (x,w),z⟫_ℝ| ≤ D*a
    rw [← FengWangKac.Boltzmann.relative_eq (x,w),real_inner_smul_left,abs_mul,abs_of_nonneg (speed_nonneg _)]
    exact mul_le_mul hv h.2.2 (abs_nonneg _) ((norm_nonneg _).trans hv)
  have h₁ : |⟪(e:Velocity),x-w⟫_ℝ| ≤ D := (abs_real_inner_le_norm (e:Velocity) (x-w)).trans (by
    rw [unit_norm,one_mul]; exact hv)
  rw [side,inner_sub_left,real_inner_smul_left]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  linarith only [h₀,mul_le_mul h₁ h.1.2 (abs_nonneg _) ((norm_nonneg _).trans hv)]

theorem crossing (hD : 1 ≤ D) (hw : ‖x-w‖ ≤ D) (ha : 0 < a) (hR : 0 < R)
    (e : Direction) :
    volume.real (strip (e:Velocity) R a ∩ strip (incoming (x,w):Velocity) R a) ≤
      16*stripCost * D * R * a^2 * (max (a/R) ‖side e (x-w)‖)⁻¹ := by
  let p := side e (x-w)
  have hd := zero_lt_one.trans_le hD
  have hh := strip_pos
  rcases le_total ‖p‖ (a/R) with h|h
  · rw [max_eq_left h,← div_eq_mul_inv]
    have h₁ := (measureReal_mono (μ := (volume : Measure Velocity))
      (s₁ := strip (e:Velocity) R a ∩ strip (incoming (x,w):Velocity) R a)
      inter_subset_left (measure_ne_top_of_subset inter_subset_left measure_closedBall_lt_top.ne)).trans
      (single (unit_norm e) ha hR)
    refine h₁.trans ?_
    field_simp
    nlinarith
  rw [max_eq_right h,← div_eq_mul_inv]
  have hp : 0 < ‖p‖ := lt_of_lt_of_le (by positivity) h
  let v := (‖p‖)⁻¹ • p
  have hv : ‖v‖ = 1 := by
    rw [show v = _ from rfl,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hp.ne']
  have he : ⟪v,(e:Velocity)⟫_ℝ = 0 := by
    rw [show v = _ from rfl,real_inner_smul_left,show p = _ from rfl,orthogonal,mul_zero]
  refine le_trans (measureReal_mono (μ := volume) ?_ (measure_ne_top_of_subset
    inter_subset_left (measure_ne_top_of_subset inter_subset_left measure_closedBall_lt_top.ne)))
    ((double (unit_norm e) hv he ha (show 0 < (‖p‖)⁻¹*(2*D*a) by positivity) hR).trans_eq ?_)
  · intro z hz
    refine ⟨hz.1,hz.1.1,?_⟩
    change |⟪‖p‖⁻¹ • p,z⟫_ℝ| ≤ _
    rw [real_inner_smul_left,abs_mul,abs_of_pos (by positivity : 0 < ‖p‖⁻¹)]
    exact mul_le_mul_of_nonneg_left (side_bound hw hz) (by positivity)
  change 8*stripCost*R*a*(‖p‖⁻¹*(2*D*a)) = _ / ‖p‖
  rw [div_eq_mul_inv]
  ring

end LocalMass.Transverse
end FengWangKac.Boltzmann.Continuation.Viscosity

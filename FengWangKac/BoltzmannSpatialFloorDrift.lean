import FengWangKac.BoltzmannSpatialFloorRadial

/-! # Uniform collision lower bound at a Gaussian contact -/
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

theorem drift_estimate (h : Touch f v d) (hf : Background f L) (hγ : VerySoft γ)
    (hd' : Density f) (hg : CapMass.Growth f 0 K 2) (hK : 1 ≤ K) (hs : FoldAngle s) :
    (∫ x, retainedGain f v d s x ∂spinLaw γ)/2 -
      8*d*radial K*sin s^2 ≤ Decay.angularDrift γ f v s := by
  have hd := (hf.nonneg v).trans h.value
  have hi := Spread.incoming_int hf hγ v hd s
  have hm := spin hd' hγ hg hK v
  have hu := integral_mono (hi.sub' (hm.integrable.const_mul (8*d*sin s^2)))
    (hf.reflected_int hγ v s) (h.pointwise hf hs)
  rw [integral_sub hi (hm.integrable.const_mul _),integral_const_mul] at hu
  refine le_trans ?_ (hu.trans (hf.lower_drift hγ hs v))
  apply sub_le_sub
  · rw [retained_eq hf hs,div_le_iff₀ two_pos,mul_comm _ 2]
    exact mul_le_mul_of_nonneg_right (hs.gain_le hγ)
      (integral_nonneg fun _ => mul_nonneg (le_max_right _ _) (hf.nonneg _))
  rw [mul_right_comm (8*d) (radial K)]
  exact mul_le_mul_of_nonneg_left hm.le (by positivity)

def fee (b : Angular) (K : ℝ) := 4*radial K*b.betaTwo

theorem fee_pos (b : Angular) (hK : 1 ≤ K) : 0 < fee b K := by
  have := b.second_pos
  have := radial_pos hK
  unfold fee
  positivity

theorem collision (h : Touch f v d) (hf : LogSlice f c C a A L)
    (hb : b.Folded) (hγ : VerySoft γ)
    (hg : CapMass.Growth f 0 K 2) (hK : 1 ≤ K) :
    -(fee b K*d) ≤ softQ b γ f v := by
  have hd := (hf.density.pos v).le.trans h.value
  have hm := radial_pos hK
  obtain ⟨hi,hq⟩ := log_frame hf hb hγ v
  have hx := angleMeasure_expected b
  have hf' : Density f := ⟨hf.continuous.measurable,fun w => (hf.density.pos w).le,
    hf.density.integrable,hf.density.mass⟩
  have ha := integral_mono_ae (hx.integrable.const_mul (-(8*d*radial K))) hi
    ((angleMeasure_range hb).mono (fun s hs => by
      have h₁ := drift_estimate h (Spread.background hf) hγ hf' hg hK hs
      have h₂ : 0 ≤ ∫ x, retainedGain f v d s x ∂spinLaw γ :=
        integral_nonneg (Spread.retained_nonneg (Spread.background hf) v d s)
      change -(8*d*radial K)*sin s^2 ≤ Decay.angularDrift γ f v s
      linarith only [h₁,h₂]))
  rw [integral_const_mul] at ha
  rw [hq,fee]
  linarith only [ha,mul_le_mul_of_nonneg_left hx.le (by positivity : 0 ≤ 8*d*radial K)]

end SpatialFloor
end FengWangKac.Boltzmann.Continuation.Viscosity

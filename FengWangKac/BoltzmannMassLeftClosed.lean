import FengWangKac.BoltzmannMassLeftSides
import FengWangKac.BoltzmannWeightedEndpointClosed

/-! # An exact regularity test on closed time intervals -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace MassTime
open RightPeak CapMass LocalMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ₀ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
open Partial Comparison
variable {b' : Angular} {γ₂ τ₁ Y₀ Z₀ j₀ : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {F₁ G₁ : Ω → ℝ}
variable {p₁ p₂ α₁ θ₁ J₁ K₁ M₁ q₁ h δ₁ z₁ z₂ : ℝ} {Z₁ : ℝ → ℝ}
variable {χ η₁ a₁ ℓ z₀' X₁ J₂ θ₂ ι₁ ι₂ P₁ : ℝ} {ξ₁ : Velocity}
open Partial.Smoothing
variable {P₂ : RightPeak.Powers γ ν₀ A}
variable {P₃ : ℕ → ℝ} {d₂ b₁ V W₁ E Q Y₁ K₂ L₀ L₁ : ℝ}
namespace Left
open LocalMass.Kato LocalMass.Kato.InteriorTrace
open LocalMass.Kato.InteriorTrace.CriticalBand
variable {c₁ c₂ d₃ t₁ r₁ N₁ B₁ P₄ Y₂ : ℝ}

theorem Few.closed (h : Few u (-γ-2) b₁ s T)
    (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (hs : 0 < s) (ht : s < T) (hb' : b₁ < 1) :
    Icc s T ⊆ smoothTimes u := by
  intro t htm
  rw [Superlevel.regular_def (hs.trans_le htm.1)]
  rcases htm.1.eq_or_lt with he|he
  · rw [← he]
    exact h.initial_time hl hb hc hs ht hb'
  exact (h.restrict le_rfl htm.2).final_time hl hb hc hs.le he hb'

theorem of_bound (hl : S.Limit φ u) (hs : 0 ≤ s) (ht : s < T)
    (ha : 0 < A) (hb' : A ≤ b₁) (hM : 0 < M)
    (hh : ∀ t ∈ Icc s T, ∀ᵐ v, u t v ≤ M) :
    Average u A b₁ s T := by
  let C := LogPeak.size f * M
  have hC : 0 < C := mul_pos (LogPeak.size_pos f) hM
  have hT' := sub_pos.mpr ht
  refine ⟨(T-s)*C^b₁,by positivity,fun _ => (T-s)*C^b₁,fun _ => by positivity,?_,
    fun n => by simp [mul_comm]⟩
  intro i R hR τ d X hτ hd hd' hx hi
  have hr := (radius_pos _).trans_le hR.1
  have hu : R ≤ 1 := hR.2.trans ((twice i).le.trans (radius_one i))
  have h₁ := le_add_of_nonneg_right hd.le (a := τ)
  obtain ⟨w,hw⟩ := hi τ ⟨le_rfl,h₁⟩
  have h₂ : X ≤ C*R := LogPeak.height (hl.density _ (hs.trans hτ)) hr hM
    (hh τ ⟨hτ,h₁.trans hd'⟩) hw f
  have h₃ := Real.rpow_le_rpow hx.le h₂ (ha.le.trans hb')
  rw [Real.mul_rpow hC.le hr.le] at h₃
  rw [mul_assoc (T-s)]
  exact mul_le_mul (by linarith only [hd',hτ] : d ≤ T-s)
    (h₃.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hr hu hb')
      (by positivity))) (by positivity) hT'.le

theorem closed_iff (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (hs : 0 < s) (ht : s < T) (hb' : b₁ ∈ Ico (-γ-2) 1) :
    Few u (-γ-2) b₁ s T ↔ Icc s T ⊆ smoothTimes u := by
  refine ⟨fun h => h.closed hl hb hc hs ht hb'.2,fun h => ?_⟩
  obtain ⟨M,hM,hh⟩ := WeightedEndpoint.compact_bound isCompact_Icc h
  exact of_average (of_bound hl hs.le ht (by linarith [hb.exponent.1]) hb'.1 hM hh)

end Left
end MassTime
end FengWangKac.Boltzmann.Continuation.Viscosity

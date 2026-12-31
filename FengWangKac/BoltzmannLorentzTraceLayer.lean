import FengWangKac.BoltzmannLorentzTraceQuantiles

/-! # Estimating an arbitrary set by a distribution threshold -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LorentzTrace
open CriticalTrace
open LocalMass LocalMass.Interior CapMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ₀ γ' W : ℝ}
variable {z y h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
open Partial
variable {b' : Angular} {γ₂ τ₁ Y₀ Z₀ j₀ : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {F₁ G₁ : Ω → ℝ}
variable {p₁ p₂ α₁ θ₁ J₁ K₁ M₁ q₁ h δ₁ z₁ z₂ : ℝ} {Z₁ : ℝ → ℝ}
variable {χ η₁ a₁ ℓ z₀' X₁ J₂ θ₂ ι₁ ι₂ P₁ : ℝ} {ξ₁ : Velocity}
open Partial.Smoothing
variable {π₁ : CapMass.Powers κ ν₀ j}
variable {P₃ : ℕ → ℝ} {d₂ b₁ V W₁ E Q Y₁ K₂ L₀ L₁ : ℝ}
open LocalMass.Kato

open MassTime (radius_pos radius_one twice)
variable {F₂ : Velocity → ℝ} {Y₂ U₂ V₂ L₂ : ℕ → ℝ} {R₂ C₂ H₂ A₂ : ℝ}
variable {W₂ : ℕ → ℝ} {N₂ : ℕ}

theorem layer (hi : Integrable F₂) (hm : Measurable F₂)
    (hn : ∀ v, 0 ≤ F₂ v) (hL : 0 ≤ L)
    {E : Set Velocity} (he : volume E ≠ ⊤) :
    (∫ v in E, F₂ v) ≤ volume.real E * L + ∫ v in high F₂ L, F₂ v := by
  have hh : MeasurableSet (high F₂ L) := measurableSet_lt measurable_const hm
  have hg := hi.indicator hh
  have h₁ := integrableOn_const (C := L) he
  have h₂ : ∀ v, 0 ≤ (high F₂ L).indicator F₂ v :=
    fun _ => indicator_nonneg (fun v _ => hn v) _
  have h₃ : (∫ v in E, F₂ v) ≤ ∫ v in E, L + (high F₂ L).indicator F₂ v := by
    refine integral_mono hi.integrableOn (h₁.add hg.integrableOn) (fun v => ?_)
    by_cases hv : v ∈ high F₂ L
    · rw [indicator_of_mem hv]
      exact le_add_of_nonneg_left hL
    exact le_add_of_le_of_nonneg (le_of_not_gt hv) (h₂ v)
  rw [integral_add h₁ hg.integrableOn,setIntegral_const,smul_eq_mul] at h₃
  exact h₃.trans (add_le_add le_rfl
    ((setIntegral_le_integral hg (ae_of_all _ h₂)).trans_eq (integral_indicator hh)))

theorem Quantiles.volume (h : Quantiles F₂ L₂) (i : ℕ) :
    MeasureTheory.volume.real (high F₂ (L₂ i)) ≤ (MassTime.radius i)^3 :=
  (ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne (h.dist i)).trans_eq
    (ENNReal.toReal_ofReal (pow_nonneg (radius_pos _).le _))

theorem Quantiles.step (h : Quantiles F₂ L₂) (hi : Integrable F₂) (hm : Measurable F₂)
    (hn : ∀ v, 0 ≤ F₂ v) (κ : ℝ) (i : ℕ) :
    remainder κ F₂ L₂ i ≤ 2^(3-κ)*ordinate κ L₂ (i+1) +
      (2:ℝ)^(-κ)*remainder κ F₂ L₂ (i+1) := by
  have hr := radius_pos i
  have hv := radius_pos (i+1)
  have he := (layer hi hm hn (h.nn (i+1)) ((h.dist i).trans_lt ENNReal.ofReal_lt_top).ne).trans
    (add_le_add (mul_le_mul_of_nonneg_right (h.volume i) (h.nn _)) le_rfl)
  refine (div_le_div_of_nonneg_right he (by positivity : 0 ≤ (MassTime.radius i)^κ)).trans_eq ?_
  rw [add_div,remainder,next_radius,ordinate]
  congr 1
  · rw [← twice i,Real.mul_rpow (by norm_num) hv.le,Real.rpow_sub (by norm_num : (0:ℝ)<2),
      Real.rpow_sub hv,Real.rpow_ofNat,Real.rpow_ofNat]
    field_simp
  have hp : 0 < (2:ℝ)^(-κ) := by positivity
  field_simp

end LorentzTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
